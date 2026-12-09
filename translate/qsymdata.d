module qsymdata;

import std.array : replicate;
import std.ascii : isDigit;
import std.conv : text, to;
import std.exception : enforce;
import std.string : strip;

// Encode decimal data without passing through a machine floating-point value.
string csvNumber(string cell){
	cell=cell.strip;
	size_t pos;
	bool take(char c){
		if(pos==cell.length || cell[pos]!=c) return false;
		++pos;
		return true;
	}
	string digits(){
		auto start=pos;
		while(pos<cell.length && isDigit(cell[pos])) ++pos;
		return cell[start..pos];
	}
	bool negative=take('-');
	if(!negative) take('+');
	auto integer=digits();
	auto fraction=take('.')?digits():null;
	enforce(integer.length+fraction.length>0,"expected a decimal number");
	long exponent;
	if(take('e') || take('E')){
		auto neg=take('-');
		if(!neg) take('+');
		auto power=digits();
		enforce(power.length>0,"expected a decimal exponent");
		exponent=power.to!long;
		if(neg) exponent=-exponent;
	}
	enforce(pos==cell.length,"unexpected text after decimal number");
	// These are the same limits qsym uses for a decimal literal.
	enforce(exponent>=-4096 && exponent<=4096 && integer.length+fraction.length<=4096,
		"decimal exceeds the qsym literal limit");
	auto coefficient=integer~fraction;
	while(coefficient.length && coefficient[0]=='0') coefficient=coefficient[1..$];
	if(!coefficient.length) return "(0:ℝ)";
	exponent-=cast(long)fraction.length;
	enforce(exponent>=-4096,"decimal exceeds the qsym literal limit");
	while(exponent<0 && coefficient[$-1]=='0'){
		coefficient=coefficient[0..$-1];
		++exponent;
	}
	auto value=(negative?"-":"")~coefficient;
	if(exponent>0) value~="0".replicate(cast(size_t)exponent);
	if(exponent<0) value~="/1"~"0".replicate(cast(size_t)-exponent);
	return "("~value~":ℝ)";
}

// The lookup's depth is logarithmic in the number of entries, including for
// large CSV files. Adjacent equal runs need no test at all on common subtrees.
mixin template QData(){
	import ast.expression : CallExp;
	import ast.type : arrayTy, ℝ;
	import std.array : split;
	import std.conv : text;
	import std.exception : enforce;
	import std.path : buildPath, dirName;
	import std.stdio : File;
	import qsymdata : csvNumber;

	private string literalArray(string[] values,string elementType){
		if(!values.length) return arrayInit("0","undefined("~elementType~")",elementType);
		return makeArray(text(values.length),elementType,(i){
			string lookup(size_t lo,size_t hi){
				if(hi-lo==1) return values[lo];
				auto mid=lo+(hi-lo)/2;
				auto left=lookup(lo,mid),right=lookup(mid,hi);
				return left==right?left:text("(if ",i,"<",mid," then ",left," else ",right,")");
			}
			return lookup(0,values.length);
		});
	}

	private string stringLiteral(string value){
		string[] points;
		foreach(dchar cp;value) points~=text("(",cast(uint)cp,":ℕ)");
		return literalArray(points,"ℕ");
	}

	private string csvKernel(CallExp call){
		auto literal=call.arg.asStringConstant();
		enforce(!!literal,text("readCSV requires a literal filename at ",call.arg.loc));
		auto path=buildPath(dirName(call.loc.source.name),literal.get());
		auto matrix=call.type==arrayTy(arrayTy(ℝ()));
		string[] rows;
		auto input=File(path,"r");
		size_t line;
		foreach(row;input.byLine()){
			++line;
			string[] values;
			foreach(column,cell;row.idup.split(",")){
				try values~=csvNumber(cell);
				catch(Exception e) throw new Exception(text(path,"(",line,",",column+1,"): ",e.msg));
			}
			enforce(values.length>0,text("empty numeric CSV row at ",path,"(",line,")"));
			auto value=literalArray(values,"ℝ");
			if(!matrix) return point(value); // PSI's flat readCSV reads the first row.
			rows~=value;
		}
		enforce(rows.length>0,text("empty CSV file: ",path));
		return point(literalArray(rows,arrayType("ℝ")));
	}
}
