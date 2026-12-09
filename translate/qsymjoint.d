module qsymjoint;

import qsymsample : SampleLiteral;
import qsym.spec : Parser, Pattern;
import qsym.lexer : Lexer, TokenKind;
import qsym.distribution_syntax : distributionOccurs;
import std.algorithm : canFind;
import std.array : join, replace;
import std.string : startsWith;
import std.exception : enforce;
import std.regex : matchFirst, regex, replaceAll;

private bool introducesBinder(Lexer look){
	if(look.next().text!="(" || look.next().kind!=TokenKind.identifier || look.next().text!=":") return false;
	size_t depth=1;
	while(depth){
		auto tok=look.next();
		if(tok.kind==TokenKind.end) return false;
		if(tok.text=="(") ++depth;
		if(tok.text==")") --depth;
	}
	return look.next().text==".";
}

// μ is an ordinary variable in sym. In qsym it can also introduce a fixed
// point. Rename the literal's formal throughout its lexical scopes while
// keeping actual fixed-point operators and longer identifiers unchanged.
void renameFixedPointFormals(ref SampleLiteral literal) {
	import qsym.lexer : Lexer, TokenKind;
	import std.conv : text;
	string[string] renamed;
	auto formals=literal.results~literal.parameters;
	foreach(i,name;formals) if(["μ","mu","μ₀","mu0"].canFind(name)) {
		auto fresh=text("kernelParam",i);
		while(formals.canFind(fresh) || literal.body.canFind(fresh)) fresh~="x";
		renamed[name]=fresh;
	}
	if(!renamed.length) return;
	auto lex=Lexer(literal.body);
	size_t cursor;
	string body;
	for(;;){
		auto token=lex.next();
		if(token.kind==TokenKind.end){ body~=lex.spelling(cursor,token.offset); break; }
		if(token.kind==TokenKind.identifier) if(auto fresh=token.text in renamed){
			if(introducesBinder(lex)) continue;
			body~=lex.spelling(cursor,token.offset)~*fresh;
			cursor=token.offset+token.text.length;
		}
	}
	foreach(ref name;literal.results) if(auto fresh=name in renamed) name=*fresh;
	foreach(ref name;literal.parameters) if(auto fresh=name in renamed) name=*fresh;
	literal.body=body;
}

// sym accepts lambda[x] and delta(a)[x]. Translate only those primitive
// spellings, never substrings of identifiers or bound parameter names.
string kernelBody(SampleLiteral literal){
	// sym fixes the primitive of exp(-x²) by integrating from -∞.
	// A closed lambda keeps its argument scoped when the host literal has
	// binders of its own. This is the same CDF (including the constant).
	auto body=literal.body.replace("(d/dx)⁻¹[e^(-x²)](",
		"(λ(kernelArg:ℝ).sqrt(π)*(1+erf(kernelArg))/2)(");
	bool canRename(string name){
		return !literal.parameters.canFind(name) && !literal.results.canFind(name) &&
			!body.matchFirst(regex(r"\b"~name~r"\s*:"));
	}
	if(body.canFind("lambda") && canRename("lambda"))
		body=body.replaceAll(regex(r"\blambda(?=\s*\[)","g"),"λ");
	if(body.canFind("delta") && canRename("delta"))
		body=body.replaceAll(regex(r"\bdelta(?=\s*\()","g"),"δ");
	return body;
}

// sym also uses the ASCII name lambda as an ordinary scalar. kernelBody
// has already resolved the Lebesgue spelling lambda[x]. Preserve nested
// lambda abstractions while alpha-renaming scalar declarations and uses.
string[string] legacyAliases(ref SampleLiteral literal, ref string body) {
    string[string] original;
    if (!body.canFind("lambda")) return original;
    auto safe = "kernelLambda";
    auto names = literal.parameters ~ literal.results;
    while (body.canFind(safe) || names.canFind(safe)) safe ~= "x";
    auto lex = Lexer(body);
    size_t cursor;
    string rewritten;
    for (;;) {
        auto t = lex.next();
        if (t.kind == TokenKind.end) {
            rewritten ~= lex.spelling(cursor, t.offset);
            break;
        }
        if (t.text != "lambda" || introducesBinder(lex)) continue;
        rewritten ~= lex.spelling(cursor, t.offset) ~ safe;
        cursor = t.offset + t.text.length;
    }
    foreach (ref n; literal.parameters) if (n == "lambda") n = safe;
    foreach (ref n; literal.results) if (n == "lambda") n = safe;
    body = rewritten;
    original[safe] = "lambda";
    return original;
}

// Translation and reflection are invertible with absolute derivative one.
// Moving δ(a)[s*x+c] to δ(s*(a-c))[x], s=±1, is valid for all real parameters
// when c is total. Evaluate the coordinate at zero under its own binder,
// avoiding textual substitution underneath any enclosing scopes.
string translatedDirac(string body, string axis) {
    auto lex = Lexer(body);
    if (lex.next().text != "δ") return body;
    string group(string open, string close) {
        auto first = lex.next();
        if (first.text != open) return null;
        auto start = first.offset + open.length;
        for (size_t level = 1;;) {
            auto tok = lex.next();
            if (tok.kind == TokenKind.end) return null;
            if (tok.text == open) ++level;
            if (tok.text == close && --level == 0) return lex.spelling(start, tok.offset);
        }
    }
    auto atom = group("(", ")");
    if (!atom) return body;
    auto coordinate = group("[", "]");
    if (!coordinate || lex.next().kind != TokenKind.end) return body;
    auto arg = Parser(coordinate).parseRawExpression();
    if ((arg.name != "$add" && arg.name != "$neg") || distributionOccurs(Parser(atom).parseRawExpression(), axis)) return body;
    bool total(Pattern p) {
        import qsym.spec : isConstructor;
        if (!p.args.length)
            return p.name == "#" || p.name == "e" || p.name == "π" ||
                (!p.called && !p.name.startsWith("$") && !isConstructor(p.name));
        if (p.name == "$neg" || p.name == "exp") return total(p.args[0]);
        if (p.name == "$mul" || p.name == "$add") return total(p.args[0]) && total(p.args[1]);
        if (p.name == "$pow") return total(p.args[0]) && total(p.args[1]) &&
            (p.args[0].name == "e" || (p.args[1].name == "#" && p.args[1].number >= 0));
        return false;
    }
    int slope(Pattern p) {
        if (!p.called && !p.args.length) return p.name == axis ? 1 : 0;
        if (p.name == "$neg") return -slope(p.args[0]);
        if (p.name != "$add") return 0;
        foreach (i; 0..2)
            if (!distributionOccurs(p.args[i], axis) && total(p.args[i])) return slope(p.args[1-i]);
        return 0;
    }
    auto sign = slope(arg);
    if (!sign) return body;
    auto point = "(" ~ atom ~ ")-((λ(" ~ axis ~ ":ℝ)." ~ coordinate ~ ")((0:ℝ)))";
    if (sign < 0) point = "-(" ~ point ~ ")";
    return "δ(" ~ point ~ ")[" ~ axis ~ "]";
}

// Bind each sampled coordinate once, then return them together in the order
// of the signature. If δ(x)[y] appears, x is in scope when sampling y even
// when the signature lists y first. We infer no reference measure from the
// coordinate's type or from a scalar function that happens to mention it.
string jointKernel(SampleLiteral literal,string[] types,string tupleType,string body){
	auto axes=literal.results;
	enforce(types.length==axes.length && axes.length>1,"joint sampleFrom arity mismatch");
	string[2][Pattern] sums;
	auto expression=Parser(body).parseRawExpression(sums);
	return orderedJoint(literal,types,tupleType,expression,body,sums);
}

private string orderedJoint(SampleLiteral literal,string[] types,string tupleType,Pattern expression,string body,
                            string[2][Pattern] sums){
	if(expression.name=="#" && expression.number==0) return "zeroD("~tupleType~")";
	auto axes=literal.results;
	bool[][] dependencies;
	dependencies.length=axes.length;
	foreach(i,name;axes){
		dependencies[i].length=axes.length;
		bool form(Pattern p,string[] shadowed=[]){
			if(p.binder==name || p.name=="$distribution") return false;
			if(p.name=="$distributionApply" && p.args[1].name==name){
				foreach(j,other;axes) if(i!=j && !shadowed.canFind(other) && distributionOccurs(p.args[0],other)) dependencies[i][j]=true;
				return true;
			}
			if(p.name=="$mul"){
				auto left=form(p.args[0],shadowed), right=form(p.args[1],shadowed);
				return left || right;
			}
			if(p.name=="$add" || p.name=="$if"){
				auto a=p.args[$-2], b=p.args[$-1];
				auto left=form(a,shadowed), right=form(b,shadowed);
				bool zero(Pattern q){ return q.name=="#" && q.number==0; }
				return (left || zero(a)) && (right || zero(b));
			}
			if(p.name=="$neg" || p.name=="$integral" || p.name=="$sum")
				return form(p.args[0],p.binder.length?shadowed~p.binder:shadowed);
			return false;
		}
		enforce(form(expression),"joint sampleFrom requires an explicit distribution form on output '"~name~"'");
	}
	size_t[] order;
	bool[] bound=new bool[axes.length];
	while(order.length<axes.length){
		auto previous=order.length;
		foreach(i,name;axes){
			if(bound[i]) continue;
			bool ready=true;
			foreach(j,needed;dependencies[i]) if(needed && !bound[j]) ready=false;
			if(ready){ order~=i; bound[i]=true; }
		}
		if(previous==order.length){
			// A mixture can switch which coordinate is sampled first. Each
			// summand binds its own tuple before the two kernels are added.
			auto branches=expression in sums;
			enforce(branches !is null,"joint sampleFrom has cyclic coordinate sources");
			auto left=orderedJoint(literal,types,tupleType,expression.args[0],(*branches)[0],sums);
			auto right=orderedJoint(literal,types,tupleType,expression.args[1],(*branches)[1],sums);
			return "addD("~left~","~right~")";
		}
	}
	string outName="jointResult";
	while(body.canFind(outName)||axes.canFind(outName)||literal.parameters.canFind(outName)) outName~="_";
	auto integrand="("~body~")·δ(("~axes.join(",")~"))["~outName~"]";
	foreach_reverse(i;order)
		integrand="∫("~axes[i]~":"~types[i]~").("~integrand~")";
	return "(Λ("~outName~":"~tupleType~")."~integrand~")";
}
