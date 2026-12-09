module qsymsample;

import qsym.lexer : Lexer, TokenKind;
import std.exception : enforce;
import std.string : strip;

struct SampleLiteral{
	string[] results;
	string[] parameters;
	string body;
}

// (result, ... ; parameter, ...) => distribution expression
SampleLiteral parseSampleLiteral(string text){
	auto lexer=Lexer(text);
	auto token=lexer.next();
	void eat(string expected){
		enforce(token.text==expected,"expected '"~expected~"' in sampleFrom signature");
		token=lexer.next();
	}
	bool[string] seen;
	string[] binders(){
		string[] names;
		if(token.kind!=TokenKind.identifier) return names;
		while(true){
			enforce(token.kind==TokenKind.identifier,"expected variable name in sampleFrom signature");
			enforce(token.text !in seen,"duplicate sampleFrom variable '"~token.text~"'");
			seen[token.text]=true;
			names~=token.text;
			token=lexer.next();
			if(token.text!=",") return names;
			eat(",");
		}
	}
	eat("(");
	SampleLiteral literal;
	literal.results=binders();
	if(token.text==";"){
		eat(";");
		literal.parameters=binders();
	}
	eat(")");
	enforce(token.text=="=>","expected '=>' after sampleFrom signature");
	// Lexer normalizes both ASCII and Unicode arrows. Keep the body byte-for-byte.
	auto width=text[token.offset]=='='?2:"⇒".length;
	literal.body=text[token.offset+width..$].strip;
	enforce(literal.body.length!=0,"missing sampleFrom distribution expression");
	return literal;
}
