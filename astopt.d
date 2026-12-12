module astopt;
enum Language{
	psi,
	silq,
}
alias psi=Language.psi;
alias silq=Language.silq;
enum language=psi;

enum defaultExtension="psi";

string[] importPath;

immutable string[] preludePaths=["prelude-nocheck.psi","prelude.psi"];
bool noCheck;
bool noBoundsCheck;
bool trace;
bool deferIntegration;
int preludeIndex(){ return noCheck ? 0 : 1; }

enum operatorLowering=false;

int inferenceLimit=30;

bool allowUnsafeCaptureConst=false;

enum removeLoops=false;

enum splitComponents=false;

// Provide only the arity required for AST type checking. The translation uses
// the same literal parser and checks the body in its actual qsym environment.
ptrdiff_t sampleFromArity(ast.expression.CallExp call, ast.error.ErrorHandler err){
	import qsymsample : parseSampleLiteral;
	import std.conv : text;
	auto args=cast(ast.expression.TupleExp)call.arg;
	auto values=args?args.e:[call.arg];
	if(!values.length){
		err.error("expected a sampleFrom signature",call.loc);
		return -1;
	}
	auto textArg=values[0].asStringConstant();
	if(!textArg){
		err.error("first argument to sampleFrom must be a string literal",values[0].loc);
		return -1;
	}
	try{
		auto literal=parseSampleLiteral(textArg.get());
		if(values.length!=1+literal.parameters.length){
			err.error(text("expected ",literal.parameters.length," additional arguments to sampleFrom"),call.loc);
			return -1;
		}
		return cast(ptrdiff_t)literal.results.length;
	}catch(Exception ex){
		err.error(ex.msg,values[0].loc);
		return -1;
	}
}
private static import ast.expression, ast.error;
