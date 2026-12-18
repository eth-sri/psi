enum Token{
	none,
	exp,
	log,
	sin,
	cos,
	abs,
	floor,
	ceil,
	array,
	inferPrecondition,
	infer,
	errorPr,
	samplePrecondition,
	sample,
	expectation,
	flip,
	uniformIntPrecondition, // TODO: remove
	uniformInt,
	categoricalPrecondition,
	categorical,
	binomial,
	geometric,
	poisson,
	negBinomial,
	gauss,
	uniform,
	laplace,
	// chiSquared, // TODO
	rayleigh,
	pareto,
	gamma,
	exponential,
}
private Token computeToken(string s){
	switch(s) with(Token){
		case "(y;x)=>δ(e^x)[y]":
			return exp;
		case "(y;x)=>δ(log(x))[y]":
			return log;
		case "(y;x)=>δ(sin(x))[y]":
			return sin;
		case "(y;x)=>δ(cos(x))[y]":
			return cos;
		case "(y;x)=>δ(|x|)[y]":
			return abs;
		case "(y;x)=>δ(⌊x⌋)[y]":
			return floor;
		case "(y;x)=>δ(⌈x⌉)[y]":
			return ceil;
		case "(r;length,init)=>δ([i↦ init] (length))[r]":
			return array;
		case "(r;f)=>δ(∫dy f()[y])[r]":
			return inferPrecondition;
		case "(r;f)=>δ(Λx.f()[x]/∫dy f()[y])[r]":
			return infer;
		case "(r;d)=>δ(∫dx d[x]·(case(x){ val(y) ⇒ 0;⊥ ⇒ 1 }))[r]":
			return errorPr;
		case "(x;p)=>(1-p)·δ(1)[x]+p·δ(0)[x]":
			return samplePrecondition;
		case "(r;d,b)=>∫dx d[x]·(case(x){ val(y) ⇒ δ(y)[r];⊥ ⇒ 0 })/(1-b)", "(x;d)=>d[x]":
			return sample;
		case "(r;d,b)=>δ(∫dx d[x]·(case(x){ val(y) ⇒ y;⊥ ⇒ 0 })/(1-b))[r]", "(r;d)=>δ(∫dx d[x]·x)[r]":
			return expectation;
		case "(x;p)=>(1-p)·δ(0)[x]+p·δ(1)[x]":
			return flip;
		case "(r;a,b)=>δ(∑_i[a≤i]·[i≤b])[r]": // uniformInt precondition (TODO: remove)
			return uniformIntPrecondition;
		case "(x;a,b)=>(∑_i[a≤i]·[i≤b]·δ(i)[x])·⅟(∑_i[a≤i]·[i≤b])":
			return uniformInt;
		case "(r;p)=>δ([∑_i[0≤i]·[i<p.length]·[p@[i]<0]=0]·[∑_i[0≤i]·[i<p.length]·p@[i]=1])[r]":
			return categoricalPrecondition;
		case "(x;p)=>∑_i[0≤i]·[i<p.length]·p@[i]·δ(i)[x]":
			return categorical;
		case "(x;n,p)=>∑_i[0≤i]·[i≤n]·choose(n,i)·p^i·(1-p)^(n-i)·δ(i)[x]",
		     "(x;n,p)=>∑_ξ₁(-p+1)^(-ξ₁+n)·(∫dξ₂[-ξ₂≤0]·ξ₂^n·⅟e^ξ₂·λ[ξ₂])·[-n+ξ₁≤0]·[-ξ₁≤0]·p^ξ₁·δ(ξ₁)[x]·⅟(∫dξ₂[-ξ₂≤0]·ξ₂^(-ξ₁+n)·⅟e^ξ₂·λ[ξ₂])·⅟(∫dξ₂[-ξ₂≤0]·ξ₂^ξ₁·⅟e^ξ₂·λ[ξ₂])":
			return binomial;
		case "(x;μ,ν)=>[ν=0]·δ(μ)[x]+[ν≠0]·e^((-1/2·x²+-1/2·μ²+x·μ)·⅟ν)·⅟√2̅·⅟√ν̅·⅟√π̅·λ[x]":
			return gauss;
		case "(x;a,b)=>[a≠b]·[a≤x]·[x≤b]·⅟(b-a)·λ[x]+[a=b]·δ(a)[x]":
			return uniform;
		case "(x;μ,b)=>(1/2·[-x+μ≤0]·e^((-x+μ)·⅟b)+1/2·[-μ+x≠0]·[-μ+x≤0]·e^((-μ+x)·⅟b))·[b≠0]·⅟b·λ[x]+[b=0]·δ(μ)[x]":
			return laplace;
		case "(x;ν)=>[-x≤0]·[ν≠0]·x·⅟e^(1/2·x²·⅟ν)·⅟ν·λ[x]+[ν=0]·δ(0)[x]":
			return rayleigh;
		case "(x;a,b)=>[-x+b≤0]·[-x≤0]·a·b^a·x^(-1+-a)·λ[x]":
			return pareto;
		case "(x;α,β)=>([-x≤0]·[α≠0]·x^(-1+α)·⅟e^(x·β)·λ[x]+[α=0]·δ(0)[x])·([α=0]+[α≠0]·⅟(∫dξ₁[-ξ₁≤0]·ξ₁^(-1+α)·⅟e^(β·ξ₁)·λ[ξ₁]))":
			return gamma;
		case "(x;l)=>[0≤x]·l·e^(-x·l)·λ[x]":
			return exponential;
		case "(x;p)=>∑_i[0≤i]·(1-p)^i·p·δ(i)[x]":
			return geometric;
		case "(x;l)=>∑_i[0≤i]·l^i·⅟(i!)·⅟e^l·δ(i)[x]",
		     "(x;l)=>(∑_ξ₁[-ξ₁≤0]·δ(ξ₁)[x]·l^ξ₁·⅟(∫dξ₂[-ξ₂≤0]·ξ₂^ξ₁·⅟e^ξ₂·λ[ξ₂]))·⅟e^l":
			return poisson;
		case "(x;r,p)=>∑_i[0≤i]·(∏(j<i).(r+j)/(1+j))·p^r·(1-p)^i·δ(i)[x]",
		     "(x;r,p)=>∑_ξ₁(-p+1)^ξ₁·(∫dξ₂[-ξ₂≤0]·ξ₂^(-1+r+ξ₁)·⅟e^ξ₂·λ[ξ₂])·[-ξ₁≤0]·p^r·δ(ξ₁)[x]·⅟(∫dξ₂[-ξ₂≤0]·ξ₂^(-1+r)·⅟e^ξ₂·λ[ξ₂])·⅟(∫dξ₂[-ξ₂≤0]·ξ₂^ξ₁·⅟e^ξ₂·λ[ξ₂])":
			return negBinomial;
		default:
			return Token.none;
	}	
}
Token getToken(string s){
	return computeToken(s);
}
