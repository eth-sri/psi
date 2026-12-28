![alt text](https://raw.githubusercontent.com/eth-srl/psi/master/logo.png "PSI solver")

# PSI Solver

PSI is a tool for performing exact inference on probabilistic programs.
Given a probabilistic program, the tool produces an expression for the joint posterior distribution of the expressions computed by the program.

The PSI solver is described in the following research papers (see also http://psisolver.org):

- [CAV 2016: "PSI: Exact Symbolic Inference for Probabilistic Programs"](https://www.sri.inf.ethz.ch/publications/gehr2016psi) (original publication)
- [PLDI 2020: "λPSI: Exact Inference for Higher-order Probabilistic Programs"](https://www.sri.inf.ethz.ch/publications/gehr2020lpsi) (extension to higher-order inference)

## Building the qsym branch

This branch translates typed PSI programs into qsym expressions. The default
output is the simplified expression. A nullary `main` returns a distribution
and a function with arguments translates to a probability kernel.

From a checkout of this branch, install GNU Make 4.3 or later and LDC 1.42,
then run

```sh
git submodule update --init
make
./psi test/qsym/retry.psi
```

On Linux, `./dependencies-release.sh && ./build-release.sh` downloads the
compiler and builds an optimized executable. For an existing compiler at a
different location use `make DC=/absolute/path/to/ldc2`.

## Querying a PSI result

PSI translates each entry to a typed qsym term. All symbolic queries,
external formats and simulations start from this translation. qsym reduces
the term and evaluates the requested observation. If it cannot establish a
closed form, the result may contain a sum, integral or fixed point. A
residual checked kernel includes the error markers and is labeled
`unnormalized outcomes`. The test runner still compares against the
requested answers in the source files.

The first command below conditions on a red draw and gives the mean box number 5/3.
The second keeps the evidence weight and gives 5/6.

```sh
./psi --expectation --raw test/bertrand.psi
./psi --expectation --raw --nonormalize test/bertrand.psi
./psi --pdf test/bertrand.psi
./psi --cdf test/bertrand.psi
./psi --raw-error test/qsym/assert-observe.psi
./psi --simulate=1000 --expectation test/bertrand.psi
```

The named result queries normalize a `main` function by the surviving mass,
including assertion failures. `--expectation` conditions on success and handles
real-valued, Boolean and tuple results. `--cdf` uses a joint lower orthant.
`--raw` omits labels and the extra error line. `--raw-error` returns the error
probability, whereas `--error-mass` returns its unnormalized mass. If all
paths are rejected, checked PSI reports error probability one. An expectation
with no successful outcomes is undefined.

For a resolved discrete result, `--pmf` gives the mass at the named
coordinates. It accepts `--raw` and `--nonormalize`. The default and
`--pdf` show a measure. For example, running `test/geometricRecursion.psi`
with these options gives the following two descriptions of the same law.

```text
$ ./psi test/geometricRecursion.psi
p[r] = ∑(i:ℕ). (1/2)^(i+1)·δ(i)[r]
$ ./psi --pmf test/geometricRecursion.psi
p[r] = [r∈ℕ]·(1/2)^(r+1)
```

Here ℕ includes zero. A finite law uses an indicator such as `[r=2]` for
each atom. For a tuple, the indicators multiply. An assertion failure
retains its own probability. If a law has a continuous component or PSI
cannot establish a discrete support, `--pmf` reports an error.

The qsym terminal observer recognizes independent Gaussian and uniform
sums, including a Gaussian plus a uniform. It can also find a moment by
integrating a score when no density is available. A finite absorbing loop
can be observed by applying the kernel to an arbitrary scoring function.
The corresponding Lean file retains this reduction under `Probe`.

Use `--integratedeltas` to defer continuous integrations or `--nointegrate`
to keep sums and binds as well. Mixed observations can remain intact.
`--trace` prints the statements visited by the translator.
`--noboundscheck` only suppresses bounds assertions. `--kill` remains an
accepted compatibility switch with no effect. `--dp` is unavailable.

Simulation samples the reduced qsym kernel. It supports exact rational
finite laws with assertion outcomes, selected continuous densities,
integer intervals and rejection. The continuous sampler supports a subset
of uniform, Gaussian, Laplace, exponential, Pareto and Rayleigh draws.
Unsupported dependent densities and nonintegral Pareto shapes can fail.
Integer draws use checked intermediates strictly between −2^53 and 2^53.

The external formats are `--gnuplot`, `--matlab`, `--maple`, `--mathematica`,
`--python`, `--sympy` and `--lisp`. They cover scalar expressions, univariate
densities and finite probability mass functions. A mixed measure or residual
integral can be rejected. Python expressions use `import math`, and SymPy
expressions use `import sympy`. `--casbench` writes an expression under
`test/benchmarks/casBench`. `--plot` calls gnuplot, using a CDF for discrete
laws. For example, `--plot=[-2:2] --plot-file=plot.eps` writes an EPS file.

## Inspecting a translation

```sh
./psi --structural --emit-qsym test/whileCoinGuard.psi
./psi --structural --presentation test/whileCoinGuard.psi
(cd qsym/lean && lake build QSym)
./psi --lean Coin.lean --expectation test/whileCoinGuard.psi
(cd qsym/lean && lake env lean ../../Coin.lean)
./psi --help
```

`--emit-qsym` type-checks and prints the generated term, including fixed
points. The flag `--structural` is accepted for older scripts. Ordinary
execution already follows the same path.

`--lean FILE` checks correspondence with the PSI program. It translates the checked PSI source
into a separate Lean embedding, exports the qsym reduction and checks the
resulting proof with Lean before replacing FILE. A source construct outside
the embedding or a failed proof causes an error. Use `--lean-qsym FILE` for
the older, translation-only certificate, which needs separate Lean checking.
See [reading the proofs](docs/qsym-lean.md) for the exact claims and limits.

For a nullary entry, `--success` projects a distribution on successful values
and `--error-mass` computes the mass on explicit failures. Both views support
`--emit-qsym` and `--lean-qsym`. The source proof supports `--success` and
`--raw-error`, which is a probability after conditioning. Use `--outcomes`
for the unnormalized tagged law. A failed observation or divergent execution
contributes zero mass. A failed assertion contributes an error outcome.

The capitalized source queries `Expectation(x)` and `Marginal(x)` inspect
the distribution at the query's program point. For example,
`x := flip(1/2); return Expectation(x);` returns the value 1/2 on both paths.
For two independent calls, `Expectation(flip(1/2)+flip(1/2))` gives the
constant 1. Returning `Marginal(flip(1/2)+flip(1/2))` gives a point mass
at the distribution with probabilities 1/4, 1/2 and 1/4 on 0, 1 and 2.
Sampling that distribution removes the outer point mass. In a loop,
each query ranges over paths that reach the same visit. The
[translation notes](docs/qsym-translation.md#decreasing-recursive-calls-and-nested-queries)
explain how nested and sibling loops affect these visits.

A joint `sampleFrom` literal names its output coordinates before the semicolon.
For example, `(y,x;p) => ((1-p)*delta(0)[x]+p*delta(1)[x])*delta(x)[y]`
draws one Bernoulli value and returns two copies in the indicated tuple order.
Coordinate sources must be acyclic and explicit, e.g. `lambda[x]` for Lebesgue.
The resulting qsym distribution supports projections and integration over tuple
outputs. Pointwise Lebesgue density and disintegration queries in qsym currently
use real output axes.

Use `--stages` to inspect finite unfoldings of a recursive program. For
example, `./psi --stages --emit-qsym --error-mass test/qsym/step-recursive.psi`
returns a function of the unfolding depth. Its first four values are
0, 1, 0 and 1. The [translation notes](docs/qsym-translation.md) explain
the kernel rules and the limits of finite observations.

Run `make test` with Python 3 to build the qsym command-line tool and check the
regression programs against their expected masses and moments.
`make test-cli` runs the result query, format and simulation checks.
`make test-closed` checks the source annotations, starting with the original
`test/` programs and then `test/qsym/`. To check individual cases, run
`./test/runtests --jobs=2 test/expectationTwoFlips.psi test/marginalTwoFlips.psi`.
Use `--color=auto`, `--color=always` or `--no-color`. Worker output is ordered.
Run `./test/runtests --jobs=4 --bad` to list remaining mismatches. Some
expected results still require simplifications that qsym cannot perform.
After building QSym, `make test-source-proof` exercises full exports and
checks that changing the source or reported answer invalidates the proof.

Put the exact `--raw` result after the return statement, for example
`return x; // expected: 1/2·δ(0)[x]+1/2·δ(1)[x]`. Before updating an old
answer, check equivalence including normalization and error mass. Remove
the case from `test/legacy-expected.txt` in the same patch. Those entries
are reported as pending even when a separate projection passes. The
runner still understands transitional `// qsym expected:` outcome checks.

Additional checks can use `// qsym success:`, `// qsym error-mass:`,
`// qsym raw-error:` or `// qsym expectation:`. A moment alone cannot
establish the entire law. The D runner accepts explicit sums of Diracs
on a lattice and rejects residual integrals, unresolved sums, recursion,
missing values, diagnostics and timeouts. A test of mathematical
undefinedness can require a missing scalar law explicitly, for example
`return x; // expected undefined: Distribution(ℝ)`. This checks the exact
typed result and requests the same distribution proof under `--lean`.
A missing atom or residual expression still fails an ordinary expectation.
Run `./test/runtests --todo`
to list the remaining programs after building `make test/runtests`.

## PSI source language

The guide below describes the language on the `lebesgue` branch. The programs
in `test/qsym` exercise the current qsym translation.

PSI operates on files with the *.psi extension.

Such a file contains one or multiple procedure definitions:

```
def procedureName(param1,param2,..., paramn){
    statements
}
```

There should be a procedure of name `main`, denoting the program entry and exit point.

### Statements

Function bodies consist of a sequence of statements, possibly referencing the variables param1,param2,...,paramn.

- `variable := expression;` introduces a new variable of name `variable`

- `variable = expression;` assigns to an existing variable. `+=`, `-=`, `*=`, `/=`, `div=`, `%=`, `^=`, `&&=`, `||=`, ... are also supported.

- `if expression { statements } else { statements }` is a conditional. `else { statements }` is optional

- `repeat count { statements }` evaluates the count once and repeats the body.
- `for i in [start..end) { statements }` iterates over a range.
- `while condition { statements }` reevaluates the condition before each iteration.
  The qsym backend uses least fixed points for loops. An execution that never
  exits contributes zero mass. Qsym checks continuity of the recursive term.

- `observe(expression);` conditions the joint probability distribution of the program variables on the event that the expression is not equal to zero
  *Note:* The probability that the expression is not equal to zero should be positive (enforced by PSI during normalization).
  
- `cobserve(expression,value);` conditions the joint probability distribution of the program variables on the event that the given expression
  equals the given value. The probability that the variable is equal to the expression must be zero, but the probability density at that point
  must be positive. *Note:* This is not currently enforced automatically by PSI, therefore some care is required when using this primitive.

  When `(s,t) := sample(infer(f));` is followed by `cobserve(s,x);`, PSI can
  trace the observed coordinate back into a known, closed producer `f`.
  It keeps `t` on the same draw and normalizes by the mass before the
  observation. This also works through local aliases, nested tuple patterns
  and direct calls, including the curried function in [disintegrate.psi](test/disintegrate.psi).
  The producer must return a tuple of values or total arithmetic expressions
  and expose a supported continuous observation. An arbitrary distribution
  parameter alone does not supply that information.

- `assert(expression);` puts the program in the error state in case the expression is equal to zero (PSI will then report the probability of error).

- `return expression;` terminates the procedure with the given result.
  If no return statement is provided at the end of a procedure, return (); is automatically inserted.

### Special statements

- `a := readCSV("data.csv");` reads the first row as an array of exact decimal numbers.
  Use `a := readCSV("data.csv"):ℝ[][];` to read every row as an array.
  Relative paths resolve against the PSI source file. Translation embeds the data in the generated qsym term.


### Expressions

- The following operators are supported and denote the corresponding operations on real numbers with standard C operator precedence (where applicable):
  `expression + expression`, `expression - expression`, `expression * expression`, `expression / expression`, `expression div expression`, `expression ^ expression`, `expression | expression`, `expression ⊕ expression`, `expression & expression`

  `-expression`

  `expression < expression`, `expression > expression`, `expression <= expression`, `expression >= expression`,
  `expression == expression`, `expression != expression`

(`div` is integer division. `a div b` is the same as `floor(a/b)`. `⊕` is bitwise xor. The non-unicode syntax is `a xorb b`.)

- There are logical operators `!`, `&&` and `||`, also with standard C operator precedence.

- Conditional expressions are supported: `if expression { expression } else { expression }`. Only one branch is evaluated.

- Expressions can be parenthesized in order to change order of precedence, e.g. `a*(b+c)`.

### Primitive Distributions

Primitive distributions can be sampled arbitrarily within expressions. They are exposed as procedures with special names.
If arguments do not conform to the constraints of the distribution, the program enters the error state.

- `gauss(mean,variance)` samples from the Gaussian distribution with the given mean and non-negative variance.

- `uniform(a,b)` samples an uniform real number between a and b, with a<=b.

- `bernoulli(p)` is 1 with probability p and 0 with probability 1-p, where 0<=p<=1.

- `uniformInt(a,b)` samples an uniform integer between a and b. There should be at least one integer n with a<=n<=b.

- `categorical(p)` is i with probability p[i] for i in [0..p.length). p should be an array of real numbers of positive length.

- `exponential(rate)` samples from the Exponential distribution with the given positive rate (inverse scale).

- `beta(alpha,beta)` samples from the Beta distribution with the given positive shape parameters.

- `gamma(shape,rate)` samples from the Gamma distribution with the given shape and rate.

- `laplace(location,scale)` samples from the Laplace distribution with the given location and positive scale.

- `cauchy(location,scale)` samples from the Cauchy distribution with the given location and positive scale.

- `pareto(shape,scale)` samples from the Pareto distribution with the given shape and scale which should be positive real numbers.

- `studentT(degrees_of_freedom)` samples from the StudentT distribution with the given positive degrees of freedom parameter.

- `weibull(scale,shape)` samples from the Weibull distribution with the given positive scale and shape parameters.

- `rayleigh(sigma_squared)` samples from the Rayleigh distribution with the given non-negative squared scale parameter.

- `binomial(n,p)` samples from the Binomial distribution with the given number of trials and success probability.

- `negBinomial(r,p)` samples from the Negative Binomial distribution with the given number of failures and success probability.

- `geometric(p)` samples from the Geometric distribution with the given success probability. Returns the number of failures before the first success.

- `poisson(mean)` samples from the Poisson distribution with the given positive mean.
  (At this time, expect less-than optimal simplification from PSI for expressions generated by programs sampling from this distribution.)




### Built-in deterministic functions
- `floor`, `ceil`, `exp`, `log`, `abs`.

### Special Expressions

- `sampleFrom("(variable1,...,variablen;parameter1,...,parameterm) => pdf",argument1,...,argumentm): type`
  This primitive samples an n-tuple of values from the given probability density function.
  The density function can depend both on the values and a set of parameters. To specify the pdf, the
  mathematical operators `+-*/^`, the constant `e`, the dirac delta `delta(expr)`, absolute values `|expression|`
  and Iverson brackets of the shape `[expression<=expression]`, `[expression<expression]`, `[expression=expression]`
  and `[expression != expression]` can be used, among others.

  Example:
  ```
  x := sampleFrom("(x;y) => [-y<=x]*[x<=y]*x^2",y);
  (x,y,z) := sampleFrom("(x,y,z;w) => [-1<=x]*[x<=1]*[-1<=y]*[y<=1]*|x|*|y|*delta(z-w)",w);
  ```  
  *Note:* PSI does not currently verify that the given density expression is in fact a generalized probability density, so
  some care is required when using this primitive. Furthermore, PSI will trust any type annotation on sampleFrom. The default type is ℝ.


- `Marginal(expression): Distribution[type]`
  Returns the Marginal distribution of the given expressions, conditioned on the execution path in the current function. sample(Marginal(expression)) creates an independent value with the same marginal distribution as expression.

- `Expectation(expression)`
  Shortcut for `expectation(Marginal(expression))`
  *Note:* PSI does not currently verify that the expectation of the given expression in fact exists,
  so some care is required when using this primitive. (e.g. `Expectation(gauss(0,1)/gauss(0,1))` does not converge.)

### Further language features

#### Method calls and tuples

```
def swapped(a,b){
    return (b,a);
}

def main(){
    (z,w) := swapped(1,2);
    return ((z,w),swapped(z,w)); // p(r₁,r₂) = δ_r₁[(2,1)]·δ_r₂[(1,2)]
}
```

#### Arrays

```
x := [1,2,3,4,5,6]; // declare array
return x[uniformInt(0,x.length-1)]; // index randomly into array

y := ([] : R[]); // declare empty array of real numbers
z := x ~ [1]; // y is the concatenation of x with [1]. ~= is also supported

v := array(uniformInt(1,3),[1,2,3]); // declare array of arrays of random size, initialized with [1,2,3] at all indices

w := x[2..x.length-1]; // slice array (w is [3,4,5])
```

*Note:* Verifying that array indices and lengths are integers within the array bounds can be costly. Use --noboundscheck to disable bounds checking at the cost of undefined results in case a bounds violation actually occurs with positive probability.

The length of an array `a` can be obtained using the expression `a.length`.


#### First-class functions and lambda functions

PSI functions can be used as first-class values:

```
def const(x: R){
    def retX(y: R){
        return x;
    }
    return retX;
}
```

Lambda syntax can be used to create anonymous function values:

```
def const(x:R){
    return (y: R){ return x; }
}
```

Function bodies that return an expression can be abbreviated using `=>` syntax:

```
def const(x:R)=>(y:R)=>x;
```

PSI function declarations and lambdas can have an arbitrary number of argument lists:

```
def const(x:R)(y:R)=>x;
```

#### Generic functions

Square argument lists introduce generic type parameters:

```
def const[a](x:a)[b](y:b)=>x;

def main(){
    return const[R](3)[R x R x R](1,2,3);
}
```

Generic type parameters are deduced automatically when the square argument list is omitted:

```
def const[a](x:a)[b](y:b)=>x;

def main(){
    return const(3)(1,2,3);
}
```


```
def id[a](x:a) => x;

def main(){
    return (id(2), id(id)(1,2)); // p(r₁,r₂) = δ[-r₁+2]·δ_r₂[(1,2)]
}

````


#### Nested inference and the Distribution[a] type

PSI supports the built-in functions:

```
infer[a](f: 1 -> a): Distribution[a]

sample[a](p: Distribution[a]): a

expectation(p: Distribution[R]): R

errorPr(p: Distribution[R]): R

```

The function `infer` performs nested inference on the given program `f` and returns the distribution of its results. (This is precisely what PSI does, but with `infer` it can be used arbitrarily within a PSI program.)

*Note:* For technical reasons that will be resolved soon, the implementation of error tracking in the presence of nested inference is very slow. Use the `--nocheck` flag to disable error tracking and improve performance, at the cost of getting undefined results if an error actually occurs with positive probability.

The function `sample` samples a value from the given distribution.

The function `expectation` computes the expectation of the given distribution.

*Note:* PSI does not currently verify that the expectation of the expression in fact exists, so some care is required when using this primitive. (e.g. `expectation(infer(()=>gauss(0,1)/gauss(0,1)))` does not converge.)

The function `errorPr` computes the probability of error for the given distribution.


#### Type annotations

Any expression can be annotated with a type using the `(expression : Type)` annotation.

A type can be `R` (real numbers), a `Type[]`, the type of a tuple `Type1 x Type2 x ... x Typen`, `Distribution[a]`, a function type, or the name of a custom data type (see below).
The empty tuple has type `1`.

One can annotate method return types:

```
def main(): R x R{
    return (0,1);
}
```

### Prelude library
All built-in functions (except operators) are implemented in terms of the `sampleFrom` special expression.
Their implementations can be found in `library/prelude.psi` (or `library/prelude-nocheck.psi` if PSI is called with `--nocheck`).
By default, PSI will attempt to read the prelude library from a `library` folder in the same location as the binary. (This can be overridden by changing the default import path in `psi.d`.)
Both `library/prelude.psi` and `library/prelude-nocheck.psi` are baked into the PSI binary at build time, to be used as a fallback.

### Experimental language features

#### Data abstraction

E.g.

```
dat Foo{
    x : R;
    y : R[];
    def Foo(x: R, y: R[]){ // constructor
        this.x = x;
        this.y = y;
    }
    def method(){
        y[1]+=y[0];
        y[0]+=x;
        return (x,y[0]);
    }
}

def main(){
    x := Foo(1,[1,2,3]);
    return x.method(); // p(r₁) = δ_r₁[(1,2)]
}
```

## Source code

* `psi.d` loads and checks PSI modules and selects the entry function.
* `ast/` contains the lexer, parser, type checker and scope analysis. For
  `sampleFrom`, the checker calls `astopt.sampleFromArity` to check the binders.
* `translate/` contains the PSI translator. Start with `qsymtranslate.d` for
  entry points and types, `qsymexpr.d` for expressions and `qsymstatements.d`
  for assignments, branching and loops.
* `qsym/` provides the target language, simplifier and Lean proof exporter.
* `test/qsym/` and `test/qsym.py` contain executable regression cases.

## Citing this Work

You are encouraged to cite the CAV 2016 and PLDI 2020 publications using the following BibTex entries if you use PSI for academic research.

```
@inproceedings{gehr2016psi,
  title={{PSI}: Exact Symbolic Inference for Probabilistic Programs},
  author={Gehr, Timon and Misailovic, Sasa and Vechev, Martin},
  booktitle={International Conference on Computer Aided Verification},
  pages={62--83},
  year={2016},
  organization={Springer}
}
```

```
@inproceedings{gehr2020lpsi,
  title = {$\lambda${PSI}: Exact Inference for Higher-Order Probabilistic Programs},
  author = {Gehr, Timon and Steffen, Samuel and Vechev, Martin},
  doi = {10.1145/3385412.3386006},
  booktitle = {Proceedings of the 41st {ACM} {SIGPLAN} {Conference} on {Programming} {Language} {Design} and {Implementation}},
  publisher = {ACM},
  month = jun,
  year = {2020}
} 
```
