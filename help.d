// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

import util : tryImport;

enum helpText = `PSI with the qsym distribution backend
Usage: psi [OPTION]... FILE.psi...

Print the joint result with named coordinates and any error probability.
Normalize main by the mass surviving observations. If normalization would
leave an unresolved law, show the unnormalized outcomes explicitly.
Without main, report each top-level function in source order.

--pdf                request the full named result even for unresolved laws
--pmf                show masses on discrete support using indicator functions
--expectation        compute the conditional expectation of numeric results
--cdf                compute the joint cumulative distribution function
--nonormalize        leave the result query unnormalized
--raw                omit labels and the separate error probability
--raw-error          print only the error probability
--nointegrate        retain integrals, sums and binds
--integratedeltas    allow discrete integrations, defer continuous ones
--simulate[=N]       draw one or N samples, optionally estimate a query
--trace              print statements as they are translated
--noboundscheck      omit array and slice bounds assertions
--kill               accepted for compatibility
--distributions      list the primitive sampling laws in the prelude
--gnuplot, --matlab, --maple, --mathematica, --python, --sympy, --lisp
                     format the result for an external tool
--casbench           write a benchmark expression under test/benchmarks/casBench
--plot[=[L:R]]       plot a univariate result with gnuplot
--plot-file=FILE     write the plot to FILE

--emit-qsym, --qsym   print the type-checked qsym input before simplification
--outcomes           show the unnormalized qsym law with final atoms collected
--presentation       show the exact qsym presentation before collecting final atoms
--structural         translate without whole-program shortcuts, implied by --lean
--lean FILE          check and export PSI source to qsym result correspondence
--lean-qsym FILE     certify only qsym simplification of the translated term
--success            keep the successful outcomes of a nullary PSI program
--error-mass         compute the mass of its error outcomes
--stages             return a function of the finite unfolding depth
--dexpr              read qsym expressions from stdin
--nocheck            use the PSI prelude without parameter checks
--error-json         print source diagnostics in JSON
--summarize=[...]    print selected PSI function properties and exit
--syntax             display PSI syntax examples
--help               display this help`;

enum syntax="input language syntax (example)
see 'test' directory for more examples

"~tryImport!("test/synopsis.psi","example not available for this build.\nConsult http://psisolver.org")["// skipped\n\n".length..$];
