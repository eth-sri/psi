// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

import util : tryImport;

enum helpText = `PSI with the qsym distribution backend
Usage: psi [OPTION]... FILE.psi...

With a main function, print its simplified qsym translation. Otherwise,
translate each top-level function in source order.

--emit-qsym, --qsym   print the type-checked qsym input before simplification
--presentation       show the exact qsym presentation before collecting final atoms
--lean FILE          write the simplification certificate for a single entry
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
