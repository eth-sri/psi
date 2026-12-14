DC ?= ldc2
export DC DFLAGS

QSYM_MODULES := $(wildcard qsym/*.d)
PSI_MODULES := psi.d help.d $(wildcard translate/qsym*.d)
CHECKER_MODULES := $(wildcard ast/*.d util/*.d) astopt.d samplefrom.d
PSI_FLAGS := -I. -Itranslate -J. -Jlibrary

.PHONY: all prepare test test-cli test-closed test-observer test-source-proof test-benchmark-proofs FORCE
.DELETE_ON_ERROR:

all: psi

# Compile the checker, engine and translator in separate processes.
psi: Makefile $(PSI_MODULES) $(wildcard model/PSI*.lean) library/prelude.psi test/synopsis.psi build/libchecker.a build/libqsym.a
	$(DC) $(DFLAGS) $(PSI_FLAGS) $(PSI_MODULES) build/libchecker.a build/libqsym.a -of=$@

# Invalidate native objects when the compiler or flags change.
build/compiler: FORCE
	@mkdir -p $(@D)
	@printf '%s\n' "$$DC" "$$DFLAGS" > $@.new
	@cmp -s $@.new $@ && rm $@.new || mv $@.new $@

build/libqsym.a: build/compiler Makefile $(QSYM_MODULES) $(wildcard util/*.d) qsym/generated/rules.d
	@rm -f $@.new.a
	$(DC) $(DFLAGS) -I. -lib $(QSYM_MODULES) qsym/generated/rules.d -of=$@.new.a
	mv $@.new.a $@

build/libchecker.a: build/compiler Makefile library/prelude.psi library/prelude-nocheck.psi $(CHECKER_MODULES) translate/qsymsample.d qsym/lexer.d
	@rm -f $@.new.a
	$(DC) $(DFLAGS) $(PSI_FLAGS) -lib $(CHECKER_MODULES) -of=$@.new.a
	mv $@.new.a $@

# Cross builds use the same generated rules and import ast directly.
prepare: qsym/generated/rules.d

qsym/generated/rules.d: FORCE
	$(MAKE) -C qsym generate UTIL_PARENT=.. DC="$(DC)" DFLAGS="$(DFLAGS)"

test/runtests: test/runtests.d build/compiler Makefile
	$(DC) $(DFLAGS) $< -of=$@

test-closed: all test/runtests
	python3 test/runner.py ./test/runtests
	./test/runtests --bad

test-cli: all
	python3 test/cli.py ./psi
	python3 test/formats.py ./psi
	python3 test/simulate.py ./psi

test-source-proof: all
	python3 test/sourceproof.py ./psi

# See docs/benchmark-proofs.md for selecting programs and certificate coverage.
PROOF_DIR ?= build/proofs
test-benchmark-proofs: all test/runtests
	./test/runtests --lean="$(PROOF_DIR)" --timeout=240 $(PROOF_FLAGS) $(BENCHMARKS)

test-observer: all
	$(MAKE) -C qsym all UTIL_PARENT=.. DC="$(DC)"
	python3 test/observer.py ./psi

test: test-closed test-cli test-observer
	python3 test/qsym.py
