#!/usr/bin/env bash
# Build exactly the modules imported by the PSI -> qsym entry point.
set -euo pipefail
compiler=$(command -v "$1")
if [[ "$compiler" != /* ]]; then compiler="$PWD/$compiler"; fi
shift
exec make "DC=$compiler" "DFLAGS=$*"
