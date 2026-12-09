#!/usr/bin/env bash
set -eu
./build.sh
exec ./psi "$@"
