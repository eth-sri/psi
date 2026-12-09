#!/bin/bash

set -eu
make prepare

VERSION="1.42.0"
NAME="ldc2-$VERSION-windows-x64"

LDMD="wine ./$NAME/bin/ldmd2.exe";

# release build
$LDMD -O -inline -I. -Itranslate -J. -Jlibrary -i psi.d -ofpsi
