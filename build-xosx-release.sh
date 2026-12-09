#!/bin/bash

set -eu
make prepare
cd docker-ldc-darwin
docker run --rm --name=compile -v "$(pwd)/..":"/host" -w /host -e MACOSX_DEPLOYMENT_TARGET=10.9 ldc-darwin ldc2 -O -I. -Itranslate -J. -Jlibrary -i psi.d -of=psi-osx
docker run --rm --name=compile -v "$(pwd)/..":"/host" -w /host ldc-darwin strip psi-osx

