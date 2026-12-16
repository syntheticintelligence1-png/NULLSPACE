#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
for name in MeshBench BellBench Starts
do
    echo "$name.lean"
    lean "$name.lean"
done
