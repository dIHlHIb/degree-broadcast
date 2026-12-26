#!/bin/sh
# Checks the whole development with Lean 4.19.0 (no other library). Takes less than two minutes of processor time.
# Usage: sh build.sh        (LEAN=/path/to/lean sh build.sh to choose the program)
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
mkdir -p build/Telephone
LEAN_PATH="$PWD/build"
export LEAN_PATH
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by|extern' Telephone/*.lean; then
  echo "forbidden word found"; exit 1
fi
for m in Defs Lists Exec Tree Forward Block Pack Plan Upper Layers Lower Main Examples Audit; do
  echo "$m"
  "$LEAN" -o "build/Telephone/$m.olean" "Telephone/$m.lean"
done
echo "all files checked"
