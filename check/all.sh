#!/bin/sh
# Runs both programs and compares their output with output.txt. Takes about a minute.
cd "$(dirname "$0")" || exit 1
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
{ c++ -O2 -std=c++17 -o "$T/count" count.cpp && "$T/count" && python3 -B graphs.py; } > "$T/out" || { cat "$T/out"; echo FAILED; exit 1; }
cat "$T/out"
grep '^n=' "$T/out" | grep -v '^n=7' | sort | uniq -c | awk '$1 != 2 { bad = 1 } END { exit bad }' || { echo "the two programs disagree"; exit 1; }
cmp "$T/out" output.txt && echo "all tests passed, output as expected"
