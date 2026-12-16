#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -std=c++17 -O3 search.cpp -o search
for i in $(seq "${1:-20}" "${2:-20}"); do
  python prep.py "$i"
  (cd "n$i"; for k in 3 4; do ../search "$i" "$k" > "c$k.txt" 2> "c$k.log"; done
   python ../finish.py > results.json)
done
