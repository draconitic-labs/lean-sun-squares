#!/usr/bin/env bash
set -eu
case "${1:-small}" in
  small|full) mode=${1:-small};;
  *) echo "Usage: bash search/run.sh [small|full]" >&2; exit 1;;
esac
cd "$(dirname "$0")"
mkdir -p work
cd work
g++ -std=c++20 -O3 ../sun.cpp -o sun
g++ -std=c++20 -O3 ../check.cpp -o check
tests=(39 250 2513 50000 165413 300000)
run() {
    ./sun "$1" 100000 "list$1" 2>"gen$1.log"
    ./check "$1" "list$1" >"cov$1" 2>"check$1.log"
    tail -1 "cov$1"
}
for n in "${tests[@]}"; do run "$n"; done
python3 ../direct.py "${tests[@]}"
if [ "$mode" = full ]; then
    run 10000000000
    echo 'b9616d3902faf1cdaad957fac8d1adafb98c7d5f2bd5488b3b14f0b5b11f2cb4  list10000000000' | sha256sum -c -
    cmp cov10000000000 ../histogram.txt
    echo "Histogram agrees."
fi
