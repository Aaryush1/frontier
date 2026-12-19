#!/bin/bash
set -e
cd "$(dirname "$0")"
if [[ ! -s v1886.json ]]; then bash run.sh 1787 1886 12 500; fi
g++ -std=c++17 -O3 -march=native ../audit/vector.cpp -o vector
./vector 44 3000 1787 1886 > vector44.log
python3 refine.py
g++ -std=c++17 -O3 -march=native retry.cpp -o retry
./retry 44 250000 1787 1800 > retry.log
python3 validate.py > validation.log
g++ -std=c++17 -shared -fPIC -march=native -O3 dom.cpp -o colorloss.so
g++ -std=c++17 -shared -fPIC -march=native -O3 domlazy.cpp -o domlazy.so
python3 lazy.py > lazy.log
