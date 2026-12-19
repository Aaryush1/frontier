set -e
cd "$(dirname "$0")"
mkdir -p seeds
a=${1-1787}; b=${2-1856}; r=${3-12}; cap=${4-2500}
for P in $(seq "$a" "$b"); do
 if [ ! -s v$P.json ]; then ../repair/walk $P $P 4 5000 ../base.json v >> near.log; fi
 tr -cd 0-6 < v$P.json > seeds/$P.txt
done
sed "s/P=1780;P<=1786/P=$a;P<=$b/;s/for(int k=2;/for(int k=1;/" ../audit/repair.cpp > scan.cpp
g++ -std=c++17 -march=native -O3 scan.cpp -o scan
./scan "$r" "$cap" > scan-r$r.log
