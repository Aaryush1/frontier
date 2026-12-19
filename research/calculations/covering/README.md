# C(13,7,4) second search

The unchanged Frontier check rejected the tabu search's best 29-block sample because three of 715 four-sets were missing. Those four-sets have union {3,6,7,8,9,11,12}. Adding this block yields a verified tie with 30 blocks and no violations. It differs from Gordon's fixture even after relabeling, since 232 pairs of blocks intersect in four points, compared with 228. No novelty claim outside this comparison. No record improvement. The fixture is credited to D. M. Gordon, La Jolla Covering Repository, CC BY 4.0, DOI 10.5281/zenodo.19735294.

See anneal/README.md for the tabu search. Run python3 iso.py from anneal to reconstruct the missing block. The files closest.json and near-miss-check.json document the rejected 29-block candidate. The successful 30-block witness is archived in adac15. The cyclic directory gives an independent argument excluding order-seven symmetry.

## Replacement search

Every at-most-29-block improvement deletes a set of r baseline blocks and adds at most r−1 new blocks outside the original 30. For each exact deletion set, assign every outside block a score equal to its count of uncovered four-sets. If k slots remain, the k largest scores must sum to at least the uncovered count M. Recursively try every block scoring at least ceil(M/k), since at least one such block must be in every completion. For an extra bound, give each uncovered four-set weight floor(1000000/m), where m is the highest score of any outside block containing it. A block of score s then covers total weight at most s times floor(1000000/s). Therefore prune when total weight exceeds k million.

Masks in blocks.txt and altblocks.txt use bit p−1 for point p. Build with assertions enabled. The first line of searches uses only the score bound. The remaining two also use the weight bound.
```sh
for x in replace dual orbit; do g++ -O3 -march=native "$x.cpp" -o "$x"; done
./replace 1 7 <blocks.txt
./dual 1 7 <altblocks.txt
python3 aut.py >group.txt
cat blocks.txt group.txt | ./orbit 8 8
python3 counts.py
```
Both through-seven searches completed with exit 0 and no candidates (2,804,011 deletion sets apiece). Thus no improvement shares 23 or more blocks with either 30-block design up to relabeling. For eight deletions of the original fixture, aut.py enumerates point permutations preserving all four-subset multiplicities and checks the actual block images. The induced group of four permutations reduces 5,852,925 eight-deletion sets to 1,616,319 representatives by minimum integer mask. counts.py independently computes the expected count via fixed-set averaging. This is local computational evidence, not a Frontier-checked exclusion.

The symmetry-reduced eight-deletion search completed with exit 0 in 63.93 CPU seconds under a 100-second cap and found no candidate in the expected 1,616,319 representatives. This strengthens the overlap exclusion for the original fixture to 22 blocks (8,656,936 cumulative deletion sets represented). The redundant unreduced ./dual 6 8 scan used a 155-second cap, and only finished six and seven. Its tee pipeline returned 0 without recording the timed process's exit status. Next try eight deletions on the alternate and order-three models using all pair bounds strengthened to seven.
