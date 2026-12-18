# C(13,7,4) local exclusion

Frontier's exact diagnostic accepts the 30-block La Jolla fixture with zero violations and ties_best_known true. Source is D. M. Gordon, La Jolla Covering Repository, DOI 10.5281/zenodo.19735294, CC BY 4.0, copyright 2024 Daniel M. Gordon.

An exhaustive Python search ruled out improvements retaining 26 or more of these particular 30 blocks in the same labeling. The 31,930 sets of one through four deleted blocks were all exhausted in 5.76 seconds (exit 0). No improved witness emerged. This is a local computational exclusion only.

For each exact intersection with the baseline, any completion to at most 29 blocks must use at most r-1 of the 1,686 outside blocks where r baseline blocks were deleted. Each new block covers at most 35 missing four-sets. At each recursive step either branch on every block containing a particular missing four-set or branch on every block covering at least the ceiling of the average number needed per remaining block. Both alternatives are exhaustive by necessity. With one slot left, the union of all uncovered four-sets must fit inside a single outside block.

Save the script as `analyse.py` and run `python3 analyse.py 4` from the repository root with Python 3.10 or later.

```python
from itertools import combinations
from pathlib import Path
from collections import Counter
import json
B = [tuple(sorted(b)) for b in json.loads(Path('test/fixtures/witness/covering-13-7-4-size30.json').read_text())['blocks']]
allblocks=[b for b in combinations(range(1,14),7) if b not in B]
# Encode each four-subset by its bit in a 715-bit word.
index={t:i for i,t in enumerate(combinations(range(1,14),4))}
def mask(b):
    return sum(1<<index[t] for t in combinations(b,4))
inside=[mask(b) for b in B]
outside=[mask(b) for b in allblocks]
contains=[[] for _ in index]
for b,m in zip(allblocks,outside):
    for t in combinations(b,4):
        contains[index[t]].append(m)
def repair(U,k):
    if not U: return []
    if U.bit_count()>35*k: return None
    if k==1:
        union=set()
        while U:
            bit=U & -U
            union.update(fours[bit.bit_length()-1])
            if len(union)>7:return None
            U-=bit
        for b in allblocks:
            if union.issubset(b): return [b]
        return None
    # If k repairs exist at least one must cover ceil(|U|/k) new four-sets.
    req=(U.bit_count()+k-1)//k
    if req>13:
        candidates=(m for m in outside if (m & U).bit_count()>=req)
    else:
        candidates=contains[(U & -U).bit_length()-1]
    for m in candidates:
        r=repair(U & ~m,k-1)
        if r is not None:return [allblocks[outside.index(m)]]+r
    return None
fours=list(index)
def run(r):
    count=0
    for deleted in combinations(range(30),r):
        covered=0
        for i,m in enumerate(inside):
            if i not in deleted: covered |= m
        uncovered=((1<<715)-1)^covered
        result=repair(uncovered,r-1)
        if result is not None:
            blocks=[b for i,b in enumerate(B) if i not in deleted]+result
            Path('witness.json').write_text(json.dumps(dict(blocks=blocks)))
            print('Found',deleted,result)
            return False
        count+=1
    print('Exhausted',r,count,flush=True)
    return True
if __name__=='__main__':
    import sys
    for r in range(1,1+int(sys.argv[1])):
        if not run(r):break
```


```text
Exhausted 1 30
Exhausted 2 435
Exhausted 3 4060
Exhausted 4 27405
```

Its 31,930 excluded deletion sets also rule out retaining 26 blocks of any relabeling of this fixture, by applying the inverse permutation. The global record remains unchanged.

## Local search

A possible extension uses a recursive capacity test. Give each uncovered four-set value 1, all others 0. For subsets S of sizes 3, 2, 1, then 0, put

    b(S) = ceil(sum over x outside S of b(S union {x}) / (7 - size(S)))

Use parentheses so the full sum is divided once. Each added block containing S contributes to exactly 7 − size(S) child counts, so the value at the empty set lower bounds the additional blocks needed. Independently, if the k highest individual coverage counts among distinct available blocks sum to less than the number of missing four-sets, k additions cannot suffice.

An additional enumeration of the fixture's point automorphisms found four. To reproduce, extend a partial permutation one point at a time, rejecting any mismatch between a point, pair or triple and its image in the number of baseline blocks containing it. At full length check that every block maps to a baseline block. These symmetries can reduce the 142,506 possible five-block deletions by at most a factor of four.

## Global search

The third reviewer proposed a binary feasibility model for a permutation fixing point 13 and cycling the remaining points within four disjoint triples. There are 6 fixed seven-sets (point 13 plus two cycles), and 570 orbits of length three. A 29-block invariant family has either 2 fixed blocks and 9 three-block orbits, or 5 fixed blocks and 8 three-block orbits. Four fixed four-sets and 237 other four-set orbits give 241 coverage constraints. Select blocks by orbit and demand at least one covering block per representative. Failure would exclude only this symmetry class at size 29. This search has not been run.
