"""Match surviving triples directly to the tables from the checked Lean file."""
from ast import literal_eval
from itertools import permutations
from pathlib import Path
import sys
from verify import read

def assemble(line):
    cells = line.split()
    assert len(cells) == 7 and int(cells[3]) == 52
    g = [set() for _ in range(52)]
    def edge(a, b):
        assert a != b and a not in g[b]
        g[a].add(b)
        g[b].add(a)

    poles = []
    for offset, item in zip(range(0, 51, 17), cells[4:]):
        tag, orientation = item.split(':')
        n, edges, ends = read(tag)
        assert n == 17
        for i, j in edges:
            edge(i + offset, j + offset)
        ends = list(permutations(ends))[int(orientation)]
        pins = [offset + i for i in ends]
        edge(pins[4], 51)
        poles.append(pins)
    for a, b in zip(poles, poles[1:] + poles[:1]):
        edge(a[2], b[0])
        edge(a[3], b[1])
    assert all(len(row) == 3 for row in g)
    return g

def match(g, h, blocks):
    # The input piece numbers can be permuted. Vertex 51 is the hub.
    f = {51: 51}
    choices = [set(range(17*b, 17*b+17)) for b in blocks]
    def extend():
        if len(f)==52:
            assert set(f.values()) == set(range(52))
            assert all({f[w] for w in g[v]} == h[f[v]] for v in range(52))
            return tuple(f[i] for i in range(52))
        v = max((v for v in range(51) if v not in f),
                key=lambda v: len(g[v] & f.keys()))
        cand = choices[v // 17] - set(f.values())
        for w in g[v] & f.keys():
            cand &= h[f[w]]
        for j in sorted(cand):
            f[v] = j
            ans = extend()
            if ans:
                return ans
            del f[v]
    return extend()

def main():
    text = Path(sys.argv[1]).read_text()
    data = text.split('private def data (twist : Bool)',1)[1].split('if twist then',1)[1]
    data = data.split('private def paths',1)[0]
    tables = {}
    for t, part in zip((True, False), data.split('else')):
        rows = literal_eval(part.strip())
        tables[t] = [{v for v, _ in row} for row in rows]
    found = []
    for line in Path(sys.argv[2]).read_text().splitlines():
        g = assemble(line)
        matches = {}
        for twist, h in tables.items():
            for blocks in permutations(range(3)):
                f = match(g, h, blocks)
                if f:
                    matches[twist] = f
                    break
        assert len(matches) == 1
        twist, f = next(iter(matches.items()))
        found.append(twist)
        print('Matched Lean twist =', twist, 'via', *f)
    assert sorted(found) == [False, True]

if __name__ == '__main__':
    main()
