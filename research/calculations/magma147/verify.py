"""Decode the row-major bytes from the actual proof, without loading external files or modules."""
import re
from pathlib import Path

root = Path(__file__).resolve().parents[2]
file, = (root / "attempts").glob("*/*-c5b3c3/solution.lean")
blocks = re.findall(r"^def chunk([0-2]) : ℕ := 0x([0-9a-f]+)$", file.read_text(), re.M)
assert [i for i, b in blocks] == ["0", "1", "2"]
n = 147
assert all(len(b) == 2 * 49 * n for i, b in blocks)
raw = b"".join(bytes.fromhex(b)[::-1] for i, b in blocks)
rows = [list(raw[n*i:n*i+n]) for i in range(n)]
assert all(sorted(row) == list(range(n)) for row in rows)
for x in range(n):
    for y in range(n):
        a = rows[y][x]
        b = rows[a][y]
        c = rows[x][b]
        assert rows[y][c] == x, (x, y)
bad = [x for x in range(n) if rows[rows[rows[x][x]][x]][x] != x]
assert bad == list(range(18, 146))
assert (rows[18][18], rows[65][18], rows[146][18]) == (65, 146, 50)
print("Equation 677 holds for 21,609 ordered pairs. Equation 255 fails at 18 through 145.")
