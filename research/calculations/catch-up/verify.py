"""Two obstructions to extending Catch-Up from intervals to paired sets."""
import sys
sys.dont_write_bytecode = True
from small import choices, value

examples = [
    ((21, 22, 24, 25, 30, 31, 34, 35, 38, 39), 1, -1),
    ((14, 15, 34, 35, 37, 38, 45, 46, 50, 51, 60, 61), 0, 1),
]
for S, d, v in examples:
    assert all(y == x + 1 for x, y in zip(S[::2], S[1::2]))
    assert d == sum(S) % 2
    assert value(S, d) == v
    print("S =", S, "deficit =", d, "value =", v)
    print("Opening choices", choices(S, d))
