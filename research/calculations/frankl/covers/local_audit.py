"""Independent integer check of the ten local inequalities.

For any candidate family, keep the full row and all negative-cost rows,
then close under union. This subfamily has no larger cost. So it is
enough to enumerate arbitrary subsets of the negative-cost signatures.
"""
CASES = (
    ('threeAll',    3, (),                 3, +1),
    ('threeMeet',   3, (0b111,),           3, -1),
    ('fourMeet',    4, (0b0111,),          1,  0),
    ('fourAll',     4, (),                 1, +1),
    ('fourOne',     4, (0b0011,),          1,  0),
    ('fourBoth',    4, (0b0011, 0b1100),   1, -1),
    ('fiveOne',     5, (0b11100,),         4, +3),
    ('fiveBoth',    5, (0b11100,0b00011),  4, -3),
    ('fiveOverlap', 5, (0b00111,0b11001),  1,  0),
    ('sixBoth',     6, (0b000111,0b111000),1,  0),
)

def check(name, n, masks, coefficient, bonus):
    full = (1 << n) - 1
    def cost(x):
        return coefficient * (2 * x.bit_count() - n) + bonus
    bad = [x for x in range(full) if all(x & m for m in masks) and cost(x) < 0]
    count = 1 << len(bad)
    best = cost(full)
    for code in range(count):
        family = {full}
        for j, x in enumerate(bad):
            if (code >> j) & 1:
                family |= {x} | {x | y for y in family}
        score = sum(map(cost, family))
        if score < 0:
            raise ValueError((name, family, score))
        best = min(best, score)
    print(f'{name:12} {len(bad):2} {count:5} {best:3}')
    return count

if __name__ == '__main__':
    print('case         neg tests min')
    print('total', sum(check(*case) for case in CASES))
