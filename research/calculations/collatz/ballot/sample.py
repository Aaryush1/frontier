"""Integer cross-checks of the stopping and endpoint counts on both clocks."""

def target(m: int) -> int:
    # floor((m+1) log_3(2))+1, with no floating-point comparisons
    power = 1
    q = 0
    while power <= 1 << (m + 1):
        power *= 3
        q += 1
    return q


def sample(m: int, start: int, width: int) -> tuple[int, ...]:
    q = target(m)
    a, b, c, e, f = 0, 0, 0, 0, 0
    end1, end2, near = set(), set(), set()
    for x in range(start, start + width):
        y = x
        r = 0
        low = 2 * x + 1
        positive = True
        multiplier = 1
        for i in range(1, m + 1):
            if y % 2:
                y = 3 * y + 1
                multiplier *= 3
                r += 1
            y //= 2
            positive &= multiplier > 1 << i
            low = min(low, y)
        if positive and r == q:
            assert low > x
            e += 1
            near.add(y)
        if low > x:
            a += 1
            end1.add(y)
        b += 65536 * low >= x
        z = x
        slow = 2 * x + 1
        for _ in range(m + q):
            z = 3 * z + 1 if z % 2 else z // 2
            slow = min(slow, z)
        if positive and r == q:
            assert z == y and slow > x
        if slow > x:
            c += 1
            end2.add(z)
        f += 65536 * slow >= x
    assert 0 < len(near) <= e <= min(a, c)
    assert near <= end1 and near <= end2
    assert len(end1) <= a <= b <= width
    assert len(end2) <= c <= f <= width
    return a, len(end1), c, len(end2), e, len(near)


def main() -> None:
    print("m M N shortcut_starts shortcut_ends ordinary_starts ordinary_ends selected selected_ends")
    for m in range(2, 17):
        for start, width in [(0, 2**m), (10**50 + 71, 2**m + 23)]:
            print(m, start, width, *sample(m, start, width))


if __name__ == "__main__":
    main()
