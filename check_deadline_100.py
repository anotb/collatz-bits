"""Independent finite regression for the ordinary Collatz two-bit deadline.

No project imports. Positions 0..98 count from the right, excluding the leading 1.
Both the odd operation and the following halving take one step each.
"""
from itertools import combinations, product


def starts(width, limit):
    """Yield (first hitting time, start) by exact inverse steps."""
    lower = 1 << (width - 1)
    level = [1]
    for t in range(1, limit + 1):
        # Even the largest predecessor at each remaining step can only double x.
        smallest = max(1, lower >> (limit - t))
        parents = []
        for x in level:
            if 2 * x >= smallest:
                parents.append(2 * x)
            # Exclude 1 -> 4 to avoid returning to 1 before the deadline.
            if x % 6 == 4 and x != 4 and (x - 1) // 3 >= smallest:
                parents.append((x - 1) // 3)
        level = parents
        for x in level:
            if lower <= x < 2 * lower:
                yield t, x


def missing(rows, width):
    """Pack a column into one integer, so each mask tests all starts."""
    mask = (1 << len(rows)) - 1
    cols = []
    for i in range(width - 1):
        v = int('0' + ''.join('1' if x >> i & 1 else '0' for x in rows), 2)
        cols.append((mask ^ v, v))
    return {(i, j, a, b) for i, j in combinations(range(width - 1), 2)
            for a, b in product((0, 1), repeat=2) if not cols[i][a] & cols[j][b]}


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    rows = list(starts(100, 110))
    assert len(rows) == len({x for _, x in rows}) == 93640
    for t, count, missed in [(109, 10274, 98), (110, 93640, 0)]:
        values = [x for time, x in rows if time <= t]
        gaps = missing(values, 100)
        assert len(values) == count and len(gaps) == missed
        assert ((96, 97, 1, 1) in gaps) == (t == 109)
        print(t, len(values), 'starts,', len(gaps), 'of 19404 prescriptions missing')


if __name__ == '__main__':
    main()
