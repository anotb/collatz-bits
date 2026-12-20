"""Construct a fast m-bit start with two prescribed digits, m >= 8.

Digits are numbered from the right, beginning at zero. The leading one is fixed.
No search through large starting numbers is involved.
"""

SEEDS = {
    7: (140, 150, 181, 186, 201, 212, 227),
    8: (280, 301, 362, 373, 403, 424, 454),
}
ENDS = ((227, 141), (403, 277), (739, 565),
        (1507, 1109), (2275, 2261), (4835, 4437))


def complete(m: int, i: int, a: int, j: int, b: int) -> int:
    """Return an m-bit x with bits i,j equal to a,b, reaching 1 by step m+10."""
    if j < i:
        i, a, j, b = j, b, i, a
    if m < 8 or not 0 <= i < j < m-1 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("choose two different nonleading positions and two bits, m >= 8")
    n = m-1
    padding = min(i, max(0, n-8))
    n, i, j = n-padding, i-padding, j-padding
    if n <= 8:
        return next(x for x in SEEDS[n] if x >> i & 1 == a and x >> j & 1 == b) << padding
    # Now i=0. Halving removes a prescribed zero. Use one additional free bit.
    if not a:
        # Use the value one on the free bit to keep the recursion bounded.
        other = 1 if j == 1 else 0
        return complete(n, j-1, b, other, 1) << (padding+1)
    # Insert pairs of digits between the two positions until j is 1 or 2.
    r = 2 * min((j-1)//2, (n-7)//2)
    n, j = n-r, j-r
    if n <= 8:
        x = next(x for x in SEEDS[n] if x & 1 and x >> j & 1 == b)
    else:
        # Lifts of 3 and 5 mod 8 use 64*x+35 and 64*x+21 respectively.
        turns, index = divmod(n-7, 6)
        last5 = int(b == j-1)
        scale = 1 << (6*turns)
        x = scale*ENDS[index][last5] + (35, 21)[last5]*((scale-1)//63)
    return ((x << r) + ((1 << r)-1)//3) << padding


def first_hit(x: int, limit: int, target: int = 1) -> int | None:
    for t in range(limit+1):
        if x == target:
            return t
        x = 3*x + 1 if x % 2 else x//2
    return None


if __name__ == "__main__":
    for m in (8, 20, 100):
        x = complete(m, m-3, 1, m-4, 1)
        print(m, "bits", x, first_hit(x, m+10), "ordinary steps")
