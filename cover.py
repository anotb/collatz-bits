"""Digit and parity transitions in the shortcut Collatz map.

A word has m=n+1 bits and the clock budget is m+excess ordinary steps.
The finite counter accepts arbitrary independent digit prescriptions.
"""
from collections import defaultdict
from functools import lru_cache


def advance(s, c, d):
    value = 3**s*d + c
    return (s+1, (3*value+1)//2) if value % 2 else (s, value//2)


def read_bit(s, c):
    return (2*c)//3**s


def generate(parities):
    """Return the n+1 bit start and the carry after the n specified shortcuts."""
    s, c, x = 0, 0, 0
    for j, e in enumerate(parities):
        d = (c & 1) ^ e
        x |= d << j
        s, c = advance(s, c, d)
        assert read_bit(s, c) == d
    return x | (1 << len(parities)), s, c


def max_odds(extra):
    r = 0
    while 6**(r+1) <= 2**(extra+1):
        r += 1
    return r


@lru_cache(None)
def remaining(s, c, excess):
    z = 3**s + c
    for t in range(excess+2-s):
        if z == 1:
            return t
        z = 3*z+1 if z%2 else z//2
    return None


def count(m, excess, fixed):
    """Count completions reaching 1 by the ordinary deadline m+excess."""
    if m < 1 or excess < -1 or any(not 0 <= j < m-1 or d not in (0,1)
                                  for j,d in fixed.items()):
        raise ValueError("invalid length, deadline, or digit constraint")
    cap = max_odds(excess)
    ways = {(0,0):1}
    for j in range(m-1):
        nxt = defaultdict(int)
        for (s,c), number in ways.items():
            for b in ((fixed[j],) if j in fixed else (0,1)):
                t, v = advance(s,c,b)
                if t <= cap:
                    nxt[t,v] += number
        ways = nxt
    return sum(v for (s,c), v in ways.items() if remaining(s,c,excess) is not None)


def packed(word, marks):
    """Pack the odd steps near alternate marked boundaries, preserving their states."""
    q = sum(word)
    if not q:
        return word
    p = 2*3**(q-1)
    ends = [0, *(j+1 for j in sorted(marks)), len(word)]
    result = []
    for i, (u,v) in enumerate(zip(ends, ends[1:])):
        runs = [0]
        for e in word[u:v]:
            if e:
                runs.append(0)
            else:
                runs[-1] += 1
        spare = sum(r-r%p for r in runs)
        runs = [r%p for r in runs]
        runs[-1 if i%2 == 0 else 0] += spare
        for j, r in enumerate(runs):
            if j:
                result.append(1)
            result.extend([0]*r)
    return result


def from_end(n, q, y, mode=0):
    """Pull a short endpoint back to an n+1 bit start as in the logarithmic proof.

    M=3^q, M<=y<2M and 3 does not divide y. Mode 0 uses the lowest window.
    Modes 1,2 choose the complementary low streams with an odd at 0 or 1.
    """
    m = 3**q
    width = 6*q+10
    if q < 2 or n < 2*width or not m <= y < 2*m or not y%3 or mode not in (0,1,2):
        raise ValueError("require a unit endpoint and space for two windows")
    start = width if mode else 0
    u = y << n
    pos = []
    for block in reversed(range(q-bool(mode))):
        lo = start+6*block
        last = block == 0
        for v in range(lo, lo+6):
            left = u - (1 << v)
            if last:
                works = (left % 9 == (3 << (mode-1)) % 9) if mode else left % 3 == 0
            else:
                works = left % 9 in (3,6)
            if works:
                pos.append(v)
                u = left//3
                break
        else:
            raise AssertionError("no valid exponent")
    if mode:
        pos.append(mode-1)
        assert (u - (1 << (mode-1))) % 3 == 0
        u = (u - (1 << (mode-1)))//3
    assert u.bit_length() == n+1
    assert u >> (start+width) == (y << (n-start-width)) // m
    return u, tuple(reversed(pos))
