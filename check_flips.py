"""Verify the 42 pairs and prove the finite upper bound using exact integers.

The script never needs a trajectory beyond step 1,289. The Lean result proves
existence of the pairs for all requests. This separate check proves sharpness.
"""
from collections import Counter
from pathlib import Path
from itertools import combinations
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from two_bits import first_hit
from cover import count

M = 100
FIX = (22,31)
BLOCK = 12
BASE = 1 << BLOCK


def pairs():
    data = []
    for row in Path(__file__).with_name("flips.txt").read_text().splitlines():
        h, index, lo, hi = row.split()
        x, j, t, u = int(h,16), int(index), int(lo), int(hi)
        assert 0 <= j < 4 and (x >> j & 1) == 0
        y = x + (1 << j)
        assert x.bit_length() == y.bit_length() == M
        assert (x ^ y) == 1 << j
        assert first_hit(x,110) == t <= 110
        assert first_hit(y,u) == u >= 1289
        data.append((x,j))
    assert len(data) == 42
    for i,k in combinations(range(M-1),2):
        assert len({(x>>i&1,x>>k&1) for x,j in data if j not in (i,k)}) == 4
    print("42 verified pairs cover all 19,404 requests with the changed bit outside the request.")


def short_starts():
    # Every admitted trajectory has at most four odd steps. Undo one
    # group y <- 2^e*y <- (2^e*y-1)/3 at a time, stopping at odd starts.
    # Each remaining inverse odd group multiplies by more than 1/2.
    full = {1 << (M-1)}
    frontier = [1]
    for q in range(1,5):
        limit = 1 << (M + 4-q)
        nxt = []
        for z in frontier:
            if z%3 == 0:
                continue
            v = 1 if z%3 == 2 else 2
            while (x := ((z << v) - 1)//3) < limit:
                if x>1:
                    assert 3*x+1==z<<v and x%2==1
                    nxt.append(x)
                    if x.bit_length()<=M:
                        y = x << (M-x.bit_length())
                        if first_hit(y,110) is not None:
                            full.add(y)
                v += 2
        frontier = nxt
    assert len(full)==93640==count(M,10,{})
    return full


def block(y):
    odds=0
    for _ in range(BLOCK):
        if y%2:
            y=3*y+1
            odds+=1
        y//=2
    return 3**odds,y,BLOCK+odds


def sharp():
    starts = [x for x in short_starts() if all(x>>i&1 for i in FIX)]
    assert len(starts)==3388==count(M,10,{i:1 for i in FIX})
    moves = [block(x) for x in range(BASE)]
    small = [first_hit(x,1289) for x in range(1,BASE)]
    assert all(t is not None for t in small)
    results=Counter()
    for x in starts:
        for j in range(M-1):
            if j in FIX:
                continue
            y=x^(1<<j)
            t=0
            # The first BLOCK shortcut steps from y>=2^BLOCK cannot reach
            # 1 before the last step of this block. A single shortcut
            # divides by at most two. Lifting this low residue adds the
            # high word multiplied by three for every odd departure.
            while y>=BASE and t<=1289:
                mul, low, cost = moves[y % BASE]
                y=mul*(y//BASE)+low
                t+=cost
            assert t<=1289 and 0<y<BASE
            total=t+small[y-1]
            assert total<=1289
            if total==1289:
                assert first_hit(x^(1<<j),1289)==1289
            results[total]+=1
    assert max(results)==1289 and results.total()==3388*97
    print("With bits 22 and 31 both 1,",len(starts),"eligible starts,",results.total(),
          "single flips,",max(results),"steps at most,",results[1289],"attain that value.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    pairs()
    sharp()
