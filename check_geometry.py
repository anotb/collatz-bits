"""Finite checks for the grid and quasi-polynomial formulas."""
from itertools import combinations, product
from math import comb
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cover import generate, count, max_odds
from two_bits import first_hit


def grid(q):
    mod = 3**q
    p = 2*3**(q-1)
    n = 9*p*q
    r = (n + mod.bit_length()+1 + p//2) % p
    points = []
    for a in product(range(3),repeat=q):
        v = [r + 9*i*p + (2 if i==0 else 3)*p*t for i,t in enumerate(a)]
        word = [0]*n
        for j in v:
            word[j] = 1
        x,s,c = generate(word)
        assert s==q and 3**s+c == 2**mod.bit_length()
        expected=n+q+mod.bit_length()
        assert first_hit(x,expected)==expected
        points.append((a,x))
    for (a,x),(b,y) in combinations(points,2):
        assert (x^y).bit_count() == p*sum(abs(u-v) for u,v in zip(a,b))
    return comb(len(points),2)


def check_coordinates():
    rng=Random(730481)
    for _ in range(3000):
        n=rng.randint(24,500)
        q=rng.randint(1,5)
        R=(3**q).bit_length()
        xs=[]
        for arm in range(2):
            positions=sorted(rng.sample(range(n),rng.randint(0,q)))
            word=[int(j in positions) for j in range(n)]
            xs.append((positions+[n]*(q-len(positions)),generate(word)[0]))
        (a,x),(b,y)=xs
        assert max(abs(u-v) for u,v in zip(a,b))<=R*((x^y).bit_count()+q)
    print("3,000 pairs of coordinate vectors")


def quasis():
    tests=0
    for b in [2,5,7,10]:
        q=max_odds(b)
        p=2*3**(q-1)
        for r in range(p):
            vals=[count(r+j*p+1,b,{}) for j in range(q+2)]
            for _ in range(q):
                vals=[b1-a1 for a1,b1 in zip(vals,vals[1:])]
            assert vals==[p**(q-1)]*2
            tests+=1
    assert count(1000,10,{})==787137783
    print(tests,"width classes, up to degree four")


def flip_windows():
    rows=[]
    for s in range(5):
        lengths=[]
        for z in (3**s,-3**s):
            q=s
            length=0
            while q+z%2<=4:
                q+=z%2
                z=(3*z+1)//2 if z%2 else z//2
                length+=1
                assert length<20
            lengths.append(length)
        rows.append(lengths)
    assert rows==[[8,4],[7,5],[3,2],[1,4],[0,0]]
    assert sum(map(max,rows))+4==26
    print("ten signed prefixes for one-bit changes")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print(sum(grid(q) for q in range(1,5)), "exact grid distances")
    check_coordinates()
    quasis()
    flip_windows()
