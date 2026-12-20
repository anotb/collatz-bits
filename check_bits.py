"""Independent ordinary orbits and finite checks of the constructions."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cover import count, from_end, generate, packed, read_bit, advance
from construct import realize
from two_bits import complete


def replay(x, steps, target=1):
    s, positions = 0, []
    for t in range(steps+1):
        if x == target:
            return (t,s,tuple(positions))
        if x & 1:
            positions.append(s)
            x = 3*x+1
        else:
            s += 1
            x //= 2
    return None


def sharp():
    requests, widths = 0, {}
    for m in [*range(8,24),64,100,128]:
        values = {}
        n = m-1
        for i,j in combinations(range(n),2):
            for a,b in product((0,1), repeat=2):
                x = complete(m,i,a,j,b)
                assert x.bit_length()==m and x>>i&1==a and x>>j&1==b
                if x not in values:
                    values[x] = replay(x,m+10)
                    assert values[x] is not None
                if i==n-3 and j==n-2 and a==b==1:
                    assert values[x][0]==m+10
                requests += 1
        widths[m] = len(values)
    for m in (100,1000,10000):
        for i,j in [(0,1),(0,m-2),(m//2,m-2),(0,m//2),(m-4,m-3)]:
            for a,b in product((0,1),repeat=2):
                x = complete(m,j,b,i,a)
                assert x.bit_length()==m and x>>i&1==a and x>>j&1==b
                assert replay(x,m+10)
    print("two-bit requests", requests, "distinct 100-bit examples", widths[100])


def examples():
    root = Path(__file__).resolve().parent
    short = [int(h,16) for h in (root/"starts.txt").read_text().split()]
    long = []
    for line in (root/"climbs.txt").read_text().splitlines():
        h,t,i = line.split()
        x,t,i = int(h,16),int(t),int(i)
        path = [x]
        for _ in range(t):
            z = path[-1]
            path.append(3*z+1 if z & 1 else z//2)
        assert t>2000 and path.index(1)==t and i<t and path[i]>2**154
        assert path[i]==max(path)
        long.append(x)
    assert len(set(short))==22 and len(set(long))==21
    assert all(replay(x,110) for x in short)
    for deck in (short,long):
        assert all(x.bit_length()==100 for x in deck)
        for i,j in combinations(range(99),2):
            assert len({(x>>i & 1,x>>j & 1) for x in deck})==4
    print("two covers, all 19,404 prescriptions in each, direct ordinary orbits")


def counts():
    checks=0
    for m in range(3,13):
        for extra in (-1,0,2,4,5,7,9,10,12,15):
            successes = [x for x in range(1 << (m-1), 1 << m) if replay(x,m+extra)]
            assert len(successes)==count(m,extra,{})
            for i,j in combinations(range(m-1),2):
                hist = Counter((x>>i&1,x>>j&1) for x in successes)
                for a,b in product((0,1),repeat=2):
                    assert hist[a,b]==count(m,extra,{i:a,j:b})
                    checks += 1
    assert count(100,10,{})==93640
    assert count(100,9,{97:1,96:1})==0
    assert count(100,10,{97:1,96:1})==9390
    print("deadline and mask counts",checks)


def word_tests():
    rng=Random(103)
    different=0
    for _ in range(420):
        L=rng.randint(20,900)
        marks = rng.sample(range(L),rng.randrange(1,9))
        w=[0]*L
        for j in rng.sample(range(L),rng.randrange(0,7)):
            w[j]=1
        wp=packed(w,marks)
        x,s,c=generate(w)
        z,r,d=generate(wp)
        assert (s,c)==(r,d) and len(wp)==L
        assert all((x>>j&1)==(z>>j&1) for j in marks)
        different+=x!=z
        for start,pat in ((x,w),(z,wp)):
            y = start
            for e in pat:
                assert y%2 == e
                y = (3*y+1)//2 if e else y//2
            assert y==3**s+c
    print("preserved terminal states and marked bits on 420 trials, changed",different)


def routing():
    for s in range(5):
        for c in range(3**s):
            for d in (0,1):
                v,w=advance(s,c,d)
                assert 0<=w<3**v and read_bit(v,w)==d
    hits=0
    for q in range(2,8):
        n = 12*q+21
        width = 6*q+10
        m = 3**q
        for y in range(m,2*m):
            if y%3==0:continue
            xs=[]
            for mode in (0,1,2):
                x,odds=from_end(n,q,y,mode)
                xs.append(x)
                a=x
                got=[]
                for j in range(n):
                    if a%2:
                        got.append(j)
                        a=3*a+1
                    assert a%2==0
                    a//=2
                assert a==y and tuple(got)==odds
                hits+=1
            assert (xs[1]^xs[2])%2**width==2**width-1
    print("unit endpoint lifts",hits)


def scatter():
    tried=0
    for target in (1,5,85):
        for pair in combinations(range(99),2):
            for vs in product([0,1],repeat=2):
                fixed=dict(zip(pair,vs))
                w=realize(99,target,fixed)
                assert w and w.start.bit_length()==100
                assert all((w.start >> j & 1)==v for j,v in fixed.items())
                assert replay(w.start,w.steps,target)==(w.steps,w.halvings,w.odd_positions)
                tried+=1
    print("100-bit prescriptions with targets 1, 5 and 85",tried)
    fixed={0:1,7:1,19:0,44:1,56:0,61:1}
    for target in (1,5,85):
        w = realize(99,target,fixed)
        assert w and replay(w.start,w.steps,target)==(w.steps,w.halvings,w.odd_positions)
    # Same clock, many different witnesses.
    starts=set()
    for items in combinations(range(11,40),2):
        w=realize(500,1,{0:1,8:1},extras=items,exact_odds=7)
        assert w and replay(w.start,w.steps)==(w.steps,w.halvings,w.odd_positions)
        starts.add(w.start)
    assert len(starts)==406
    print(len(starts),"distinct first visits at one pair of clocks")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    sharp()
    examples()
    counts()
    word_tests()
    routing()
    scatter()
