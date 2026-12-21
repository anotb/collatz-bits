# Fast Collatz paths with prescribed bits

One Collatz step halves an even number or triples an odd number and adds 1. How many steps does it take to get to 1?

Start with a 1 followed by 99 blanks. Pick any two blanks and put a 0 or 1 in each. **There’s always a way to fill the other 97 places so the number reaches 1 within 110 steps.**

Why 110? Set the third and fourth digits from the left to 1. Even the fastest completion needs 110 steps. For example, take the binary number `1011` followed by 96 zeros. The zeros disappear in 96 halvings, leaving 11, which takes 14 more steps.

The same rule works for any bit length $m\ge 8$. The smallest deadline that works for every choice is exactly $m+10$.

[Paper (PDF)](output/pdf/fast-bits.pdf) · [Interactive example](https://collatz-bits.unsol.dev/) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean)

## What one more bit can do

For every choice of two bits there’s a pair of 100-bit starts that agree with you and differ in one other bit. One gets to 1 in at most 110 steps. The other takes at least 1,289. The change adds just 1, 2, 4 or 8 to the starting number.

For example, both starts below have a 1 in the third and fourth positions.

| Start | Steps to 1 |
| ---: | ---: |
| `939000355063438544973505844560` | 110 |
| `939000355063438544973505844562` | 1,506 |

## Try a pair

The code counts from 0 on the right. For a 100-bit number, the third and fourth positions from the left are 97 and 96 in the code. The second example fixes two bits far apart.

```python
from two_bits import complete, first_hit

for x in (complete(100, 96, 1, 97, 1), complete(100, 7, 0, 88, 1)):
    print(x, first_hit(x, 110))
```

The entire list of 100-bit starts that meet this deadline has 93,640 members. The 22 rows in [the example](lean/Example.lean) cover all 19,404 prescriptions. Each row is also given as 25 hexadecimal digits in [starts.txt](starts.txt).

The [42 pairs](flips.txt) are a separate construction. Each line lists the smaller start in hexadecimal, the position to change and the two ordinary step counts, in that order. Here is a direct lookup for any two chosen positions.

```python
from pathlib import Path

fixed = {97: 1, 96: 1}
for line in Path("flips.txt").read_text().splitlines():
    h, k, t, u = line.split()
    x, k = int(h, 16), int(k)
    if k not in fixed and all(x >> i & 1 == v for i, v in fixed.items()):
        print(x, t, x + 2**k, u)
        break
```

There is also a [list of 21 starts](climbs.txt) that covers every request, all taking more than 2,000 steps and exceeding $2^{154}$ along the way. Each row gives the hexadecimal start, its step count to 1 and the step when it reaches its maximum. Matching short and long starts from the two independent lists can differ in many digits.

## What survives at every length?

Take any $m$-bit start reaching 1 within $m+10$ steps, with $m\ge8$. Protect two arbitrary nonleading digits. Some other nonleading bit can be flipped to give a start that cannot reach 1 before step

$$
    m-1+\frac{31}{120}(m-7).
$$

The delay bound grows linearly. In the general statement, whether the modified start ever reaches 1 is left open. At 100 bits every pair in the table has been followed all the way to 1.

## What changes with the deadline?

Imagine testing binary inputs by arranging them as rows in a table. To cover every pair, any two columns must show 00, 01, 10 and 11. With no step limit, $O(\log m)$ rows suffice for $m$-bit numbers.

Requiring every row to reach 1 within a constant number of steps above its bit length makes the table much longer. At any fixed deadline of this form that allows full coverage, pairs and triples need linearly many rows, and groups of four or five need quadratically many. For pairs and triples an extra allowance of eight times the base-two logarithm of the width suffices to return to logarithmic size for all sufficiently large widths.

If some start never reaches 1, then for any fixed number of prescribed bits, every pattern at every sufficiently large bit length would admit both outcomes. In fact two completions could differ in just one bit, with one reaching 1 in $m+O(1)$ steps and the other never reaching it. Section 3 gives the argument.

## Verification

Run `lake build` to check the proofs and print the axioms of the four results in [Solution.lean](Solution.lean). [Challenge.lean](Challenge.lean) states the same results separately for Comparator. Its four placeholders are outside the proof dependencies.

Lean 4.35.0 checks the sharp deadline at every length from 8 onward, all three lists, the neighboring starts in Section 2, the all-length one-bit delay in Section 2.1 and the general high-path bounds in integer form. The proof that 1,289 is the largest guaranteed step count for the second path uses a separate exact check in Python. The general counting, target and covering-array results in Sections 3–9 are paper arguments. The logarithmic allowance uses a [fast convergence count](https://github.com/anotb/collatz-density) and [adjacent orbit synchronization](https://arxiv.org/abs/2611.39424).

Use Python 3.11 or later and stock Lean 4.35.0 with its matching leanchecker.

```
python -IB verify_lean.py
python -IB check_bits.py
python -IB check_flips.py
python -IB check_geometry.py
```

The first command builds in an empty temporary directory, replays each module, checks the axioms and compares all three lists with the Lean source. An optional argument gives the toolchain bin directory. The second checks the constructors against ordinary trajectories and compares small counts with exhaustive searches. The third checks all 42 pairs and the sharpness calculation in Appendix A. The fourth tests the grid and counting identities at small dimensions.

For an optional independent check, run `python -IB check_deadline_100.py`. Inverting ordinary steps from 1 leaves 98 of the 19,404 two-bit prescriptions uncovered at 109 steps and none at 110.

| File | Contents |
| --- | --- |
| [Small](lean/Small.lean), [Bases](lean/Bases.lean) | Ordinary map, hitting times and finite examples |
| [Lifts](lean/Lifts.lean), [Upper](lean/Upper.lean) | Extending an input without increasing its excess time |
| [Lower](lean/Lower.lean), [TwoBits](lean/TwoBits.lean) | The obstruction at 1011 and 1111 and the exact theorem |
| [Height](lean/Height.lean), [HighBits](lean/HighBits.lean) | A high completion at every width |
| [Example](lean/Example.lean), [Long](lean/Long.lean), [Contrast](lean/Contrast.lean) | The two lists of 22 and 21 starts |
| [Flip](lean/Flip.lean) | Pairs that differ in one of the last four digits |
| [Perturb](lean/Perturb.lean), [Unused](lean/Unused.lean), [AllLengths](lean/AllLengths.lean) | Effect of changing one input bit during a long string of halvings |
| [two_bits.py](two_bits.py) | Direct construction for any two prescribed bits |
| [cover.py](cover.py) | Exact finite counts, rearrangement of odd steps and lifting a short endpoint |
| [construct.py](construct.py) | More prescribed bits and other targets, with an explicit search budget |
| [Geometry](Geometry.md) | Grid structure, exact counts by width and the 26-flip bound |
| [Extensions](Extensions.md) | Finite decision procedure, progressions and other multipliers |

To rebuild the note, install ReportLab, pypdf and Tectonic, then run `python -B paper/build.py`.
