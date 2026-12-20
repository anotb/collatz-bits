"""Prescribe scattered input bits and land at a given target.

n counts bits below a fixed leading one. Positions count from the right.
All choices use integer arithmetic. None signifies exhaustion of a search
budget and is never evidence of impossibility.
"""
from dataclasses import dataclass
from collections.abc import Mapping, Iterable


@dataclass(frozen=True)
class Path:
    start: int
    target: int
    halvings: int
    odd_positions: tuple[int, ...]  # on the shortcut clock

    @property
    def steps(self) -> int:
        return self.halvings + len(self.odd_positions)


def prefixes(fixed, extras):
    """Possible cuts. H is the numerator correction at the cut."""
    first_cut = max(extras, default=-1)
    h, m = 0, 1
    odds = []
    if first_cut < 0:
        yield -1, h, m, tuple(odds)
    for j in sorted(set(fixed) | extras):
        odd = j in extras
        if not odd:
            modulus = 1 << (j+1)
            low = (-h * pow(m, -1, modulus)) % modulus
            odd = (low >> j) != fixed[j]
        if odd:
            odds.append(j)
            m *= 3
            h = 3*h + (1 << j)
        if j >= first_cut:
            yield j, h, m, tuple(odds)


def bridge(u, q, top, cut, h, m, prefix):
    """Reserve the lowest open odd position for the final congruence."""
    peeled = []
    for _ in range(q - len(prefix) - 1):
        # In every six consecutive places two work, modulo 9.
        for v in range(top, max(cut, top-6), -1):
            left = u - (1 << v)
            if left > 0 and left % 9 in (3, 6):
                u = left // 3
                peeled.append(v)
                top = v-1
                break
        else:
            return
    modulus = 3*m
    u -= 3*h
    wanted = u % modulus
    power = pow(2, cut+1, modulus)
    for v in range(cut+1, min(top, cut+2*m)+1):
        if power == wanted:
            return (u - (1 << v)) // modulus, prefix + (v,) + tuple(reversed(peeled))
        power = 2*power % modulus


def realize(n: int, a: int, fixed: Mapping[int, int], *,
            extras: Iterable[int] = (), budget: int = 24,
            exact_odds: int | None = None) -> Path | None:
    """Construct a first visit, using at most budget odd steps.

    extras is a set of additional compulsory odd shortcut positions. Set
    exact_odds to request a fixed clock shared by several constructions.
    """
    if n < 1 or a < 1 or a % 3 == 0 or budget < 1:
        raise ValueError("need n, budget and a positive, with a prime to 3")
    if any(not 0 <= j < n or y not in (0,1) for j,y in fixed.items()):
        raise ValueError("use positions 0 through n-1, each with one binary value")
    extras = set(extras)
    if set(fixed) & extras or any(not 0 <= j < n for j in extras):
        raise ValueError("extras must be free positions")
    if exact_odds is not None and not 1 <= exact_odds <= budget:
        raise ValueError("the requested clock must be in the search budget")
    parts = list(prefixes(fixed, extras))
    for q in ([exact_odds] if exact_odds else range(1, budget+1)):
        mq = 3**q
        D = ((mq << n) // a).bit_length()
        if D < 1:
            continue
        u = a << D
        natural = u // mq
        if natural.bit_length() != n+1:
            continue
        for cut, h, m, prefix in parts:
            if len(prefix) >= q:
                break
            upper = [j for j in fixed if j > cut]
            if any((natural >> j & 1) != fixed[j] for j in upper):
                continue
            # Certified clearance to the lower endpoint of the high-bit cell.
            j0 = min(upper, default=n)
            room = u - (natural >> j0 << j0)*mq
            vmax = ((room << (q-1)) // (mq-(1 << q))).bit_length() - 1
            top = min(vmax, n - a.bit_length(), D-1)
            if top-cut < q-len(prefix):
                continue
            result = bridge(u, q, top, cut, h, m, prefix)
            if result is not None:
                x, odds = result
                assert x.bit_length() == n+1
                assert all((x >> j & 1) == y for j,y in fixed.items())
                return Path(x, a, D, odds)
    return None


if __name__ == "__main__":
    fixed = {0:1, 7:1, 19:0, 44:1, 56:0, 61:1}
    for target in (1,5,85):
        print(realize(99, target, fixed))
