# Further consequences of the carry calculation

These arguments use the notation of [Fast Collatz paths with prescribed bits](output/pdf/fast-bits.pdf). The ordinary map sends an odd integer to $3x+1$. Its shortcut $T$ includes the following division by two.

## 1. An algorithm for the shortest universal deadline

Fix $k\ge1$. Given a proposed excess $B$ in the deadline $m+B$, one can decide whether **every sufficiently large bit length** admits all $k$-digit prescriptions.

Write $n=m-1$, $Q=\lfloor(B+1)/\log_2 6\rfloor$ and $P=2\cdot 3^{Q-1}$. If $B<0$ no allowance can cover all prescriptions, so assume $B\ge0$. If $Q=0$, only powers of two qualify. Otherwise process the lower $n$ bits from right to left. The possible states are

$$
            (s,c),\qquad 0\le s\le Q,\quad 0\le c<3^s.
$$

Start at $(0,0)$. An input bit $d$ gives parity $e=(3^s d+c)\bmod2$, sending the state to

$$
       \left(s+e,\;\frac{3^{s+e}d+3^e c+e}{2}\right).
$$

Discard states above $Q$. At the end accept precisely if $3^s+c$ reaches 1 in $B+1-s$ ordinary steps or fewer. No earlier hit before the $n$th shortcut is possible. The machine uses at most $(3^{Q+1}-1)/2$ states before rejection. The function **count** in [cover.py](cover.py) counts all consistent starts without iterating over the starts. For fixed $B$, the number of transitions used is linear in the width. Arithmetic on counts still has a bit cost.

The inverse question has a second finite description. Put marks at the times just after the prescribed input bits, and at 0 and $n$. A marked digit is determined by the state there. For any pair of states, reachability along a segment of length $L\ge(Q+1)P$ depends only on $L\bmod P$. One can remove whole periods from every run of even shortcuts without changing the end state. What remains has at most $Q$ odds and $Q+1$ runs shorter than $P$, hence length at most $(Q+1)P-1$. Conversely insert as many whole periods as needed at one end.

For $n\ge(k+1)(Q+2)P$, some segment has length at least $(Q+2)P$. Shortening this segment by $P$ or lengthening it by $P$ preserves attainability, including failure. A final segment of length zero is left alone. It follows that the set of $n$ for which some request fails is eventually periodic with period dividing $P$. A finite initial test and one period therefore suffice. Since Section 3 of the note supplies some finite budget, searching $B$ upwards terminates at the least eventual budget. This procedure can be expensive.

## 2. Adding a fixed arithmetic progression

Let $a>0$ be prime to 3. Fix $k,d$, a positive modulus $m_0$ and residue $r$. For every sufficiently large width, every compatible choice of at most $k$ binary digits has $\gg n^d$ completions $x\equiv r\bmod m_0$ first hitting $a$ in $n+O(1)$ ordinary steps. Compatibility means that, where both specify a low binary digit, the values agree.

Factor $m_0=2^e3^\rho u$ with $\gcd(u,6)=1$. Add the $e$ low digit requirements. If $u>1$, put $o=\operatorname{ord}_u(2)$ and $t=1+\nu_3(o)$. For $u=1$ use $o=1$ and $t=1$.

In the blank band construction choose $q\ge k+e+d+(u-1)+t$ large enough to meet the leading interval. After the low part, reserve $u-1$ odd departures, each with its own ordered pair of consecutive places $w_i,w_i+1$. Use disjoint pairs in increasing order. Follow these with fixed odd positions, leaving only the final one $v$ adjustable. The reserved positions have coefficients $3^{q-i}$ divisible by $3^t$. Here $i$ is the rank among all odd departures.

Write $B=2^D a-\sum_{i<q}3^{q-i}2^{v_i}$. The final exponent must satisfy

$$
                  2^v\equiv B-3^q r\pmod {3^{q+\rho}u}.
$$

With the first choices in the pairs, solve this first modulo $3^{q+\rho}$, giving $v_0$. The right hand side is always a unit there. Every choice of the pairs preserves it modulo $3^t$. Hold $v\equiv v_0\bmod o$. Changing a given pair changes $B$ by a unit modulo $u$, and these $u-1$ choices attain every residue. Indeed adjoining a translate by a unit to a nonempty proper subset of the cyclic group increases its size. Choose the pairs to satisfy the equation modulo $u$.

Finally solve the updated equation modulo $3^{q+\rho}$. Its prescribed exponent class modulo $2\cdot3^{q+\rho-1}$ agrees with $v_0$ modulo $2\cdot3^{t-1}$, which is a multiple of the common divisor of $o$ and $2\cdot3^{q+\rho-1}$. The two exponent conditions are therefore compatible. A sufficiently long fixed band contains a representative in the required order. All growth and first-visit estimates are unchanged.

The count of prescribed digits and the modulus are fixed. The construction supplies no uniform cost as the modulus grows.

## 3. Replacing 3 by an odd multiplier

Use the rule $x\mapsto b x+1$ at odd values for any fixed odd $b\ge3$. For the same target $a$ the following finite criterion is necessary and sufficient for the existence result of Section 3 of the note at **every fixed strength** $k$. Set

$$
 o=\operatorname{ord}_b(2),\qquad
 t=\max_{p\mid b}\left\lceil\frac{\nu_p(2^o-1)}{\nu_p(b)}\right\rceil,\qquad
 H_j=\langle2\rangle\pmod {b^j},
$$

where the maximum is over prime divisors. The criterion is

$$
            a\bmod b^t\in H_t+bH_t+\cdots+b^{t-1}H_t.
$$

For necessity choose the lowest $t$ input bits to force the first $t$ shortcut parities to be odd. The digit recurrence works for odd $b$. Large starts cannot first reach the fixed target in that short prefix. In the formula for any visit, divide by the power of two counting all halvings and reduce modulo $b^t$. The last $t$ odd terms give the required sum. This works even if the final odd step is unpaired.

For sufficiency, if $j\ge t$ the elementary odd-prime lifting formula gives

$$
   \operatorname{ord}_{b^j}(2)
        =o\prod_{p\mid b} p^{j\nu_p(b)-\nu_p(2^o-1)}.
$$

Indeed every exponent returning 1 is $o h$ and its valuation at each $p$ in $2^{oh}-1$ is $\nu_p(2^o-1)+\nu_p(h)$. This follows by expanding a power congruent to 1 modulo $p$, first for an exponent prime to $p$ and then for powers of $p$. Thus $H_j$ is exactly the full inverse image of $H_t$. Write $a=\sum_{i=0}^{t-1} b^i h_i$ modulo $b^t$. Choose $q$ with enough room for $t$ final odd positions. Use $\log_2 b$ to choose the leading interval as before. In the blank band insert every remaining odd except these $t$ positions. Next, in order $i=t-1,\ldots,1$, choose positions with $2^{v_{q-i}}\equiv2^D h_i\bmod b^t$. The remaining right hand side for $2^{v_q}$ reduces to $2^D h_0$ modulo $b^t$, hence lies in $H_q$. Solve for the last position and finish as for 3.

For $b=3$ this gives precisely $3\nmid a$. For $b=21$ and $a=1$, a check modulo 21 alone misses the obstruction. The last odd number before a pure halving tail to 1 would be $(2^e-1)/21$ with $6\mid e$. Since $2^6-1=63$, that odd number is a multiple of 3. No earlier odd departure can lead to it. Consequently every start reaching 1 uses at most one odd departure before the first visit, and sufficiently large starts with two forced initial odd departures never reach 1.
