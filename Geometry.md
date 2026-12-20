# Geometry of the fastest inputs

Let $F_{n,B}$ consist of the $(n+1)$-bit starts that reach 1 in at most $n+1+B$ ordinary steps. Fix the nonnegative integer $B$. We use the notation and carry identities of [Sections 2–5](output/pdf/fast-bits.pdf). Put

$$
 Q=\left\lfloor\frac{B+1}{\log_2 6}\right\rfloor,\quad M=3^Q,\quad
 R=\lceil\log_2 M\rceil,\quad P=2\cdot 3^{Q-1}.
$$

Assume $Q\ge1$ since otherwise only the power of two qualifies. Distance $d$ is the number of binary digits that differ.

For $B=10$ these sets have four-dimensional growth in a precise sense. Within $h$ bit flips of any center there are at most $O((1+h)^4)$ such starts, independently of the width. Some centers attain this order. In fact, for sufficiently large $n$ the fast set contains an exact copy of a four-dimensional grid, with Manhattan distances multiplied by 54. The corresponding dimension is $Q$ for general $B$.

## 1. Integer coordinates

Record the first $n$ shortcut parities. If there are $s$ odd departures, let $v_1<\cdots<v_s$ be their positions, numbered from zero, and fill the remaining $Q-s$ coordinates with $n$. By (1) in the note each vector determines a single start. In Section 4 we proved

$$
       \|v(x)-v(y)\|_\infty\le R(d(x,y)+Q).
$$

Partition by $s$ and the residues $v_i\bmod P$ for $i\le s$. Within each piece,

$$
       d(x,y)\le\|v(x)-v(y)\|_1.
$$

Indeed after $j$ shortcuts the carry $c_j$ obeys

$$
       2^j c_j\equiv \sum_{i\le s_j} 3^{s_j-i}2^{v_i}\pmod{3^{s_j}},
       \qquad 0\le c_j<3^{s_j},
$$

where $s_j$ is the number of odd positions strictly below $j$. If both counts agree then the residues determine the same carry, hence the same digit at $j-1$. There are at most $\sum_i |v_i(x)-v_i(y)|$ times with different counts, by summing the lengths of the intervals on which the $i$th odd has happened in only one word.

Thus the family splits into a bounded number of pieces with distances comparable to the integer grid distances. For distinct starts the additive $Q$ in the first bound can be absorbed using $d\ge1$.

## 2. An exact grid

Take $s=Q$ and all $v_i$ in the common residue

$$
                 r=n+R+1+3^{Q-1}\pmod P.
$$

As in Section 4, every such vector gives a qualifying start. Confine the $Q$ coordinates to disjoint successive intervals of positions. On these vectors

$$
       d(x,y)=\frac12|v_1(x)-v_1(y)|
                  +\frac13\sum_{i=2}^Q |v_i(x)-v_i(y)|.
$$

To see this, consider the times $j$ after one word has taken the $i$th odd step but before the other has. Their counts are $i$ and $i-1$. With count $p\ge1$, the carry at time $j$ is the representative of $-2^{r-1-j}$ modulo $3^p$. The times in the interval form a whole number of periods. The larger carry therefore runs uniformly through all units modulo $3^i$.

For $i=1$, the smaller carry is zero, and the recovered digit differs half the time. For $i\ge2$ the smaller carry is the reduction of the larger one modulo $3^{i-1}$. Each smaller unit has three lifts. In the lowest lift the corresponding digit is zero, in the highest it is one, and in the middle it equals the smaller digit. Exactly one lift disagrees. Intervals of unequal counts for different ranks are disjoint. This proves the identity.

Use a step of $2P$ for the first coordinate and $3P$ for each remaining coordinate, in consecutive disjoint intervals each of length $\lfloor n/Q\rfloor$. This gives a grid of side proportional to $n$ with all Manhattan distances multiplied by $P$.

## 3. Local covering numbers

For $0\le r\le h\le n$, the maximum, over all centers, of the number of radius-$r$ Hamming balls needed to cover the fast starts within distance $h$ is

$$
                 \Theta_B\left(\left(\frac{1+h}{1+r}\right)^Q\right).
$$

For the upper bound use Section 1 to put the coordinates of the starts in a box of side $O_B(1+h)$. In each piece subdivide into boxes of side $1+\lfloor r/Q\rfloor$ in integer points. One member covers each nonempty box. For the lower bound take a subgrid from Section 2 of side comparable to $1+h$ and diameter at most $h$, choosing the proportionality constant small enough. One radius-$r$ ball contains at most $O_B((1+r)^Q)$ grid points by the distance formula. Bounded values of $n$ or $h$ are covered by adjusting constants.

## 4. Exact counts on each residue of the width

The function $n\mapsto |F_{n,B}|$ is a quasi-polynomial of degree $Q$ with period dividing $P$, valid for all $n\ge0$. Its leading term is $n^Q/(P Q!)$.

For a word with $s\le Q$ odd positions, replace them by distances $n-v_i$ from the end. The carry after $n$ shortcuts is the representative modulo $3^s$ of

$$
                     \sum_{i=1}^s 3^{s-i}2^{-(n-v_i)} .
$$

The acceptance test is $\tau(3^s+c_n)\le B+1-s$. Hence only the ordered residues of the distances modulo $P$ matter. Write $n=wP+l$ with $0\le l<P$. Divide the allowed distances $1,\dots,n$ into $w$ whole periods and a final partial period. A tuple using exactly $j$ nonempty whole periods can choose them in $\binom wj$ ways. Within these periods the possible patterns, including the choices in the partial period, are independent of which whole periods were chosen. This gives an exact nonnegative integer combination of $\binom wj$ for $0\le j\le Q$. The leading term follows from Section 5 of the note.

For example, for 100 bits and ten extra steps the count is 93,640. At the same allowance it is 787,137,783 for 1,000 bits. Even this larger value is an exceptionally small share of the $2^{999}$ starts.

## 5. How many individual flips can stay fast?

With $B=10$, at most **26** single flips below the leading 1 can keep a fast start within the deadline. This is an upper bound, with no assertion of sharpness.

Fix a fast start $x$. There are at most four odd departures among its first $n$ shortcuts. Count their positions separately. Suppose instead that position $j$ belongs to a run of even shortcuts. Let $L$ be the number of steps still in that run, including step $j$, stopping at $n$ if necessary. Suppose $s$ odd steps occurred before position $j$.

Changing bit $j$ gives $y=x\pm2^j$. Up to time $j$ the parities are identical. At that time $T^j(y)=T^j(x)\pm3^s$, by (2) of the note. But $T^j(x)$ is divisible by $2^L$. Thus for the next $L$ shortcuts, the parities for the modified input agree exactly with the parities of the integer $+3^s$ or $-3^s$, using the same rule for negative integers. This follows because the first $L$ shortcut parities depend only on the residue modulo $2^L$.

Only $4-s$ more odd moves are affordable. Starting at the small integers indicated, count steps up to but excluding the first odd move beyond that allowance.

| Earlier odds $s$ | Longest allowed prefix from $+3^s$ | From $-3^s$ | Maximum |
| ---: | ---: | ---: | ---: |
| 0 | 8 | 4 | 8 |
| 1 | 7 | 5 | 7 |
| 2 | 3 | 2 | 3 |
| 3 | 1 | 4 | 4 |
| 4 | 0 | 0 | 0 |

For instance, starting at $-27$ gives $-27,-40,-20,-10,-5$. The fifth departure would be the second odd move. Each value of $s$ can correspond to just one even run, and each $L$ to one possible position in that run. The table contributes at most 22 positions. The four positions set aside at the outset bring the total to 26.

Consequently for a uniform flip among the $m-1$ free digits, the probability of staying within the $m+10$ deadline is at most $\min(1,26/(m-1))$, uniformly over the original fast start. Failing this deadline says nothing about eventual convergence.
