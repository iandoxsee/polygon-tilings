# A dart with many digits and few triangles

Write $D(a)$ for the quadrilateral with vertices $A=(0,1), B=(1,1), C=(1,0), D=(a,a)$ in that order, $a>1$. A dissection may have vertices in the middle of edges. The [three-triangle construction](README.md) has a quadratic ceiling on the reduced numerator of $a$. Here we allow nested dissections.

**Proposed theorem.** For every sufficiently large odd $N$ there is a rational $a=r/d>1$ in lowest terms with $d$ even, such that $D(a)$ has an equidissection into $N$ triangles and

$$
\log r \ \ge\ (1/16-o(1))\,N\log N.
$$

For this sequence the available odd count is $O(\log r/\log\log r)$. Within the two extension rules below, starting with the stated seeds, the maximum of $\log r$ is of order $N\log N$. We make no assertion about the minimum possible count for each individual dart.

For context [Deng and Praton, Theorems 2–4](https://arxiv.org/abs/2308.06423v1) give every odd count at least $r$, and some smaller counts. Their two smaller-count formulas are $r-s$ and $2(r-s)-t$ for $d=2s$ and an odd divisor $t$ of $r-s$. Both exceed $r/2$. Our construction produces counts arbitrarily far below those formulas.

## Two ways to add two triangles

![Both operations on a five-triangle dart. Each adds the two coral triangles.](nested.svg)

Use the positive parameter $y=1/(a-1)$. Starting with $j$ equal triangles write $k=j+2$ and $a'=1+1/y'$ for the new parameter.

| Operation | New $y'$ | Added triangles |
|---|---|---|
| Tip | $jy/k$ | Extend the diagonal from $D$ to $D'=(a',a')$. Add $ADD'$ and $CDD'$. |
| Wings | $(ky+4)/j$ | Insert an affine copy, then add one triangle along each wing. |

In the tip step each new area is $(a'-a)/2=(a-1)/j$, as required. For the wings step take $t=2/k$ and put $A'=A+t(D'-A)$ and $C'=C+t(D'-C)$. The affine map taking $(A,B,C)$ to $(A',B,C')$ takes $D$ to $D'$. Indeed $D=B+(a-1)(2B-A-C)$ and the prescribed formula gives

$$
(a-1)\big(1-(2a'-1)t\big)=a'-1>0.
$$

The map is invertible since its two diagonal eigenvalues in the directions $(1,1),(1,-1)$ are $1-(2a'-1)t$ and $1-t$. The image is the inner dart $A'BC'D'$. Cutting each of the triangles $ABD'$ and $CBD'$ from $B$ to its new side point leaves this inner dart together with $ABA'$ and $CBC'$. Each added area is $t(a'-1)/2=(a'-1)/k$. The affine image preserves equality of the old areas.

Start at $j=5$ with $a=7/4$ or $17/14$, hence $y=4/3$ or $14/3$. They come from the [chord formula](README.md) with $(i,j)=(1,1)$ or $(1,2)$ at count five. Both transformations preserve the property that $y$ has even numerator and odd denominator in lowest terms. Thus $a=1+1/y$ has odd numerator and even denominator.

## Making a large denominator survive cancellation

Apply the **same** word in the two operations to both starting values. Their final difference in the $y$ parameter, with the larger value first, is

$$
\Delta=\frac{10}{3}\prod_{j=5,7,\dots,N-2}
\left(\frac{j+2}{j}\right)^{\epsilon_j},
$$

where wings means $+1$ and tip means $-1$. The additive terms disappear. This difference lets us handle cancellation without predicting it in either individual fraction.

For each odd $j$ in the list from 5 to $N$, let $P_j$ be its prime divisor greater than $\sqrt N$ if one exists, or 1 otherwise. Such a divisor is unique and has multiplicity one. Select a subset of the primes greater than $\sqrt N$ and at most $N$. Put $w_j=\log P_j$ if selected and zero otherwise. Choose the exponent on each step so that the larger weight goes into the denominator. For $N>25$ the selected primes miss 10 and 3. By adding their signed valuations, the reduced denominator of $\Delta$ has logarithm at least

$$
S=\sum_{j=5,7,\dots,N-2}|w_j-w_{j+2}|.
$$

In fact the signed denominator contribution of the selected primes equals $S$. Dropping any net numerator contributions can only increase it.

Select the primes independently with probability $1/2$. Neighbors $j,j+2$ share no odd prime. If the larger log is $u$ and the smaller is $v$, then the expected absolute difference is $u/2$ by averaging the two choices for the larger one, even conditional on the smaller choice. This also holds for $v=0$. Consequently some selection gives

$$
S\ \ge\ \frac12\sum_{5\le j\le N,\ j\ {\rm odd}}\log P_j-O(\log N).
$$

Here we used $u/2\ge(u+v)/4$ and counted each interior term twice.

The sum over $j$ equals

$$
\sum_{\sqrt N<p\le N}(\log p)\left(\frac{N}{2p}+O(1)\right)
=\frac N4\log N+O(N),
$$

where $p$ runs over primes. The first equality counts odd multiples. The second uses the classical first theorem of Mertens, $\sum_{p\le x}(\log p)/p=\log x+O(1)$, and Chebyshev's bound $\sum_{p\le x}\log p=O(x)$.

If the two final $y$ values in lowest terms are $h_i/l_i$, the denominator of $\Delta$ divides $l_1l_2$. At least one $l_i$ is therefore at least $\exp(S/2)$. The corresponding reduced dart numerator $r_i=h_i+l_i$ is larger still. This proves the lower bound. Conversely each step multiplies the unreduced sum of numerator and denominator of $y$ by at most $N+4$. There are $(N-5)/2$ steps, giving the claimed upper order for these rules. ∎

## Reproducible examples

The program chooses the primes in increasing order. When deciding on $p$, edges to larger undecided primes have constant conditional expectation. On the remaining incident edges compare selecting $p$ to omitting it. If their opposite endpoints have selected factors $q_1,\ldots,q_b$ (use 1 if absent), choose $p$ exactly when $p^b\ge(\prod q_i)^2$. This maximizes the conditional expectation using integers alone.

At $N=25$ one output is $a=3706849589/2440842028$. At $N=101$ both seeds produce 57-digit reduced numerators. Run `python3 growth.py 25` to print both fractions, or append `--json` for the triangle coordinates of the larger-numerator example. Each coordinate is a rational string. With no arguments the program runs the finite checks. For both seeds through 51 and at 101 it verifies every signed area and compares the total oriented boundary on every supporting line, including split edges. These identities establish coverage by winding number. The asymptotic estimate uses the argument above.
