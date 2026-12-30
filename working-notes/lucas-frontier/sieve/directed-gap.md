# Directed ratios at the smaller prime

**Proof draft for review.** Use the [returning-prime hypotheses](lower-overlap.md) with odd radical $m=pq$, $5\le p<q$ primes. In particular the coefficients are coprime, $Q\equiv2\bmod4$, the roots are complex, $n$ is outside $m,2m,4m$, a witness is absent and the valuation of the old prime $q$ in $C_n$ is odd. Write $q\equiv e\bmod p$, $e=\pm1$. For the folded cutoff $K$ put
$$
 J=\lfloor K/q\rfloor,\qquad T=(eK-[e=-1])\bmod p .
$$
Keep this oriented remainder, even when it exceeds $p/2$. For each $\varepsilon>0$ and all sufficiently large $p$ depending only on $\varepsilon$,
$$
             |T-J|\le1\quad\text{or}\quad |T-J|>p^{1-\varepsilon}.
$$
There is no signature test or size comparison beyond the return assumption. This restricts the two smaller endpoints in the [overlap formula](lower-overlap.md), where $D=\min(T,p-1-T)$. Both alternatives remain open. On the reflected side a small $|D-J|$ can correspond to a large $|T-J|$.

In the short alternative we can specify the width exactly. By [the projection law](inertia-overlap.md#5-a-test-at-the-smaller-primes-alone) at the identity, $|D-J|$ has parity $(q-1)/2$. Since $p-1$ is even, $|T-J|$ has the same parity. Hence the only short width is zero for $q\equiv1\bmod4$ and one for $q\equiv3\bmod4$.

![A unique directed hit](directed-gap.svg)

## 1. Keep the direction of an edge

For an interval $S$ of consecutive positions from 1 to $p-1$ define
$$
 N_S(t)=\#\{x<y:\ x,y\in S,\quad y\equiv t x\bmod p\}.
$$
**Claim.** For $S=(\min(J,T),\max(J,T)]$, the parity of $N_S(t)$ is constant for $t=2,\ldots,p-1$. An undirected count adds the contributions at $t$ and $1/t$, losing information.

Represent $t$ by an even integer and take the odd unit slope $r=1-etq$ modulo $m$. Use the product of the sine units at $m$ and $p$ as in [the paired test](compression.md#why-the-paired-equation-holds), now against the [norm at the radical](separated-signs.md#1-just-one-possible-old-prime). The product reduces to a square over $q$ by Frobenius. All other finite symbols are trivial by even valuation or the norm being one modulo four at two. Conjugate both test units together to account for any rescaling. A sign complement contributes zero since the top sine signature has even weight for two distinct prime factors and the bottom is repeated $q-1$ times. At $x$ divisible by $q$ the two signatures agree by $q\equiv e\bmod p$, so restore those positions. Thus
$$
 \sum_{1\le x\le K,\ p\nmid x}
 \left(\lfloor rx/m\rfloor+\lfloor rx/p\rfloor+\lfloor x/p\rfloor\right)
 \equiv0\pmod2 .
$$
Put $y=ex\bmod p$, $z=ty\bmod p$, both in $1,\ldots,p-1$ and distinct. The first floor is $\lfloor-etx/p\rfloor+[z\le x/q]$. In the last two floors use $er$ and $e$ in place of $r$ and 1 by simultaneous negation if necessary. Since $er\equiv e-et\bmod 2p$, this gives $\lfloor-etx/p\rfloor+[z<y]$ modulo two.

Let $C=\lfloor K/p\rfloor+[e=-1]$. The number of occurrences of $y$ is $C+[y\le T]$ modulo two. For $z\le J$ the number through $zq$ is $[y<z]$ modulo two, using $q\equiv e\bmod 2p$ and $y\ne z$. Hence the contribution of $y$ is
$$
 [z<y](C+[y\le T])+[z\le J](C+[y\le T]+[y<z]).
$$
Removing $C([z<y]+[z\le J])$ leaves precisely
$$
             [J<z<y\le T]+[T<y<z\le J].
$$
The removed terms sum to $C((p-1)/2+J)$ by pairing $y$ with $p-y$. The rest counts directed ratios for $t$ or $1/t$ according to orientation. This proves the claim.

## 2. Detecting a short interval anywhere

We prove the following combinatorial statement. If $S=(A,B]$ has length $2\le w=B-A\le p^{1-\varepsilon}$ then, for sufficiently large $p$, the parities of $N_S$ take both values off 1. Reflecting $S$ by $x\mapsto p-x$ replaces ratios by their inverses, so assume $A\le p/2$.

For $1\le r<p-1$ with $r(w-1)<p+A$, a pair at ratio $(r+1)/r$ satisfies $r(y-x)=x$ as ordinary integers. Indeed $x>A$ excludes even one wrap. Thus the count is
$$
       \max\left(0,\lfloor B/(r+1)\rfloor-\lfloor A/r\rfloor\right). \tag{1}
$$
For example in $(9,14]$ modulo 43, $r=5$ gives precisely the edge $10\to12$.

Suppose the conclusion fails along a sequence with $p\to\infty$. Pass to subsequences so each scale ratio used below has a limit, allowing infinity.

**When $A/w^2\to\infty$**, put $l=\lfloor w/2\rfloor$ and $r=\lfloor A/l\rfloor+1$. Then $A<rl<(r+1)l\le B$, $r>w$, and $r(w-1)\le2A+w<p+A$. Hence (1) counts exactly one. Some other ratio has zero hits since $\binom w2=o(p)$. This includes bounded $w$ with growing $A$. If $w,A$ are both bounded the extreme ratio $B/(A+1)$ is unique for large $p$ by ordinary cross multiplication, and again a ratio is absent.

**When $A/w^2$ and $w^2/p$ are bounded** and $w\to\infty$, write $\alpha=\lim A/w^2$, $\lambda=\lim w^2/p$. Choose $r/w=z$ in a fixed closed interval of positive length inside
$$
                        \alpha<z<1/\lambda
$$
using infinity if $\lambda=0$. This is possible since $\alpha\lambda\le1/2$. The size bound holds, and the difference before flooring tends uniformly to $L(z)=1/z-\alpha/z^2>0$. If $A/w\to\infty$, shrink the interval so $L$ stays strictly between two successive integers. The fractional parts of $A/r$ are uniformly distributed by [the reciprocal estimate](power-gap.md#reciprocal-phases), so both adjacent counts occur. If $A/w\to a<\infty$, then $\alpha=0$ and the limiting counts away from jumps are
$$
                     \lfloor(a+1)/z\rfloor-\lfloor a/z\rfloor .
$$
As $1/z$ runs to infinity the first floor has strictly more jumps than the second, so there are isolated unit jumps at arbitrarily large arguments. Choose open subintervals on either side of one such jump. Both parities occur again.

## 3. Above the square-root scale

Finally let $w^2/p\to\infty$, $N=p/w\ge p^\varepsilon$, and $z=r/N\in[3/4,7/8]$. Then $r(w-1)<p$ and
$$
 \frac B{r+1}-\frac A r=\frac{w}{N}\frac{z-A/p}{z(z+1/N)}\to+\infty
$$
uniformly. We need the two floors to differ in parity for some $r$ and agree for others.

If $A/N$ stays bounded, pass to a limit for this ratio and a smaller interval where $\lfloor A/r\rfloor$ is fixed. The reciprocal estimate applies to $B/(2(r+1))$, since $B/N\to\infty$ and $p\le N^{1/\varepsilon}$. Otherwise take $A/N\to\infty$.

Put $X=B/(r+1)$, $Y=A/r$, both individually equidistributed modulo two. We cannot assume joint equidistribution. Instead take a weak limit of the joint distributions on the two circles of length two. For an integer $v$, the mean of $\exp(\pi i(X+vY))$ tends to zero if
$$
 H=\max(|B+vA|/N,B/N^2)\to\infty.
$$
Indeed $(X+vY)/(2H)$ as a function of $z$ is
$$
 \frac{B+vA}{2NH z}-\frac{B}{2N^2 H z(z+1/N)}.
$$
Along further subsequences it converges with all derivatives to a nonzero linear combination of $1/z$ and $1/z^2$. For clarity, choose an integer $l>1/\varepsilon+1$ and a shift $h\sim NH^{-1/l}$. Then $h\to\infty$, $h=o(N)$. Apply the usual van der Corput differencing inequality $l$ times with shifts $jh$, $1\le j\le L$, first keeping $L$ fixed. As in [the reciprocal proof](power-gap.md#reciprocal-phases), the final phases converge uniformly to the $l$th derivative of this limit times $j_1\cdots j_l$, by the integral formula for finite differences. The corresponding normalized sums tend to integrals. These tend to zero as the product grows by splitting away from finitely many stationary points and changing variables. Thus the average absolute final correlation tends to zero as $L\to\infty$, and the iterated inequality gives the assertion.

At most one frequency $v$ can escape this estimate, since $A/N\to\infty$ (pass to a diagonal subsequence). Neither $1$ nor $-1$ can escape since $w/N\to\infty$. Put $g(x)=(-1)^{\lfloor x\rfloor}$. Its Fourier coefficients on the circle have magnitude $2/(\pi|v|)$ for odd $v$ and zero otherwise. Consequently in the limiting distribution
$$
 \left|\mathbb E\,e^{\pi iX}g(Y)\right|\le 2/(3\pi),
 \qquad \left|\mathbb E\,e^{\pi iX}g(X)\right|=2/\pi .
$$
Fourier approximation in mean square suffices since each marginal is uniform. But constant parity in (1) would give $g(X)=\pm g(Y)$ with one fixed sign after passing to a subsequence. The discontinuities have zero limiting measure. This contradiction completes the proof.

[DirectedGap.lean](DirectedGap.lean) checks the pointwise cancellation in §1 and the no-wrap implication in §2. Run `python3 audit_directed_gap.py` for finite tests. Neither checks the analytic estimates or the arithmetic reciprocity argument. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.

To reproduce the seven Lean checks in these four drafts run `bash verify_directed_gap.sh | diff - directed-gap-lean.txt`.
