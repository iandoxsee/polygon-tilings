# How many coefficient primes must a scalable argument handle?

[Finite count](coefficient_profile.py) · [Sign-test reduction](scaling.md) · [Negative row C](low-turns.md) · [Signed strides](signed-stride.md)

**Conclusion.** A theorem covering *every* set of at most two missing primes would be valuable at radius 1,000. If applied only to coefficients with at most two primes in their square class, its extra share tends to zero as the radius grows. The same is true of **every fixed cap**. There are two different transition scales, one near $\log\log B$ primes and another near $2\log\log B$. A single theorem for each arbitrary finite list, even with terrible dependence of the index cutoff on that list, would cross both.

This is a counting result about the reach of the criteria. It proves no new sign-test nonvanishing. It also does not require the rank conjecture. The projections below describe what would follow from the corresponding all-index inputs in [the research report](parallel.md).

## 1. The two populations

Count eligible signed pairs in $|P|,|Q|\le B$ as in the [original census](../census/README.md). Use $r=|Q|$ and, for even $P$, $h=|P|/2$. Write $\operatorname{sf}_o$ for the product of the odd primes occurring to odd exponent. Put $K=\omega(D)$, the number of primes in that product. Use the following direct rows, with $P$ even, $Q$ odd and real distinct roots throughout.

| Population | Condition | $D$ | Limiting share of all eligible pairs |
|---|---|---|---:|
| Positive | $Q>0$ and either $4\mid P$ or $Q\equiv3\pmod4$ | $\operatorname{sf}_o(r)$ | $1/8$ |
| Negative | $Q<0$ and $2\parallel P$ | $\operatorname{sf}_o(r(h^2+r))$ | $1/12$ |

The negative population includes **both** odd residue classes, using [Low powers of two](low-turns.md). We count whole rows, including small overlaps with earlier proofs. At $B=1000$, running `python3 coefficient_profile.py` gives the following direct counts before removing overlaps.

| $K$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Positive | 6,384 | 149,846 | 118,522 | 16,708 | 0 | 0 | 0 | 0 | 291,460 |
| Negative | 44 | 3,564 | 37,880 | 76,566 | 61,118 | 20,998 | 2,530 | 40 | 202,740 |

So the two-prime cap includes 94.3% of the positive population and 20.5% of the negative one in this box. These counts measure the size of the input list, even when another argument settles the pair.

## 2. A limiting law

Put $L=\log\log B$. Choose uniformly in either population. Use $c=1$ in the positive population and $c=2$ in the negative. As $B\to\infty$,
$$
           \frac{K-cL}{\sqrt{cL}}\quad\Longrightarrow\quad N(0,1).
$$
The same law holds for the size of the missing list when the index is independently uniform from 1 through any $X=X(B)\ge1$. For the all-index target one must in particular allow the full list, since infinitely many indices are coprime to $D$.

**Proof by small prime moments.** Treat each allowed residue class of $h,r$ modulo 4 separately in the rectangle $h\le B/2,r\le B$. The real-root restriction discards $O(B^{3/2})$ points. Initially impose coprimality only at the odd primes up to a fixed $M$. These restrictions are a finite union of classes modulo a fixed modulus. Primes $p>M$ dividing both coordinates cost at most $O(B^2\sum_{p>M}p^{-2})$ points in total. The fully coprime populations have positive density by the convergent Euler product. Thus it suffices to prove the law with each fixed finite sieve, then let $M$ grow in the distribution functions.

Write $f=r$ or $r(h^2+r)$, respectively. For odd $p>M$, the fraction of pairs modulo $p$ with $p\mid f$ is
$$
              \rho_p=1/p\quad\text{or}\quad 2/p-1/p^2.
$$
Indeed $r=0$ and $r=-h^2$ intersect only at $(0,0)$. Let $z=B^{1/L^{1/4}}$. For any fixed $j$, a product of at most $j$ indicators $1_{p\mid f}$ with $M<p\le z$ has expectation equal to the product of $\rho_p$ over the distinct primes, up to $O_M(z^j/B)$. This follows by counting the residue classes of each coordinate modulo the product of the distinct primes within the fixed progression, and applying CRT. The total error in each fixed centered moment of order $j$ is $O_{M,j}(z^{2j}/B)=o(1)$, by expanding the centered products.

For independent Bernoulli variables of these probabilities both mean and variance of the sum are $c\log\log z+O_M(1)=cL+O_M(1+\log L)$ by the prime harmonic sum. The centered moments after normalization tend to the Gaussian ones. Indeed singleton factors vanish, every multiplicity at least two costs $O(\rho_p)$, and only pairings contribute at leading order. Repeated choices among the pairs are negligible since $\sum\rho_p^2$ is bounded. The Gaussian is moment determinate. This proves the law for distinct small prime divisors of $f$.

There are deterministically $O(L^{1/4})$ primes above $z$ since $f=O(B^3)$. The small primes lost on taking the squarefree part are bounded in expectation. For $p^2\mid f$ one needs $p^2\mid r$, $p^2\mid h^2+r$, or $p\mid h,r$. Their combined probability is $O_M(p^{-2}+1/B)$ by counting $r$ for each $h$, and counting common multiples separately. Summation to $z$ suffices, and the primes through $M$ cost $O_M(1)$. Hence all changes are negligible on the $\sqrt L$ scale. This proves the assertion for $K$.

Finally the expected number of primes deleted by the independent index is bounded uniformly in $X$. For $p\le z$, multiply the bound $O(1/p+1/B)$ for $p\mid f$ by $\lfloor X/p\rfloor/X\le1/p$. Conditioning on full coprimality costs only a bounded factor. For $p>z$ use $O(L^{1/4}/z)$. Markov's inequality finishes the claim.

## 3. Consequences for effort and coverage

The three admissible parity types of coprime pairs have equal limiting weight by the odd-prime sieve and counting modulo 2. The same sieve leaves the admissible lifts modulo 4 or 16 equally weighted. Degenerate pairs, axes and nonreal roots contribute $o(B^2)$. Thus the earlier odd-odd and $v_2(Q)=1,2,3$ rules give $1/3+(7/8)/3=5/8$. Square-$|Q|$ exceptions and fixed square classes cost $O(B^{3/2})$ for each fixed class, using $\gcd(r,h^2+r)=1$ in the negative population. Nontrivial ordinary sampling costs at most $O(B^{3/2})$ because $|Q|$ must be a perfect power or 1. [Signed strides](signed-stride.md) also have zero density. Among even-$P$, odd-$Q$ pairs, the positive population takes $\tfrac12\cdot\tfrac34$ and the negative population $\tfrac12\cdot\tfrac12$. This gives the weights in §1.

Let $k=k(B)$ be a hypothetical limit on the number of coefficient primes treated in full. Credit only the earlier rules and the two populations with $K\le k$. With $\Phi$ the standard normal distribution function, the resulting fraction is
$$
 \frac58+\frac18\Phi\!\left(\frac{k-L}{\sqrt L}\right)
      +\frac1{12}\Phi\!\left(\frac{k-2L}{\sqrt{2L}}\right)+o(1).
$$
Convergence of the distribution functions is uniform since the limit is continuous. No rate is asserted for small boxes.

| Hypothetical full-list budget | Limiting fraction of all eligible coefficients |
|---|---:|
| Fixed cap, or $k/L\to a<1$ | $5/8$ |
| $k/L\to a$ with $1<a<2$ | $3/4$ |
| $k/L\to a>2$, or every finite list | $5/6$ |

Even the last line leaves three positive-density gaps. They are $4\mid P,Q<0$ with odd $Q$ (share $1/12$), $2\parallel P,Q>0,Q\equiv1\pmod4$ (share $1/24$), and $16\mid Q$ (share $1/24$). Nonreal coefficients still need a separate proof despite their zero limiting share.

**Research priority.** On the sign side, seek a proof that works with an arbitrary fixed list, beginning at prime index levels where every coefficient prime may be missing. The list may be fixed before the index tends to infinity. No bound uniform in the list is required for Granville's question. On the arithmetic side, the largest remaining population after that step would be odd negative $Q$ with $4\mid P$. A proof treating only new fixed square classes cannot close a positive fraction of that gap.
