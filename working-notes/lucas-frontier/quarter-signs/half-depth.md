# When half the precision already determines the coefficients

[Exact lift](lift29.md) · [Return inequality](Resonance29.lean) · [Separation and reconstruction](HalfDepth29.lean) · [Old factor bound](Product28.lean)

Let $a,b$ be the roots of $X^2-PX+Q$, ordered so that $H=|a|\ge |b|$. Put $B=\max(P^2/4,|Q|)$ and let $T$ be the [full primitive part](audit27.md). We have $B\le H^2$ and $H\ge\sqrt2$.

**Result.** For all admissible pairs,
$$
 T>64 B^4
$$
whenever the roots are real and $n\ge10^4$, or without restriction on the roots for $n\ge10^{17}$. The latter bound uses the classical Baker–Wüstholz theorem on paper. Neither argument uses ABC. These cutoffs concern the **size** of the primitive part only.

At a failure $m=\sqrt T$ is integral. In the stated ranges **even the residue modulo $m$ determines $P^2/Q$ uniquely among ratios of height at most $B$**. Indeed the determinant of two such pairs is bounded by $8B^2<m$, so divisibility by $m$ forces zero. Coprimality then fixes $|P|$ and $Q$. Lean checks the determinant argument in `recover` and `half_unique`. Thus the lift from $m$ to $m^2$ tests a uniquely reconstructed candidate. There are still potentially many $m$ and many initial residues. One cannot conclude that the unique candidate fails the test.

## Why a small primitive part forces an exponentially close return

For $n\ge 10000$, [resonance](Resonance29.lean) proves
$$
 T\le64 B^4 \quad\Longrightarrow\quad
 |a^n-b^n|\le H^{n-\varphi(n)/12}.
$$
Here $\varphi(n)$ counts integers from 1 through $n$ coprime to $n$. The last cyclotomic factor has absolute value $\gcd(n,L)T\le nT$, where $L$ is that same absolute value. The old factors, including $a-b$, have product at most $H^{n-\varphi(n)}\exp(E)$ by [compress](Product28.lean). With the previous choice of scale, [surplus](Pressure28.lean) gives
$$
 E+6\log2\le (5\varphi(n)/6-6)\log H.
$$
Pay $6\log 2+8\log H$ for $T$ and use $\log n\le(\varphi(n)/12-2)\log H$ for the index correction. This proves the displayed inequality.

For real roots of the same sign, the difference of the moduli is $\sqrt{P^2-4Q}\ge1$. For opposite signs it is $|P|\ge1$. Hence $|a^n-b^n|\ge H^{n-1}$, a contradiction. The Lean theorem `separated` takes the modulus gap as input.

## Nonreal roots, on paper

Let $z=b/a$. Here $|z|=1$, $H=\sqrt Q$, and $z$ is nonreal since $a\ne b$ and $P\ne0$. Its primitive polynomial is
$$
 QZ^2-(P^2-2Q)Z+Q.
$$
Thus its degree is two and its absolute logarithmic height is $\log H$. Admissibility gives $z^n\ne1$ by Binet.

We use the two-logarithm form of A. Baker and G. Wüstholz, *Logarithmic forms and group varieties*, J. reine angew. Math. **442** (1993), 19–62, as in [the earlier evaluation estimate](uniform-overlap.md). Specifically,
$$
 \log|1-z^n| > -10^{12}\log H\log(4n).
$$
For details, it suffices to treat $|1-z^n|<1/2$. Choose $k$ so $\Lambda=n\log z-2k\log(-1)$ is the short logarithm of $z^n$, taking the principal logarithms for $z$ and $-1$. Then $0<|\Lambda|\le2|1-z^n|$ and $2|k|\le n+1$. For $k=0$ the same bound follows directly from $|1-z|\ge1/H$ by the polynomial at 1 and $|\log z|\ge|1-z|$. Otherwise the degree-two constant
$$
 18\cdot3!\cdot2^3\cdot64^4\log 8 < 3.1\cdot10^{10}
$$
multiplies the modified heights $\max(h(\alpha),|\log\alpha|/2,1/2)$ of $z,-1$ and the logarithmic coefficient bound $\log(4n)$. The two heights are at most $5\log H$ and $2$ respectively. The displayed estimate includes the loss $\log 2$.

For $n\ge10^{17}$ we have $\varphi(n)>12\cdot10^{12}\log(4n)$. Indeed if $s$ is the number of distinct prime divisors then the $i$th smallest is at least $i+1$, so $n/\varphi(n)\le s+1\le 1+\log_2 n$. At $10^{17}$ the latter bound is below 58 and $\log(4n)<41$. The ratio $n/((1+\log_2 n)\log(4n))$ is increasing thereafter by differentiation. Dividing the return inequality by $H^n$ now contradicts the lower bound. This rules out the entire small-modulus alternative uniformly at large indices. It supplies no parity information about the remaining large modulus.
