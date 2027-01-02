# Can one prime carry the whole primitive part?

[Square lift](signed-lift.md) · [Angular exclusion](geometry31.md) · [Independent gap and unit-equation bounds](audit31.md) · [Checks](blocks-checks.txt)

The previous reconstruction identifies a small ratio from one large modulus. A single prime power can supply that modulus. Here we rule out this possibility under a quadratic character condition and get **separate reconstructions from coprime moduli** in a hypothetical failure. The character condition has no restrictions on the number of prime factors of the index. The [angular result](geometry31.md) does not need it at all.

## Statement

Use coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q\ne0$ and $P^2\ne Q$, and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Let $n>30$, $\phi=\varphi(n)$, and $\alpha,\beta$ be the characteristic roots with $H=|\alpha|\ge|\beta|$. Put $B=\max(P^2/4,|Q|)\le H^2$. We have $H\ge\sqrt2$. As in [the signed factorization](signed-lift.md), set
$$
 L=|\Phi_n(\alpha,\beta)|,\qquad g=\gcd(n,L),\qquad T=L/g.
$$
Here $\Phi_n$ is homogeneous. The integer $T$ keeps all multiplicities of the primitive primes. They are odd and miss $nQ\Delta$. The rule fails exactly when $T$ is square.

For a nonzero integer $D$, let $\chi_D$ be the primitive quadratic character of its square class and $f_D$ its conductor, the absolute fundamental discriminant. For a positive square use the trivial character of conductor 1. Define
$$
 A(D)=\begin{cases}
 f_D\mid n & n\text{ odd},\\
 f_D\mid 2n\ \text{and}\ f_D\nmid n & n\text{ even}.
 \end{cases}
$$

| Test | Condition |
|---|---|
| 1 | $\Delta<0$ and $f_\Delta\mid n$ |
| 2 | $Q>0$ and $A(Q)$ |
| 3 | $Q\Delta<0$ and $A(Q\Delta)$ |

If one test holds take $r=2$. If at least two hold then all three hold and take $r=4$. Without any test the splitting conclusion below is unavailable. For example every positive square $Q$ passes test 2 at every odd index. For fixed negative $\Delta$, test 1 covers every multiple of $f_\Delta$.

**Paper theorem.** When $r$ is defined, the primitive part factors as $T=\prod_C T_C$ into $r$ pairwise coprime positive integers. Each satisfies
$$
 T_C>(8B^2)^2
$$
for real roots at $n\ge2048$, and for all roots at $n\ge10^{17}$. For nonreal roots already at $n\ge10^{10}$ at most one block can miss that bound. Thus in the first two ranges there are at least $r$ distinct primitive primes. In particular $T=p^a$ is impossible for **every** exponent $a\ge1$ there. With four blocks at least three primes are forced from $10^{10}$ onward.

At a failure each $T_C=u_C^2$. Each large block would then separately identify the same coefficient ratio from $P^2/Q\bmod u_C$ among pairs of height at most $B$, since a nonzero determinant is at most $8B^2$. Simultaneous recovery does not prove that a lift is impossible. The proof excludes a particular way that it could succeed. Neither the splitting result nor the angular estimate uses ABC.

## An integral partition before reduction

Put $w=e^{\pi i/n}$, choose $t^2=Q$, and use the $2\phi$ indices $j\bmod 2n$ with $\gcd(j,n)=1$. Label each index by all tests that hold. The label for test 1 is $\chi_\Delta(j)$. For the others it is $\chi_D(j)$ at even $n$, and $(-1)^j\chi_D(j)$ at odd $n$, with $D=Q,Q\Delta$ respectively.

At even $n$ the kernel from the units modulo $2n$ to those modulo $n$ is $\{1,1+n\}$. A character of conductor dividing $2n$ is nontrivial on that kernel precisely when its conductor does not divide $n$. Thus adding $n$ to $j$ flips labels 2 and 3 and preserves label 1. At odd $n$ the parity factor does the same job. Negation flips label 1 when present. Multiplication of the quadratic characters on common units corresponds to multiplication of square classes. Together with the sign conditions, this shows that any two tests imply the third, and in that case the product of the three labels is one. Hence each nonempty label class $C$ has $2\phi/r$ members.

Use the algebraic integers
$$
 b_j=\alpha w^{-j}+\beta w^j-2t=\frac{(\alpha-tw^j)^2}{\alpha w^j},
 \qquad X_C=\left|\prod_{j\in C}b_j\right|^2 .
$$
The product of all $\alpha-tw^j$ equals $\prod_{a\bmod n,\,(a,n)=1}(\alpha^2-Qw^{2a})=\alpha^\phi\Phi_n(\alpha,\beta)$. Thus $\prod_C X_C=L^4$.

To see integrality, let an automorphism of $\mathbb Q(w,t,\sqrt\Delta)$ act on $w$ by exponent $a$ and on $\sqrt\Delta,t$ by signs $\delta,\epsilon$. Then
$$
 \sigma b_j=\epsilon b_{\delta a j + [\epsilon=-1]n}.
$$
By the standard quadratic Gauss sum description of quadratic subfields of cyclotomic fields, $\chi_D(a)$ is the sign on $\sqrt D$ whenever the conductor divides $2n$. For tests 1, 2 and 3 these signs are $\delta,\epsilon,\delta\epsilon$ respectively. Since $\chi_D(-1)=\operatorname{sign}(D)$, the displayed index change preserves each active label. The square of the product on a class is therefore a rational algebraic integer. Its absolute value is $X_C$, a positive integer.

Fix **one** prime above a primitive $p$ in this common field. The reduction of $w$ has order $2n$ as $p\nmid 2n$, and $\alpha,\beta,t$ are units there. Divisibility $p\mid X_C$ implies that some $b_j$ in $C$ vanishes after reduction. But then $w^j=\alpha/t$, allowing only one index on the entire grid. This proves separation even for arbitrarily high powers. Assign every primitive prime power to its unique class. It follows that
$$
 X_C=d_C T_C^4,\quad \prod_C d_C=g^4,\qquad
 \text{and at a failure}\quad X_C=d_C u_C^8 .
$$
The factors $d_C$ are positive integers. No separation of primes dividing $g$ was assumed. It suffices for the size claim to show
$$
 \tfrac14\log X_C > \log n+2\log 8+8\log H.                 \tag{1}
$$

## Character sums used in both estimates

Write $\rho=t/\alpha$. Directly,
$$
 \tfrac14\log X_C=(\phi/r)\log H+\sum_{j\in C}\log|1-\rho w^j|.
$$
For a Dirichlet character modulo $N$ induced by a primitive one of conductor $f$, put $S(k)=\sum_{j\bmod N}\chi(j)e^{2\pi ikj/N}$. For $0<s<1$,
$$
 |S(k)|\le \sqrt f\sum_{d\mid (N/f,k)}d,\qquad
 \sum_{k\ge1}\frac{s^k}{k}|S(k)|
 \le\sqrt f\,\tau(N/f)\log\frac1{1-s}.                      \tag{2}
$$
Indeed exclude the primes of $N$ missing from $f$ by inclusion-exclusion. For a squarefree product $e$ of those primes, summing on multiples of $e$ gives zero unless $d=N/(ef)$ divides $k$, and then a primitive Gauss sum times $d$ and a unit character value. This includes $f=1$. For the second inequality sum over $k$ divisible by each $d$ first. We use $\tau(m)\le2\sqrt m$ by pairing divisors.

## One reconstruction for every real pair from index 90

This part needs **none of the three tests**. It lowers the previous [sufficient threshold of 10,000](half-depth.md) for $T>64B^4$ at real roots to **90**. This is a size and reconstruction theorem. It does not force an odd exponent.

The difference in root magnitudes is at least one, being $\sqrt\Delta$ for positive $Q$ and $|P|$ for negative $Q$. Thus $H\ge h=(1+\sqrt5)/2$ since $|\alpha\beta|\ge1$. Also $B\le(H-1/2)^2$. Set $z=\beta/\alpha$, so $|z|\le1-1/H$. Since $1/H\le |1-z^d|\le 2-1/H\le H$, the Möbius product yields
$$
 L=H^\phi|\Phi_n(z)|\ge H^{\phi-k},\qquad k=2^{\omega(n)}.
$$
At even $n$ one can halve $k$. For positive $z$ only the numerator terms can cost anything, exactly half the squarefree divisor terms. For negative $z$ use $\Phi_n(-|z|)=\Phi_{n'}(|z|)$ with $n'=n$ if $4\mid n$ and $n'=n/2$ otherwise, which does not increase the number of distinct primes.

For $n\ge90$ this gives an exponent $e=\phi-k$ (with the halving when applicable) satisfying
$$
 e\ge 20(n/90)^{2/5}.
$$
Indeed for at most three prime divisors use $\phi\ge4n/15$ and $k\le4$ at even $n$, and $\phi\ge16n/35$ and $k\le8$ at odd $n$. For four or more prime divisors, $n\ge210$ and $\phi\ge 48\cdot 2^{\omega(n)-4}\ge3k$, by taking the smallest possible factors in the totient product. Now $e\ge(2/3)\phi>(2/3)\,0.37 n^{9/10}$ by the elementary totient bound below, which suffices from 210.

For $e\ge20$, $H^e/(H-1/2)^8$ is increasing on $H\ge h$ by differentiation. At the smallest values $h^{20}/(h-1/2)^8>64\cdot90$ (use $h^2=h+1$). The function $h^{20(n/90)^{2/5}}/n$ increases from 90. Consequently $L>64n B^4$ and $T>64B^4$. At a failure one reconstruction thus works from index 90 for every real pair, including those without a quadratic splitting.

## Two reconstructions for real roots with a split

Here $r=2$, and there is just one active label, of type 2 or 3. Set $s=|\rho|<1$. For positive $Q$ the difference in root magnitudes is $\sqrt\Delta\ge1$ and for negative $Q$ it is $|P|\ge1$. In either case $s^2\le1-1/H$. Also $H\ge(1+\sqrt5)/2$ by the quadratic formula. Thus $\log H>0.48$ and $\log(1/(1-s))\le\log(2H)<2.5\log H$.

The class indicator is half the sum of the constant 1 and the signed label. The constant contribution to the logarithmic sum is $\tfrac12\log|\Phi_n(\beta/\alpha)|$, writing $\Phi_n$ here in one variable. By the Möbius product each nontrivial term has absolute logarithm at most $\log H$, since $1/H\le |1-(\beta/\alpha)^k|\le 2-1/H\le H$. This costs at most $\sqrt n\log H$.

For the signed contribution expand the log in its convergent series. At even $n$ use (2) for $N=2n$. The quotient $N/f$ is odd. For odd $m$, $\tau(m)\le(2/\sqrt3)\sqrt m$ by applying $a+1\le p^{a/2}$ for $p\ge5$ and $(a+1)3^{-a/2}\le2/\sqrt3$. Thus the signed contribution costs at most $(5/2)\sqrt{2/3}\sqrt n\log H$, including the half. At odd $n$ write $j=2a+n\eta$ with $a$ a unit modulo $n$ and $\eta=0,1$. Each parity gives a character modulo $n$ times a constant phase in the Fourier sum. Apply (2) twice with $N=n$, again with odd quotient. We get
$$
 \tfrac14\log X_C \ge (\phi/2-c\sqrt n)\log H,\qquad
 c=3.05\ \text{for even }n,\quad c=3.90\ \text{for odd }n . \tag{3}
$$

For every prime $p\ge7$, $p^{1/10}(1-1/p)>1$. Accounting for the smaller primes gives $\phi>0.37 n^{9/10}$, or $>0.69 n^{9/10}$ for odd $n$. In (3) the coefficient of $\log H$ is therefore at least $\sqrt n(0.185 n^{0.4}-3.05)$ or $\sqrt n(0.345 n^{0.4}-3.90)$. Both exceed $8+(\log n+2\log 8)/0.48$ at 2048 and thereafter, as is seen by dividing by $\sqrt n$. This proves (1).

## Nonreal roots

Smooth with $\lambda=e^{-1/n}$. At even $n$ a label class indicator on the units modulo $2n$ is a linear combination of characters of total absolute coefficient at most one, by multiplying the factors $(1\pm\chi)/2$. At odd $n$ use the two parities as above. By (2), $\log(1/(1-\lambda))\le\log(2n)$, and the log series,
$$
 \left|\sum_{j\in C}\log|1-\lambda\rho w^j|\right|
 \le 4\sqrt{2n}\log(2n).
$$
Choose a nearest index $j_*$ to the phase of $1/\rho$ on the **whole** grid. For circular index distance $h\ge1$ from $j_*$ the chord $|1-\rho w^j|$ is at least $h/(2n)$, by angular distance at least $(h-1/2)\pi/n$. Smoothing increases the distance by at most $1/n$. The resulting downward loss on removing smoothing, except at $j_*$, is at most $4(1+\log n)$, by summing $2/h$ at most twice per distance.

Only a class containing $j_*$ needs a further estimate. There $|1-\rho w^{j_*}|\ge|1-(\beta/\alpha)^n|/(2n)$ by telescoping. Apply the [Baker–Wüstholz estimate with constants](half-depth.md) to obtain
$$
 \tfrac14\log X_C \ge (\phi/r)\log H
 -4\sqrt{2n}\log(2n)-4(1+\log n)-\log 3
 -I_C\,10^{12}\log H\log(4n),                               \tag{4}
$$
where $I_C$ is one for the class containing $j_*$ and zero otherwise. In particular the other classes require no linear forms estimate.

Using $r\le4$, $\log H>1/3$ and $\phi\ge n/(1+\log_2 n)$, (4) implies (1) for $I_C=0$ at $10^{10}$ and for $I_C=1$ at $10^{17}$. For instance after multiplying the surplus in (1) by $4/\log H$, the respective lower bounds at those endpoints exceed $10^8$ and $10^{15}$. Dividing the error terms by $n/(1+\log_2 n)$ gives decreasing functions thereafter. These are conservative sufficient thresholds. Equations (3) and (4) can also be used at individual smaller indices.

## What has been checked

[Orbit31](Orbit31.lean) proves the noncollision of the reduced products from the common residue-field data. [Split31](Split31.lean) proves the extraction, including the eighth powers at a failure, given separation and the product identity. [Recovery31](Recovery31.lean) deduces distinct primes, excludes single powers and proves double recovery from two sufficiently large separated factors. One may take one class and the union of the rest. The field construction, analytic estimates and the passage to all $r$ classes are paper arguments. [Numerical checks](blocks31.py) compare high-precision products with the exact recurrence and lcm, including all three tests separately and together. These comparisons do not certify the estimates.

The next unsolved step is to use the common small representative to force an odd exponent in some block. Each block individually may still be a square after removing its correction. In the absence of a split, even one prime power remains possible by these arguments. The [independent audit](audit31.md) bounds how often a fixed prime can do this, allowing the exponent to change.
