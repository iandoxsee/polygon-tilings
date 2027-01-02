# A growing interval invisible to local square tests

[Signed-square test](squarefree-frontier.md) · [Earlier finite obstruction](exception-audit.md) · [Gap estimate](centered-gap.md) · [Check](direct-review.py) · [Log](direct-review.txt)

**Paper result.** Choose any integers $B\ge L\ge31$. There is one admissible Lucas pair for which **every** $31\le n\le L$, including indices with repeated prime factors, has an odd primitive witness of odd multiplicity. Yet throughout the interval the corrected positive cyclotomic layer is a square in every $\mathbb Q_\ell$ for $\ell\le B$. At squarefree indices even the exact signed-square candidate has this property. At every tested prime other than three the characteristic polynomial has distinct nonzero roots over the algebraic closure. This strengthens the [earlier construction](exception-audit.md#obstacle-to-a-uniform-finite-list-of-congruence-tests) where the tests all divided $Q$.

This is a limitation on **local nonsquareness of the corrected rational integer**. It allows comparisons of different conjugates, global height arguments, or primes selected using the coefficients. It gives no counterexample to the witness claim.

## A gap at order three for every index

Take
$$
 M=8\prod_{\ell\le B\text{ prime}}\ell^2,\qquad P=M^{3L}+1,\qquad Q=P^2-M.
$$
Then $\gcd(P,Q)=1$, $1<P^2/Q<2$, hence the trace $P^2/Q-2$ cannot be the trace of a root of unity. Both coefficients are one at every tested prime, giving discriminant $-3$ there.

Write $d=\varphi(n)/2$, $k=\lfloor d/2\rfloor$, $c_j=2+\zeta^j+\zeta^{-j}$ over primitive exponents modulo sign for a primitive $n$th root $\zeta$. Let
$$
 A_n=\prod_j(P^2-c_jQ),\qquad b=\prod_j(1-c_j),\qquad a=|b|.
$$
For all $n>30$, $a=p$ if $n=3p^u$ for a prime $p$ and $u\ge1$, and $a=1$ otherwise. Indeed $b=\tau^{-d}\Phi_n(\tau)$ for a primitive cube root $\tau$. If $n$ is a power of three, $\Phi_n(\tau)=3$. Otherwise write $n=p^u m$ with $p\ne3$ prime and $p\nmid m$. In the quotient
$$
 \Phi_n(Z)=\Phi_m(Z^{p^u})/\Phi_m(Z^{p^{u-1}})
$$
the two evaluations at $\tau$ are equal or conjugate unless $m=3$, when differentiating gives absolute ratio $p$. This includes the correction two at $n=48$.

Apply the [integer gap](height-gap.md#an-integer-gap) to
$$
 F(X)=\frac1b\prod_j(1-c_j+a c_jX),\qquad x=M/(aP^2),\qquad W=P^d.
$$
The polynomial is integral by symmetry and $b=\pm a$. Its constant coefficient is one. The distinct nonzero slopes $a c_j/(1-c_j)$ have modulus at most $9an^2$ by the spacing of roots of unity used in [the centered gap](centered-gap.md). The gap proof uses only absolute slope bounds and simple roots, so slopes of either sign work. Each $W x^i$ through $i=k$ is integral. With $H(D)=2^{5d+4}D^d$ the required inequality is
$$
             2H(9an^2)(M/a)^{k+1}<P^{2k+2-d}.
$$
Indeed $M>B$ since the primorial plus one has a prime divisor above $B$. The left side is at most $32(288L^3)^{L/2}M^{L/4+1}<M^{3L}$, using $288<M^2$ and $L\ge31$. Thus
$$
                        W^2 F(x)= A_n/b=|A_n|/a=:R
$$
is positive and nonsquare. This extends the order-three gap calculation to arbitrary repeated factors in this construction.

## Local and global checks

Expansion at $Q=P^2-M$ gives $A_n\equiv bP^{2d}\pmod M$, hence $R\equiv P^{2d}\pmod{M/a}$. The squared primorial leaves each tested prime in the modulus even after removing $a$, as well as a factor eight. Consequently $R$ is a unit square in every tested local field. In particular $\gcd(R,n)=1$.

Any prime $s$ dividing $R$ exceeds $B$, so $s\nmid n$. In the homogeneous cyclotomic factor $A_n=\Phi_n(\alpha,\beta)$ for characteristic roots $\alpha,\beta$, neither root can vanish at $s$ since simultaneous vanishing would contradict coprimality. Reduction then gives $\alpha/\beta$ exact order $n$ because $s\nmid n$. Thus $s$ is odd, misses the discriminant, first occurs at $n$, and occurs in $U_n$ with the same exponent as in $R$ by cyclotomic factorization. Since $R$ is nonsquare, some such exponent is odd.

For squarefree $n$ the correction $t$ of [the exact signed test](squarefree-frontier.md#the-general-reduction) equals $a$. Indeed the tested primes see the recurrence $(1,1)$ with first zero at three, and only three divides the discriminant among them. Thus a return giving the correction occurs precisely at $n=3p$, $p>3$. The divisor product and $|Y_q|$ differ by a square, and the same product is $|A_n|$ times a square. Hence $|tY_q|/R$ is a rational square for every permitted face $q$. Since $R$ is a unit square at three and $tY_q$ a unit there, the signed choice is positive. It too is a local square at every tested prime.

Here $\log Q\sim12LB$ as $B\to\infty$ by the prime number theorem. In particular a method requiring a local nonsquare at some $\ell=o(\log Q/L)$ for every admissible pair and index in the interval cannot work. The height and interval are coupled, and the coefficients change with the interval. This argument does not cover every pair at any new index.
