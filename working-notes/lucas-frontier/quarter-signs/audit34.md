# Adaptive Jacobi probes, a polynomial obstruction and its sharp boundary

[Original probes](probe33.md) · [Exact layer](audit27.md) · [Independent calculations](audit34.py)

Fix **any** $n>30$, let $d=\varphi(n)/2$, $F(X,Y)=\prod_i(X-s_iY)$ with $s_i$ as in [the degree argument](margin33.md), and $f(Y)=F(1,Y)$. This polynomial is irreducible over the rationals, since $1/s$ generates the real cyclotomic field. Take $P=1$ for the obstruction. For every positive multiple $B$ of $8n$ the probe is
$$
 J_B(Q)=\left(\frac{Q+B}{F(1,-B)}\right).
$$

**Barrier.** Consider a finite list of *polynomial* choices $B_i(Q)\in8n\mathbb Z[Q]$ with $B_i(q)>0$ for every real $q>0$. The degrees and coefficients may depend arbitrarily on $n$. Then there are arbitrarily large admissible $Q>0$ with a primitive prime of valuation one for which every probe gives $+1$ or zero. In fact $+1$ holds unless $f$ divides the polynomial $Q+B_i(Q)$, in which case the probe just gives zero. This covers any bounded-depth decision tree of such probes selected by earlier symbol values, since one may take the union of all its nodes. The proof only needs $Q+B_i(Q)>0$ on that real ray and positivity of $B_i$ for sufficiently large inputs.

**Sharpness.** Allowing a sign change of $Q+B(Q)$ on that ray breaks this obstruction. For every index there is an explicit quadratic choice giving $-1$ for **all sufficiently large multiples of a fixed integer**. This excludes an individual square throughout each such progression, without any second solution as input. Both results concern particular rules for selecting probes. They leave unrestricted adaptive choices open.

## Elementary audit of reciprocity

For general admissible $P,Q$, write $D=Q+BP^2$, $N=F(1,-B)$, $L=F(P^2,Q)$ with its sign retained, $T=|L|/\gcd(n,L)$. The previous transport identity holds already when $B>0$ is divisible by eight and every odd prime of $n$. Suppose $D\ne0$. Write $D=2^uD'$, $Q=2^vQ'$, $L=2^wL'$ with signed odd parts, and $x=|L'|$. Because $N\equiv1\bmod8$ and $P$ is a unit modulo $|D'|$,
$$
 (D/N)=(N/|D'|)=(L/|D'|),
$$
using $L\equiv P^{2d}N\bmod D$. Also $(L/|Q'|)=1$. Apply ordinary reciprocity to the product of the last two symbols. The result is
$$
 (DQ/x)(2/x)^{u+v}(2/|D'Q'|)^w
 (-1)^{((L'-1)/2)((D'Q'-1)/2)} .
$$
There is no extra sign at infinity because $L<0$ forces both $Q,D>0$. For $v=0$ we have $u=0$ and $D'Q'\equiv1\bmod8$. For $v=1$ we have $u=1$, $D'Q'\equiv1\bmod4$ and $w=0$. For $v=2$ we have $u=2$ and $L\equiv1\bmod4$. For $v\ge3$ we have $u\ge3$ and $L\equiv1\bmod8$. In each case the three extra factors multiply to one. Each prime dividing $x/T$ divides $n$ and misses $Q$, hence contributes one since $DQ\equiv Q^2$ there. This gives $(DQ/T)$, including zeros. If $D=0$, coprimality forces $P^2=1$, $Q=-B$, so $T=N>1$ and both sides vanish.

## Why polynomial choices can fail together

For $P=1$ write $g(X)=X+B(X)$. We have just shown $J_{B(Q)}(Q)=(f(Q)/\operatorname{odd}(g(Q)))$ for positive $Q,B(Q)$, with positive odd denominator. First suppose $f,g$ coprime over $\mathbb Q$. Form the Euclidean chain
$$
 a_0=g,\quad a_1=f,\quad a_{i+1}=a_{i-1}\bmod a_i
$$
over $\mathbb Q[X]$, stopping at a nonzero constant $a_m$. This also works if the first remainder is $g$ itself. Take a finite set $S$ containing two and all prime divisors of denominators of coefficients and quotients, and of the numerator of $a_m$. Outside $S$ consecutive evaluations at integers cannot have a common prime by backward substitution.

For $v\in S$ or the real place put
$$
 H_v(t)=\prod_{i=1}^m(a_{i-1}(t),a_i(t))_v
$$
using quadratic Hilbert symbols over $\mathbb Q_v$. Initially avoid all zeros. At each finite prime outside $S$ define $[a/b]$ locally as the Legendre symbol of $a$ raised to the valuation of $b$ if $b$ is a nonunit, and one otherwise. The local Hilbert factor of adjacent values equals $[a/b][b/a]$. Interior terms cancel because the two neighbors agree modulo the middle value. The last denominator is a unit. Hilbert reciprocity therefore gives
$$
 \prod_{p\notin S}[f(t)/g(t)]_p
 = H_\infty(t)\prod_{p\in S}H_p(t)
$$
at integral $t$ avoiding zeros. If $t$ is divisible by all primes of $S$, discarded odd primes contribute one to the Jacobi symbol because $f(0)=1$.

Each $H_v$ extends locally constantly across any interior zero. Consecutive entries never vanish together and at a middle zero the neighboring values are equal and nonzero. Their product remains square in a neighborhood, so the two adjacent factors cancel identically there. These pairs of factors are disjoint even if several nonadjacent entries vanish. At $t=0$ a possible initial zero of $g$ causes no difficulty since $f(0)=1$ is locally square. Consequently $H_\infty$ is constant on $[0,\infty)$ by connectedness and positivity of $g$ on the open ray, and each finite $H_p$ agrees with $H_p(0)$ on sufficiently divisible integers.

The product of the extended values at zero is one. Indeed discard edges incident to zeros as above and apply Hilbert reciprocity to the remaining rational pairs at zero. Outside $S$ the product is one by the same local cancellation, since each neighbor of a zero is a unit there, $f(0)=1$, and the constant endpoint is a unit. Thus every sufficiently large multiple of some integer has symbol $+1$.

If $f\mid g$ then an outside prime of $f(Q)$ divides $g(Q)$ as well, excluding the finite denominators of the polynomial quotient. Take a common multiple of all divisibility requirements including $8n$. Choose a fresh prime $p\equiv1\bmod n$ outside that multiple and all denominators. The $s_i$ reduce to distinct nonzero residues there, so impose a simple root of $f$ modulo $p$ and avoid its unique lift modulo $p^2$. CRT gives arbitrarily large positive $Q$ satisfying all conditions. The correction is one, $p$ is primitive with valuation one, and the exceptional probes all give zero. This proves the barrier. In fact under strict positivity of $g$ on the real ray, $f\mid g$ is impossible since $f$ has positive real roots.

## An adaptive test with one real sign change

Take $A=(8n)^j$, $j\ge1$, and $k=8nb-1>0$ so that $t=k/A$ lies strictly between the two smallest roots of $f$. Such fractions are dense by letting $j$ increase. Then $F(A,k)<0$ and $\gcd(A,k)=1$. Use
$$
 B(Q)=Q(AQ-k-1),\qquad C=AQ-k,\qquad Z=A^d F(A,k)<0 .
$$
This $B$ is a positive multiple of $8n$ once $Q>(k+1)/A$. For $Q$ a multiple of $8|Z|$, the correction is one and $C>0$ is odd. Since $Q+B=QC$ and $f(Q)\equiv1\bmod Q$, elementary reciprocity above gives
$$
 J_{B(Q)}(Q)=(f(Q)/C)=(Z/C)
$$
by $A^d f(Q)\equiv F(A,k)\bmod C$ and $\gcd(A,C)=1$. Now $C\equiv-k\bmod 8|Z|$. For fixed negative numerator $Z$, its character on odd positive denominators is odd and periodic modulo $8|Z|$, by quadratic reciprocity. Hence $(Z/C)=-(Z/k)=-1$ since $Z\equiv A^{2d}\bmod k$. Thus a primitive prime occurs to odd multiplicity. The modulus depends on the index and can be very large. This quadratic family is a construction showing precisely why positivity on the whole intervening ray matters in the barrier.

[The independent check](audit34.py) used the recurrence and lcm layer for 5,744 reduced-step reciprocity comparisons. It also constructed 30 adaptive negative signs, checking the proposed negative numerator by signed Möbius division before using it. All tests passed.

## Two free coefficients and a uniform angular threshold

The same negative value $Z=A^d F(A,k)$ gives the following individual theorem at every index above 30, now without fixing $P$.

**Suppose $8|Z|\mid Q$ and $Q/P^2>k/A$. Then the pair has an odd primitive witness.** More generally it is enough that $8n\mid Q$ and $(Z/C)=-1$ for $C=AQ-kP^2>0$ with $\gcd(C,A)=1$. Indeed the correction is one and $F(P^2,Q)\equiv P^{2d}\equiv1\bmod8$. Thus a failure would be a positive square. The denominator $C$ is odd and prime to $P$. As
$$
            A^d F(P^2,Q)\equiv P^{2d} F(A,k)\pmod C ,
$$
its Jacobi symbol satisfies $(F(P^2,Q)/C)=(Z/C)$. Under the stated divisibility, $C\equiv-kP^2\bmod 8|Z|$ with $P$ prime to $Z$. Periodicity and oddness in the denominator again give $-1$. The choice $P=1$ in the quadratic probe was needed only to make its formula polynomial.

For instance one can always use $A=(8n)^4$ and choose the first $k\equiv-1\bmod8n$ strictly above $A/(4\cos^2(\pi/n))$. To see this, the gap between the first two zeros of $f$ is at least
$$
 \frac{\cos^2(\pi/n)-\cos^2(2\pi/n)}{4}
 =\frac{\sin(3\pi/n)\sin(\pi/n)}4\ge 3/n^2.
$$
The mesh $8n/A$ is smaller. In this explicit choice the theorem applies throughout the part of the progression with $Q/P^2>1/(4\cos^2(\pi/n))+(8n)^{-3}$. The modulus depends only on $n$. Neither the modulus nor this angular restriction may be discarded. [The additional tests](repeat34.py) use the independently verified negative value in the earlier construction and check the two-coefficient congruence and exact nonsquareness at 60 pairs, including near the crossing.

## Independent audit of the deep repetition argument

Suppose $n=tr$, $\operatorname{rad}(n)\mid t$, $t\ge3$ and $\Phi_t(\alpha^r,\beta^r)=m^2>0$ in homogeneous notation. This is the **positive ordinary** case. The substitution identity follows since every prime dividing $r$ divides $t$. Put $d_t=\varphi(t)/2$, $D=\max(6,d_t)$, $H=P^2+|Q|$, $\rho=\max(|\alpha|,|\beta|)$, $\sigma=\min(|\alpha|,|\beta|)$ and $V_r=\alpha^r+\beta^r$. In [the sign argument](signs33.md) only the single full-set row is needed, evaluated at $V_r,Q^r$ with reference $(1,0)$. One may take the auxiliary degrees $uD,(2u-1)D$ even when $d_t<6$, since this only increases the slack in the polynomial count. The value $V_r$ is nonzero by nondegeneracy and coprime to $Q$ by reduction modulo each prime of $Q$.

Here are the checks where sign or scale errors could matter.

* With $M=\max(V_r^2,|Q|^r)$ one has $\rho^{2r}/4\le M\le4\rho^{2r}$. Indeed either $(\sigma/\rho)^r\ge1/4$ or reverse triangle suffices. Also $\rho\ge\sqrt2$ for $|Q|\ge2$ and $\rho\ge(1+\sqrt5)/2$ for $|Q|=1$ by the admissibility exclusions.
* Orient the root as $m/|V_r|^{d_t}$ with $m>0$. Its real sign relative to the power series is positive whenever that comparison is used. Outside the radius assign the trivial character as permitted by the crude real bound. For $r>2$ every prime of $Q$ contributes, with exactly two logarithmic units of base two deducted at the even prime. All signs in this single row are rational and independent of the place above a fixed prime. Thus the negative weight is $r\log b_-+O(1)$ for the full product $b_-$ of prime powers of $|Q|$ assigned minus. Its complement $b_+$ is coprime to it. The row bound gives $|\log b_- -\log\rho|\ll(\log H)/u+1/r$, and the same error for $b_+$ against $\sigma$. The height condition costs $r\gg D u^2$.
* For sufficiently large absolute constants, $u\gg H^3$ and $r\gg D u^2$ give absolute errors below $1/(4H)$ since $\rho\le 2H$. In the nonreal case this would require $\sqrt Q$ to be integral by the difference of squares, then the two coprime products would coincide and exceed one. For irreducible real roots an integer within that distance of $\rho$ would give an integral quadratic norm of absolute value strictly below one. More precisely the other factor is at most $\sqrt{P^2-4Q}+1/(4H)<4H$. Hence only integral roots remain.
* Normalize the larger root to $a>0$, the other to $b$ with $0<|b|<a$. Then $b_+=|b|$. The branch at each $p\mid b$ agrees with $a^{rd_t}\sqrt{\Phi_t(1,(b/a)^r)}$ expanded at zero, because $V_r=a^r+b^r>0$ and the two normalized series agree by squaring and checking their constant terms. Write $c_j$ for the Taylor coefficients of $\sqrt{\Phi_t(1,X)}$. Each $4^jc_j$ is integral. After truncating through $d_t$ and multiplying the error by $4^{d_t}$, the result is an integer divisible by $|b|^{rd_t}$. At two a term of order $j>d_t$ has valuation at least $jr v_2(b)-2(j-d_t)\ge rd_t v_2(b)$. For $|b|=1$ this divisibility is vacuous but valid.
* On $|X|=1/2$ the analytic root has absolute value at most $(3/2)^{d_t}$ by the product over primitive roots. For $x=(b/a)^r$, $|x|\le1/4$, the absolute error divided by $|b|^{rd_t}$ is therefore at most $4\cdot12^{d_t}|x|$. Since $|x|\le\exp(-r/a)$, this becomes strictly less than one in the indicated range. Equality of the truncation with the square root would give a rational root of the nonzero integral polynomial $(4^{d_t}\sum_{j\le d_t}c_jX^j)^2-16^{d_t}\Phi_t(1,X)$. It is nonzero by simple roots. The same coefficient estimates bound its height by $(d_t+1)144^{d_t}+64^{d_t}$. Its leading coefficient cannot be divisible by the reduced denominator $a^r$ for sufficiently large $r\gg D u^2$.

These checks give the positive ordinary implication with $r\ge C D H^6$ for a sufficiently large absolute $C$. They do not justify dropping the correction, changing the sign of the norm, or assuming that the repetition factor grows with $n$ in general. The auxiliary polynomial argument and the reductions in this note are on paper.
