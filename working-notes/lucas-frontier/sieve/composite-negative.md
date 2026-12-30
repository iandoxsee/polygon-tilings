# A norm argument for arbitrarily many coefficient primes

Proof draft for review. Ian Doxsee used Astra 6.3 extensively. Independent review remains needed.

Let $P$ be positive even and $Q=-MC^2$ with $M,C$ positive odd, $M$ squarefree and $M\equiv3\pmod4$. Assume $\gcd(P,Q)=1$. Write $a>b$ for the characteristic roots, $W=\log_2 a$, $m=\operatorname{rad}(n)$ and $t=n/m$. Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ that first divides at the specified index to odd order.

**Claim.** For every fixed $c>1/(4W)$, all sufficiently large $n$ satisfying
$$
 \operatorname{rad}(|Q|)\mid n,\qquad t\ge c\varphi(m)
$$
have a witness. Both the number of primes in $M$ and their exponents in $|Q|$ are unrestricted subject to the displayed conditions. No parity restriction on $n$ is needed. For example this applies to every negative odd power of a prime congruent to three modulo four. The upper bound on the limiting ratio of failures improves from $r_{\omega(|Q|)}/(4W f(\rho))$ to $1/(4W)$ when $\rho$ is small enough. Take the better of the two.

**Stronger sign statement.** It suffices that $M\mid n$ for the conclusion $y\equiv1\pmod n$ below. This also fixes the finite signs at all other odd coefficient primes dividing $n$. The stronger divisibility condition in the claim ensures that these include every coefficient prime.

## Use the quadratic character of the entire odd modulus

Put $x=P/2$ and $x^2+MC^2=\delta v^2$ for squarefree $\delta>0$. Thus $\delta$ is prime to $M$, and $(\delta/p)=1$ for every prime $p\mid M$. The following elementary point is central:
$$
                       (r/M)=1\qquad (r\mid\delta\text{ prime}).
$$
For odd $r$, we have $(-M/r)=1$ by the displayed norm equation and coprimality. Reciprocity gives $(r/M)=(-M/r)$. If $2\mid\delta$, then $x$ is odd and $M\equiv7\pmod8$, since otherwise $x^2+MC^2\equiv4\pmod8$ would have even valuation. Thus $(2/M)=1$ in this case too.

Assume $M\mid n$. Factor $n$ as $2^e s\prod_{p\mid M}p^{f_p}$ with $(s,2M)=1$ and put
$$
 l=2^{\max(e-1,0)}\prod_{p\mid M}p^{f_p-1},\qquad
 \sigma=(-1)^{[e>0]},\quad w=\sigma(b/a)^l.
$$
Assume $s>1$, as one can along a sequence of failures tending to infinity by fixed-support finiteness. Use the [real return theorem](return-rank.md), with at least two odd index primes, so that at a failure
$$
    \Phi_n(a,b)=y^2,\qquad y>0,
$$
and every prime $\lambda\mid y$ is odd, prime to $nQ\Delta$, and has exact order $n$ for $a/b$. In particular
$$
             y\equiv (\Delta/y)=:\varepsilon\in\{1,-1\}\pmod n.
$$
Indeed every $\lambda$ is congruent to $(\Delta/\lambda)$ modulo $n$ by Frobenius. We shall prove $\varepsilon=1$.

Let $\zeta$ be a primitive $M$-th root of unity, $A$ the units modulo $M$ with Jacobi symbol $+1$, $j=\varphi(s)/2$ and $J=j\varphi(M)$. Define
$$
 D=a^{lJ}\prod_{i\in A}\zeta^{-ij}\Phi_s(w\zeta^i).
$$
Here $A$ and $-A$ partition the units because $M\equiv3\pmod4$. The phase is included so that inverting $\zeta$ and swapping $a,b$ fixes $D$ by reciprocity of $\Phi_s$, using $2j|A|=J$ and $J$ even. It is also fixed by $A$ acting on $\zeta$. The quadratic subfield cut out by the character $(\cdot/M)$ is $\mathbb Q(\sqrt{-M})$ by the quadratic Gauss sum. Thus $D$ lies in $K=\mathbb Q(\sqrt{-M\delta})$. If $\delta=1$, then $a,b$ are rational and this containment already follows from $A$-invariance. Clearing the powers of $a$ shows integrality. Complex conjugation exchanges the two cosets, giving
$$
        D\bar D=a^{2lJ}\Phi_{Ms}(w)=\Phi_n(a,b)=y^2.
$$
Indeed the first product over all units modulo $M$ is the cyclotomic polynomial since $(M,s)=1$. Also $\Phi_n(X)=\Phi_{Ms}(\sigma X^l)$ by comparing roots and leading coefficients.

The ideals of $D,\bar D$ are coprime. A common prime would be over $\lambda\mid y$ and yield two distinct labels $i\in A,i'\in-A$ such that $w\zeta^i,w\zeta^{i'}$ reduce to $s$-th roots of unity. Their quotient has order dividing $M$ and $s$, and reduction preserves the order of $\zeta$ since $\lambda\nmid M$. This forces $i=i'$, impossible. Thus $(D)$ is a square ideal.

## The ramified primes of M need not be removed individually

Write $D/y=z/\bar z$ by Hilbert 90. Hence $D=X z^2$ for rational $X$, with $y=|X|N(z)$. We may take $|X|$ squarefree, supported on primes ramifying in $K$, because $(D)$ is a square ideal.

If $\delta$ is odd, then $X$ is odd. To see this, only the case $M\delta\equiv1\pmod4$ needs consideration, since otherwise two is unramified. Modulo two, $a,b$ are equal units with $a^2\equiv1$, so $w\equiv1$ and $a^{lJ}\equiv1$. At $w=1$ the phased product $\prod_{i\in A}\zeta^{-ij}\Phi_s(\zeta^i)$ is unchanged by inversion, and its square is $\Phi_{Ms}(1)=1$ because $Ms$ has at least two distinct prime divisors. Thus $D\equiv1\pmod2$. Put $u=\sqrt{-M\delta}$ and $\pi=1+u$. In $\mathbb Z_2[u]$, $\pi$ is a uniformizer and $\pi^2/2\equiv u\not\equiv1\pmod2$. Every unit squares to one modulo two. If $X=2X'$ with $X'$ odd, then $\pi z$ is a unit and $D=X'(\pi z)^2/(\pi^2/2)\equiv u\pmod2$, a contradiction.

Consequently $|X|=ST$ with $S\mid\delta$ and $T\mid M$. Put $U=M/T$. At $p\mid U$, $z$ is a unit since $y$ is prime to $M$. Conjugation acts trivially on the residue field, so the norm reduces to a square and $(y/p)=(ST/p)$. At $p\mid T$ use instead the equivalent rational factor $X'=X(-M\delta)/(ST)^2$, whose ratio to $X$ is a square in $K$, and $|X'|=(\delta/S)U$. The identical argument gives $(y/p)=((\delta/S)U/p)$. This exchange is local, with no demand that one representative work at every prime simultaneously.

Multiplication gives
$$
 (y/M)=(S/U)(T/U)((\delta/S)/T)(U/T)
       =(S/M)(T/U)(U/T)=1.
$$
Here $(\delta/T)=1$, every prime of $S$ has positive symbol modulo $M$, and $(T/U)(U/T)=1$ by quadratic reciprocity because $TU\equiv3\pmod4$. The Jacobi symbol at denominator one is one. Since $y\equiv\varepsilon\pmod M$ and $(-1/M)=-1$, this proves $y\equiv1\pmod n$.

## Height comparison

For each odd prime $p\mid Q$ dividing $n$, the exponent $\varphi(n)/2$ is divisible by $p-1$ because there are two odd prime factors. At either contributing end above $p$, the normalized positive square root is $y$ divided by the local unit root raised to this exponent. It reduces to one, so it equals the positive branch. The real branches are positive since the exponent is even. When all coefficient primes divide $n$, the whole-polynomial comparison therefore has matching weight two. Applied along an unbounded family with $t\ge c\varphi(m)$ this gives $\limsup tW/\varphi(m)\le1/4$, impossible.

The same proof gives a partial gain without the full divisibility hypothesis. If $L_0$ is the base-two logarithm of the part of $|Q|$ supported on primes missing from $n$, the lost total matching weight is at most $L_0/W$. Thus, on any fixed such pattern with $L_0<W$, the whole-polynomial argument gives $\limsup tW/\varphi(m)\le1/(4f(1-L_0/W))$ for failure sequences with $t/\varphi(m)$ bounded away from zero. Here $f(x)=1-\sqrt{1-x^2}$.

The argument relies on the real return theorem and reciprocal comparison from the earlier drafts. The norm proof itself needs only the displayed square and exact orders. This is a paper argument, with no Lean claim.

## A complementary elementary argument when M is one modulo four

Suppose now $M\equiv1\pmod4$, allowing $M=1$, with the same negative $Q=-MC^2$ and even $P$. The sign conclusion still holds if $4M\mid n$ and $n$ has at least two odd prime divisors. Consequently the same height bound applies for $4\operatorname{rad}(|Q|)\mid n$, since bounded support can be discarded.

Write $n=2^e u$ with $u$ odd, $e\ge2$. At each prime $\lambda\mid y$ put $d_\lambda=(\Delta/\lambda)$, so $\lambda\equiv d_\lambda\pmod n$. Then
$$
 (Q/\lambda)=(-1/\lambda)(\lambda/M)=d_\lambda
             =(-1)^{(\lambda-d_\lambda)/2^e}.
$$
For the last equality first identify $(Q/\lambda)$ with $(a/b)^{(\lambda-d_\lambda)/2}$ in the residue field. In the split case this follows from $a/b=a^2/Q$, and in the inert case from $a/b=a^{1-\lambda}$ and $a^{\lambda+1}=Q$. The exact order $n$ now gives the sign shown. Multiplication with multiplicities gives
$$
                   y\equiv\varepsilon\pmod{2^{e+1}}
               \quad\Longleftrightarrow\quad\varepsilon=1,
$$
since each factor $\lambda/d_\lambda$ is $1$ or $1+2^e$ modulo $2^{e+1}$ according to the last sign.

In fact $y^2\equiv1\pmod{2^{e+2}}$. Put $A=a^{2^{e-1}}$, $B=b^{2^{e-1}}$. These are dyadic units, and $A-B\equiv0\pmod{2^e}$ by repeated squaring from $a\equiv b\pmod2$. Thus $Z=-B/A$ satisfies $Z+Z^{-1}\equiv-2\pmod{2^{2e}}$. Writing $\Phi_u(Z)=Z^{\varphi(u)/2}\psi_u(Z+Z^{-1})$ we have $\psi_u(-2)=1$ because $\varphi(u)/2$ is even and $\Phi_u(-1)=1$. It follows that
$$
       y^2=\Phi_u(A,-B)\equiv Q^{\varphi(n)/2}\equiv1\pmod{2^{e+2}},
$$
using $2^e\mid\varphi(n)/2$ and odd $Q$. Hence $y\equiv\pm1\pmod{2^{e+1}}$ and the sign must equal $\varepsilon$ by reduction modulo $2^e$. The equivalence proves $\varepsilon=1$.

**Finite checks.** The [Python diagnostic](check_composite_negative.py) tests 98,724 decompositions over 8,981 parameter choices for the Jacobi-symbol identity in the first argument. It checks 105 norm identities and dyadic congruences by polynomial reduction, including composite moduli. It does not prove the two theorems.
