# The shallow center at minus one

**Proof draft.** Let $p\ge13$ be a prime, $K=\mathbb Q(\zeta_p+\zeta_p^{-1})$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$. If $z$ is rational with $v_2(z+1)=2$, the elements
$$
                 B_i=(z-\eta_i)/(-1-\eta_i),\qquad 1\le i\le(p-1)/2
$$
cannot all have the same square class in $K$. This **ratio obstruction** needs no condition on the class number or splitting of two.

For the [Lucas problem](half.md), take odd coprime $P,Q$ with $Q\equiv5,7\bmod8$ and with distinct characteristic roots of nontorsion ratio. At $p$ when $Q\equiv5$ and at $2p$ when $Q\equiv7$ modulo eight, the obstruction gives a witness if the circular units have full digit rank. Indeed with $s=1,-1$ at the respective indices, $z=s(P^2/Q-2)$ is $3\bmod8$. At failure all the $B_i/B_1$ have even ideal valuations by the [norm argument](half.md#the-field-and-the-initial-test), since the $1+\eta_i$ are units. They also have digit zero since $B_i\equiv1\bmod4$. Full digit rank implies these ratios are square. The [opposite center](plus.md) has a partial result. See also [the sign tests](two-masks.md) for an alternative to the rank assumption in part of the angular range.

The [previous shallow proof](shallow.md) eliminated three binary choices. Here the quartet consists of two doubling pairs. First we synchronize one choice by taking a square root and its Frobenius conjugate. Then the surviving trace expression is a polynomial in $1/(1+\eta_1)$. Its trace detects the binary digits of $p$ through a logarithmic derivative.

![Residue classes left by the first three quartets.](paired.svg)

## 1. Paired conjugates fix the ordinate sign

Take $m=2^k$, $k\ge2$, with $2m+2<p$. Use the traces
$$
 a=\eta_1,\quad b=\eta_2,\quad c=\eta_m,\quad f=\eta_{2m}.
$$
They are distinct modulo signs. Write $\sigma$ for doubling the indices, and use the same letters for reductions in $\mathcal B=\mathcal O_K/2$ where appropriate. Put
$$
 A=1/(1+a),\quad D=1/(1+c)=A^m,\quad Z=A+D,\quad U=AD\qquad\text{in }\mathcal B .
$$
Here $Z$ is a unit because the traces $a,c$ remain distinct at every place over two.

Suppose that all ratios are squares. Use the [quartic and cubic](half.md#the-curve-and-its-centers) with twist $u=\prod_{v=a,b,c,f}(1+v)$ and points $P_z,P_0$ above $z,-1$. As in [the other shallow argument](shallow.md#1-a-test-for-each-power), the three ratios of Kummer coordinates are $B_i/B_{2m}$ for $i=1,2,m$. Hence $P_z-P_0$ has a global half for either ordinate sign.

Let $F^2=B_1/B_m$ in $K$. At every dyadic place write $F=1+2h$. Since $B_i=1-(z+1)/(1+\eta_i)$,
$$
 h^2+h=Z \quad\bmod2.
$$
Now $B_m B_{2m} F\sigma F$ is a global square root of the product of the four $B_i$. Its residue modulo four is $1+2Z$, since $\sigma h\equiv h^2\bmod2$. Choose the *negative* of this square root for the quartic ordinate ratio. The cubic ordinate ratio differs by the factor $1/B_{2m}^2$, so at all places
$$
 b_0=(Y(P_z)/Y(P_0)-1)/2\bmod2=1+Z.
$$
Consequently $1+b_0=Z$ is a unit. This suffices for the [shallow slope calculation](half.md#shallow-case-m2) even if $Z+Z^2$ vanishes in some components. The numerator of the slope for $P_z-P_0$ has valuation one and the denominator has valuation two. Thus the point is formal of depth one everywhere.

## 2. A real sign forces a trace identity

Use the unit $W=(1+b)(1+f)$. At any real embedding, $W=(a^2-1)(c^2-1)$ is negative precisely when one of $|a|,|c|$ exceeds one and the other is less than one. Then both cubic roots
$$
 r=u(a-b)(f-c),\qquad t=u(a-c)(f-b)
$$
are positive. Indeed $r$ has sign $-W$ since $a-b=(2-a)(1+a)$ and likewise for $c$. The sign of $t$ is that of $-(a+c)(a-1)(c-1)$, also positive in this case. Hence at these embeddings the first Kummer coordinate $X(H)$ of a global half $H$ is positive. The [Hilbert pairing](one-unit.md#2-the-forced-zero) gives
$$
                 \operatorname{Tr}(\lambda L(X(H)))=0,\qquad
                 \lambda=L(W)=Z^2.
$$
We use $L(1+\eta_i)=1/(1+\eta_i)$ here and below.

The [one-digit equations](half.md#the-one-digit-calculation) read
$$
 L(X(H))=\frac{R+T}{Z^2}+i^2D_r+j^2D_t,\qquad
 i^2+i=R/Z^2,\qquad j^2+j=T/Z^2,
$$
where the normalized right sides before division by $Z^2$ are
$$
 R=(A+A^2)(D+D^2)=U(1+Z+U),\qquad T=(A+D)(A^2+D^2)=Z^3.
$$
From $L(u)=Z+Z^2$ and the digit formula for trace differences,
$$
 D_r=L(r)=1+Z^2,\qquad D_t=L(t)=1+Z+Z^2+R/Z^2 .
$$
For the latter use $c/(a+c)+a^2/(a^2+c^2)=1+ac/(a+c)^2$ in $\mathcal B$.

Let $J=\sum_{\nu=0}^{k-1}A^{3\cdot2^\nu}$, so $J^2+J=A^3+D^3$. Thus $\lambda D_r=g^2+g$ with $g=Z^2$, and $\lambda D_t=l^2+l$ with $l=Z^2+U+J$. Under the trace $i^2(g^2+g)$ can be replaced by $(i^2+i)g$, and similarly for $j$. The $R$ terms cancel. We obtain
$$
 0=\operatorname{Tr}((U+J)Z)=\operatorname{Tr}F_k(A),\quad
 F_k(X)=X^{m+2}+X^{2m+1}+\sum_{\nu=0}^{k-1}
    (X^{3\cdot2^\nu+1}+X^{3\cdot2^\nu+m}). \tag{1}
$$
All choices at split dyadic places have disappeared.

## 3. A binary digit of the conductor

We prove that (1) successively forces
$$
               p\equiv\pm1,\pm5,\pm7,\pm11\pmod{12m}. \tag{2}
$$
For an odd integer $n$ prime to three define a formal power series over $\mathbb F_4$. Use the root $t=t(x)$ of $t+t^{-1}=1+x$ reducing to a primitive cube root at zero. It exists uniquely for that residue by simple-root lifting. Set
$$
 G_n(x)=\frac{x}{1+x}
 \left(\frac{n-1}{2}+\frac{t^n}{1+t^n}+\frac{t}{1+t}\right).
$$
For $n=p$ its coefficient of $x^j$ for $j>0$ is $\operatorname{Tr}(A^j)$. Indeed the polynomial
$$
 \prod_{i=1}^{(p-1)/2}(1+x+\eta_i)
 =t^{-(p-1)/2}(1+t^p)/(1+t)
$$
over the residue algebra is the real cyclotomic polynomial at $1+x$, by factoring the geometric sum. Its logarithmic derivative times $x$ is $G_p$ since $t'/t=1/(1+x)$. Differentiating the left product gives exactly the traces. Write $b_k(n)$ for the sum of the coefficients of $G_n$ at the exponents in $F_k$, counted with multiplicity.

The key shift is
$$
                  b_k(n+6m)=1+b_k(n),\qquad k\ge2. \tag{3}
$$
In fact $t^3+1=t(1+t)x$ and $t(0)(1+t(0))=1$. Thus $t^{6m}+1\equiv x^{2m}\pmod{x^{4m}}$. The constant-integer terms inside the parentheses of $G_n$ do not change modulo two. Subtracting the fractions gives
$$
 G_{n+6m}+G_n\equiv
 \frac{x^{2m+1}}{(1+x)(t^n+t^{-n})}\pmod{x^{4m+1}} .
$$
The denominator is an even series with constant one. Indeed $t^n+t^{-n}$ is an odd polynomial in $t+t^{-1}$ for odd $n$ by the trace recurrence. Hence only odd exponents starting at $2m+1$ can contribute. In (1) the only such exponent is $2m+1$ itself, as the largest term $5m/2$ is even. This proves (3) and period $12m$.

We also need $b_k(e)=0$ for $e=\pm1,\pm5,\pm7,\pm11$. Negating the index leaves $G_n$ unchanged, and $G_1=0$. For the remaining three primes let $d_e=(e-1)/2$. The trace of $F_k$ is periodic in $k$ with period $d_e$ because raising to $2^{d_e}$ fixes $A$ and the extra block of $J$ contributes a binary constant times $A+A^{2^k}$, whose trace vanishes. Here two generates the group modulo signs at each of these small primes. For clarity the remainders at $0\le k<d_e$ are

| $e$ | Polynomial of $A$ | Remainders of $F_k$ |
|---|---|---|
| 5 | $X^2+X+1$ | $0,0$ |
| 7 | $X^3+X^2+1$ | $0,0,0$ |
| 11 | $X^5+X^3+1$ | $0,0,X^3+X^2,X^4,0$ |

These follow by substituting $1+1/X$ in the real cyclotomic polynomial and clearing denominators. At 11 both $X$ and $X^3$ have trace zero by the polynomial coefficients.

Start at $m=4$. The eight signed residues $e$ exhaust the possible classes modulo $6m=24$. Among the two lifts to modulus $12m$, (3) excludes the lift $e+6m$. This proves (2) at $m=4$. Each doubling now starts with (2) from the preceding step as its input modulo $6m$. The quartet is valid throughout. Initially $2m+2=10<p$, and subsequently the surviving classes force $p\ge6m-11>2m+2$. No fixed prime $p\ge13$ can satisfy (2) indefinitely. This proves the ratio obstruction.

[The audit](audit_paired.py) checks the trace recurrence, the shifts and the signs on finite examples. It does not certify the global argument. The [separate trace audit](audit_centers.py) works directly modulo the binary cyclotomic polynomial instead of using logarithmic derivatives. It checks the first contradiction and the opposite center's table for all primes from 13 through 997. Each paired monomial $z^j+z^{-j}$ with nonzero index has trace one, so the trace of a symmetric representative is the parity of the number of such pairs plus the trace of the constant term. No Lean verification of the new proof is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
