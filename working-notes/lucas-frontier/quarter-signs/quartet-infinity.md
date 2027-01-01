# Four conjugates at infinity

[Finite centers](conjugate-route.md) · [Earlier global descent](../sieve/half.md) · [Lean sign contradiction](QuartetInfinity.lean) · [Independent field audit](audit-infinity.py) · [Output](audit-infinity.txt)

**Proof draft for independent review.** At the infinite center the terminal binary trace equation in the previous proof is always satisfied. One more global half gives a different test. We use the sign of a coordinate of that half. The choice of four traces matters. At depth two take traces indexed by $1,2,4,8$. At arbitrary greater depth take $1,3,11,13$ and four choices of multiplier. These choices work uniformly as the prime varies.

## Result and hypotheses

Let $p\ge19$ be prime, $d=(p-1)/2$. Assume 2 generates the units modulo $p$ up to sign. In $B=\mathbb F_{2^d}$ write $\eta_i=\zeta^i+\zeta^{-i}$ for a primitive $p$th root $\zeta$ in the algebraic closure. Require
$$
 \operatorname{span}_{\mathbb F_2}\{1, 1/\eta_1,\ldots,1/\eta_d\}=B. \tag{1}
$$
For odd $d$ this is exactly the polynomial gcd condition of [the finite-center argument](conjugate-route.md). Here even $d$ is allowed as well.

**Claim.** For every admissible Lucas pair with $4\mid Q$, all indices $2^a p^b$ with $a\ge0,b\ge1$ have odd-multiplicity primitive divisors off the discriminant. For $Q\equiv2\bmod4$ the result also applies whenever the sampling stride $2^{\max(a-1,0)}p^{b-1}$ exceeds one. There is no restriction on the sign of the discriminant. Below 67 we use small binary checks. The proof for $p\ge67$ makes no further rank tests or finite searches.

For example, when $d$ is prime and 2 generates the units modulo $d$, the two hypotheses on $p$ hold automatically by the finite-center argument. Infinitude of such primes is not asserted. The extra result matters already for $Q$ divisible by arbitrarily high powers of two, where the coefficient bounds from the first splitting step need not apply.

## 1. From a failure to signs

By [sampling with shared prime support](PowerDescent.lean) it suffices to consider $n=p,2p$ and $4\mid Q$. We recall the needed parts of the descent to make explicit where (1) enters. In $K=\mathbb Q(\zeta_p)^+$ take $\eta_i=2\cos(2\pi i/p)$, with the same notation for the reductions at the single place over two. For the index-doubling automorphism $\sigma$ use the digit
$$
 L(v)=(\sigma v-v^2)/(2v^2)\bmod2
$$
on dyadic units, stripping even powers of two if necessary. It is additive on products and vanishes on squares. Since $L(-1)=1$ and $L(\eta_i)=1/\eta_i^2$, (1) and squaring give full rank on circular units. Thus every global element of even finite valuations is determined up to squares by its digit, by Dirichlet and the prime-conductor circular-unit index formula as in [§1](conjugate-route.md#1-what-the-rank-buys-globally). This step needs no parity of $d$ once (1) is imposed. In particular there is one linear functional $\ell:B\to\mathbb F_2$ giving the bit of the negative sign at the chosen embedding on such elements. It satisfies $\ell(1)=1$.

The following evaluations use the chosen real embedding. Put $\pi=2-\eta_1$, so $L(\pi)=1$ and $\pi$ is positive. For $1\le j\le d$ write
$$
 f(j)=\ell(\eta_j),\qquad A(j)=[3j>p].
$$
Extend both functions by folding indices modulo $p$ up to sign. Then
$$
 \ell(1/(1+\eta_j))=A(j),\qquad
 \ell(\eta_j/(\eta_i+\eta_j))=0\quad(1\le j<i\le d).
 \tag{2}
$$
Indeed $1+\eta_j$ is a unit with digit $1/(1+\eta_j)$. The difference $\eta_i-\eta_j$ has digit $\eta_j/(\eta_i+\eta_j)$ and valuation one over $p$ only. Apply the sign formula to $(\eta_i-\eta_j)/\pi$, which is negative. The correction by $L(\pi)$ is essential.

Set $s=1,-1$ at $p,2p$ respectively and $z=s(P^2/Q-2)$. At failure, $D_j=sQ(z-\eta_j)$ has even valuations except possibly over $p$ by [the norm calculation](conjugate-route.md#1-what-the-rank-buys-globally). Here $P$ is odd and $D_j\equiv1\bmod4$, so the ratios have zero digit and even valuations everywhere by conjugation. They are squares.

For any four distinct traces $a,b,c,e$ the curve
$$
 Z^2=(z-a)(z-b)(z-c)(z-e)
$$
therefore has a point at the candidate, and its leading coefficient gives a point at infinity. Pass to
$$
 r=(a-c)(b-e),\qquad t=(a-e)(b-c),\qquad
 Y^2=X(X-r)(X-t)
$$
via $M=(b-c)(b-e)$, $X=M(z-a)/(z-b)$, $Y=M(b-a)Z/(z-b)^2$. Put $m=v_2(1/z)=v_2(Q)\ge2$. Write $S=a+b+c+e$ in $B$.

Here are the inputs from [the half calculation](../sieve/half.md#the-one-digit-calculation). At the center $1/z=0$ the abscissa, its differences from $r,t$ and the ordinate are dyadic units. The ratio of the squared ordinates at the candidate and center is $1+(1/z)S_*+O(1/z^2)$ where $S_*$ reduces to $S$. Subtracting the center gives a formal point. When $m\ge3$ choose the sign so the ratio of ordinates is one modulo four. As in [the finite-center proof](conjugate-route.md#2-a-forced-trace-identity), the formal depth is $m-1$ and taking global halves reduces it to one while preserving the leading residue. For $m=2$ the ratio of ordinates is $1+2v$ with $v^2+v=S$ modulo two. Choose the sign so $1+v\ne0$ in $B$, possible at the single place. The slope for subtraction then has valuation $-1$ and the leading formal residue gains the factor $1/(1+v)$. In both cases the unmodified leading residue is 1, since $X'(0)=M(b-a)$ in parameter $1/z$ and the central ordinate is $\pm M(b-a)$.

For the depth-one point take **another global half**. This is legitimate because its three Kummer coordinates have even valuations and zero digit. For the valuation argument divide the roots and abscissa by $\pi^2$ over $p$, after which the roots are distinct modulo that prime. For every global point the three coordinates have even valuations by the equation, using the product of the other two at a zero coordinate. Thus the half itself has sign bits given by $\ell$.

Put $D_r=L(r),D_t=L(t),D_s=L(r-t)$, and in $B$ let
$$
 (R,T)=(r,t)\quad(m\ge3),\qquad
 (R,T)=(r,t)/(1+v)^2\quad(m=2).
$$
The first two digits of the half, for coordinates $X,X-r$, have the form
$$
 x=R+T+i^2D_r+j^2D_t,\qquad
 y=T+i^2(1+D_r)+(i+j)^2(1+D_s),                 \tag{3}
$$
where $i^2+i=R$, $j^2+j=T$. This is [equation (1) of Four conjugates](../sieve/half.md#the-one-digit-calculation). It follows by using square roots $u_h^2=X-h$ of the depth-one point and the half abscissa $(u_0+u_r)(u_0+u_t)$, with $i,j$ the reductions of $(1-u_r/u_0)/2,(1-u_t/u_0)/2$. The coordinate at the smallest real root must have positive sign by the cubic equation. Thus $\ell(x)=0$ when $r,t>0$, and $\ell(y)=0$ when $r<0,r-t<0$. **Any** solutions $i,j$ may be used in those respective tests. Adding 1 to a solution changes the relevant digit only by digits of positive elements of even valuations, namely $r,t$ in the first test or $-r,t-r$ in the second.

A useful simplification at infinity is
$$
 x=iD_r+jD_t,\qquad y=i(1+D_r)+(i+j)(1+D_s).              \tag{4}
$$
Indeed $D_r=c/(a+c)+e/(b+e)$ and analogously for $D_t,D_s$. Consequently $rD_r=(r+t)D_s=bc+ae$ and $r(1+D_r)=t(1+D_t)=ab+ce$ modulo two. These identities also hold with common scaling on both sides. Substitute into (3).

## 2. Arbitrarily deep candidates

Choose a multiplier $k$ prime to $p$ and put
$$
 (a,b,c,e)=(\eta_{13k},\eta_{11k},\eta_{3k},\eta_k).
$$
For $p\ge67$ these are distinct. We found this quartet by requiring both Artin–Schreier equations to telescope as Laurent polynomials. In $B$ take
$$
 i=\eta_{12k}+\eta_{4k},\qquad j=i+\eta_{8k}.
$$
The product rule $\eta_u\eta_v=\eta_{u+v}+\eta_{u-v}$ gives $i^2+i=r,\ j^2+j=t$. Writing $w=\eta_{4k}$, substitution in (4) gives
$$
 x=w+1+\frac1{1+w},\qquad
 y=\eta_{12k}+\eta_{8k}+\frac1{1+w}+\frac1{1+w^2}.           \tag{5}
$$
For a check put $q=\zeta^k$ and substitute $\eta_{lk}=q^l+q^{-l}$. After clearing the three root differences, the first expression reduces to $(q^{16}+1)/(q^{12}+q^8+q^4)$, the second to $(w^5+w^4+w^2)/(1+w^2)$.

Choose $k$ so $4k\equiv u\bmod p$ with $1\le u\le d$. The negative bits of $r,t,r-t$ at the chosen embedding are respectively
$$
 u+A(u)+[4u>p],\qquad u+A(u),\qquad u+[p<6u<2p]
 \quad\bmod2 .
$$
Indeed using $\sin(h)=\sin(2\pi h/p)$ for this calculation, their signs are the signs of $\sin(8k)\sin(6k),\sin(6k)\sin(4k),\sin(12k)\sin(2k)$. Substitute $4k=u+lp$ with $l\equiv u\bmod2$. Equations (2) and (5) now give three necessary conditions.

| Range | Smallest root | Condition |
|---|---|---|
| $u$ even, $0<4u<p$ | $0$ | $f(u)=1$ |
| $u$ odd, $0<6u<p$ | $r$ | $f(3u)=f(2u)$ |
| $u$ odd, $p<3u,\ 2u<p$ | $r$ | $f(3u-p)\ne f(p-2u)$ |

Choose $p/18<h<p/9$ with $h\equiv p\bmod4$. The interval has length greater than four when $p>72$, and otherwise 7 or 5 works according to the residue of $p$. Put $u=(p-3h)/2$, odd. The second row at $h$ and the first at $2h$ force $f(3h)=1$. The third at $u$ says $f(3u-p)\ne f(3h)$. But $3u-p=(p-9h)/2$ is positive, even and below $p/4$, contradicting the first row. [Lean](QuartetInfinity.lean) checks this implication for every odd $p>63$.

## 3. Depth two

Take $(a,b,c,e)=(\eta_1,\eta_2,\eta_4,\eta_8)$ with $p>20$, so $a>b>c>e$ and $r,t>0$. Assign the four labels $B_a=0$, $B_b=a$, $B_c=a+b$, $B_e=a+b+c$ in $B$. For every pair $B_u+B_w$ solves $X^2+X=u+w$ by telescoping Frobenius. We can therefore use $v=\sum B_u=a+c$ with $v^2+v=S$. In fact $S\ne0$ since the traces are linearly independent. This follows from their binary trace pairing $\operatorname{Tr}(\eta_h\eta_j)=[h=j]$ on $1\le h,j\le d$, valid in either parity of $d$. Thus $1+v\ne0$ and the desired choice of $v$ is obtained by a choice of sign of the original ordinate.

Take
$$
 i=\frac{a+c}{1+v}+B_a+B_c,\qquad
 j=\frac{a+e}{1+v}+B_a+B_e.
$$
Squaring and adding gives $R,T$, respectively. Substitution into (4) now removes the denominator entirely:
$$
 x=\sum_{u\in\{a,b\},\,w\in\{c,e\}}\frac{wB_u+uB_w}{u+w}.
$$
Indeed the terms from the fractions in $i,j$ sum to $v(e/(b+e)+c/(b+c))$ since $S=v(1+v)$. Combining the other terms leaves $(B_u+B_w)w/(u+w)$ on each edge. Adding $B_w$ on every edge has zero total.

For $w=u^{2^j}$ define
$$
 F_j(u)=\frac{u+u^2+\cdots+u^{2^{j-1}}}{1+u^{2^j-1}}
$$
with the numerator summed over powers of two. The corresponding edge contributes $B_u+F_j(u)$. The $B_u$ terms occur twice each, giving
$$
 x=F_2(a)+F_3(a)+F_1(b)+F_2(b).
$$
There are two extra terms in the rational identities. Direct substitution gives
$$
\begin{aligned}
 F_1(b)&=1+\frac{b}{b+c},\\
 F_2(q+q^{-1})&=\frac1{1+q}+\frac1{1+q^5},\\
 F_3(q+q^{-1})&=\frac1{1+q^3}+\frac1{1+q^9}
       +\frac{1}{1+(q+q^{-1})^7}.
\end{aligned}
$$
The last summand at $q=\zeta$ is $a/(a+e)$. Both it and $b/(b+c)$ have sign bit zero by (2). These terms are nonzero in the field, so they may only be dropped **after** applying $\ell$. At $q=\zeta$, the pair of exponents $h<l$ of like parity gives exactly $\eta_{(l-h)/2}/(\eta_{(l+h)/2}+\eta_{(l-h)/2})$. The three pairs are $(1,5),(3,9),(2,10)$. Their signs vanish by (2). Hence $\ell(x)=\ell(1)=1$, a contradiction. This uses a global sign even though the Artin–Schreier trace test alone is identically zero.

## 4. Audit, limits and reproduction

[Independent direct calculation](audit-infinity.py) · [Results](audit-infinity.txt)

[A separate symbolic check](audit-quartet-identities.py) clears denominators over the binary field, including the two extra terms in §3.

The audit works modulo $1+X+\cdots+X^{p-1}$ over the binary field. For elements fixed by inversion it represents $B$ even when that full polynomial splits. It constructs $\ell$ by elimination from the digits and real signs of $-1,\eta_i$, checks the rank, and solves the Artin–Schreier equations by a second elimination. For each tested quartet it determines the smallest root by comparing the indices of the real traces, checks the signs of all three differences and evaluates (3) directly with the original ordering. This bypasses (4), (5) and the sign table.

For $19\le p<67$ the calculation supplies the following certificates. The entries are increasing indices, hence decreasing traces, giving $\ell(x)=1$ in (3) in that order. All other primes in this range fail the generating or rank hypothesis.

| $p$ | Deep | Shallow |
|---|---|---|
| 19 | 1,2,3,5 | 1,2,3,6 |
| 23, 47 | 1,2,3,5 | 1,2,3,5 except use 1,2,3,4 at 23 |
| 37 | 1,2,3,5 | 1,2,3,8 |
| 53, 59 | 1,2,3,4 | 1,2,3,4 |
| 61 | 1,2,3,5 | 1,2,3,4 |

The general proof uses the earlier global descent and its formula (3), both outside Lean. The [Lean file](QuartetInfinity.lean) verifies the terminal contradiction from the three deep rows and the final parity step at depth two. The independent calculation checks the field operations and small certificates. It does not certify the global arithmetic.

This adds one coefficient class at unbounded depth, subject to the same single-place and digit hypotheses. If several places lie over two, the signs of local halves may disagree. If the digit span misses a class, the global square test needs repair. Several odd primes can introduce additional odd valuations when comparing branches. For odd $P,Q$ with a shallow finite center, changing the variable to move that center to infinity changes the digits of the trace differences. In particular (4) has no immediate analogue there.

~~~sh
lean QuartetInfinity.lean
python3 -B audit-infinity.py
python3 -B audit-quartet-identities.py
~~~
