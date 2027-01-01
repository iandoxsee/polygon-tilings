# Sharing poles in the dyadic approximation

[Digit argument](dyadic-lift.md) · [Lean multiplicity bound](SharedDenominator.lean) · [Independent checks](audit-shared-denominator.py)

**Paper theorem.** Let $p\ge17$ be prime. Use the admissible Lucas coefficients, witness convention and rank bound $r$ of [the dyadic test](dyadic-lift.md#1-consequences). Put $t=r+2$, $S=t(t+1)/2$, $H_0=P^2+4|Q|$, $H=4H_0$. For odd $Q$ put
$$
 a=\lceil\log_2(2t)\rceil,\quad q=256a,\quad L=24tq,\quad
 m_0=3tq^2/2,\quad h=\left\lceil\frac{4\log_2(2H^t)}{m_0}\right\rceil,
 \qquad M=hm_0.
$$
Both $p$ and $2p$ have witnesses if
$$
                  p-1>h(L^3-L)/3+12S.                              \tag{1}
$$
The bound on the right is at most $3100 M t^2q$. In particular, for bounded coefficients it is $O(t^3\log^3(2t))$. This improves the rank exponent in the effective window from $0.08$ to $0.11$. Constants in (1) are large. For individual applications the flexible test below can be much smaller.

## 1. A single polynomial clears every retained term

Use $s=1$ for $p$ and $s=-1$ for $2p$, and the Laurent polynomials
$$
 c_i=2+s(Z^i+Z^{-i}),\quad B_i=P^2-Qc_i,\quad
 R_i=\begin{cases}
 \epsilon c_i & 2\mid P,\\
 -1+\epsilon s(Z^i+Z^{-i})&2\nmid P ,
 \end{cases}\qquad F_i=B_iR_i
$$
where $\epsilon=\pm1$ agrees with $-Q$ modulo four. By [the rank reduction](dyadic-lift.md#2-from-failure-to-one-integral-square), failure gives a nonempty subset $I$ of $1,\ldots,t$ and an integer $y$ of the real cyclotomic field such that $y^2=\prod_{i\in I}F_i(\zeta)$ for $\zeta=\zeta_p$. Condition (1) ensures $2t<p$. Write $Y=y\sigma_2(y)$, $W=\prod_{i\in I}F_iF_i'$, with primes denoting substitution of $Z^2$ and $\sigma_b$ acting by $\zeta\mapsto\zeta^b$. Then $Y^2=W(\zeta)$, the house of $Y$ is at most $H^t$ and $W$ has Laurent radius at most $6S$.

Put
$$
 A_i=(B_i-R_i)/(4R_i),\qquad
 U_i=(A_i'-A_i^2+4A_iA_i')/2,\qquad E_i=R_iR_i',\quad E=\prod_{i\in I} E_i .
$$
By [the forced branch](dyadic-lift.md#3-the-forced-branch), in every dyadic completion
$$
 \frac{Y}{E(\zeta)}=
 \prod_{i\in I}
 \left[\sum_{j,k\ge0}
 \binom{1/2}{j}8^j U_i^j
 \binom{1-2j}{k}2^k A_i^k\right]_{Z=\zeta}.
$$
Indeed the individual factors have the intended squares. Their product agrees with the required branch modulo four since $\sum A_i\equiv(\prod(1+4A_i)-1)/4$ modulo two. Individual global square roots are unnecessary.

Retain just the terms with $\sum_i(j_i+k_i)\le M$. Others vanish modulo $2^{M+1}$ by the valuation bound $j_i+k_i$ on each factor. Write $u_i=2j_i+k_i$ for each term. Then $\sum u_i\le2M$. With $D_i=Z^{3i}E_i$ the term has denominator $\prod D_i^{u_i}$ and an integer polynomial numerator of degree no greater than that denominator. Indeed $E_i A_i,E_i^2 U_i$ are integral Laurent polynomials of radii at most $3i,6i$ by the same branch calculation. Multiplication by $Z^{3iu_i}$ moves each resulting numerator into degrees $0$ through $6iu_i$. Each $D_i$ is monic up to sign of degree $6i$.

Every root of $D_i$ has order dividing $12i$ and multiplicity at most four by the quadratic factors $v^2\pm 2v+1$ or $v^2\pm v+1$ at $v=Z^i,Z^{2i}$. Even where many denominators share a pole, its multiplicity for any retained term is at most $4\sum u_i\le8M$. Thus take **one** polynomial
$$
 C(Z)=\prod_{b=1}^{L-1}(1-Z^b)^{h(L-b)}.
$$
At a primitive root of order $d\le12t$ it vanishes to order
$$
 h\sum_{j=1}^{\lfloor L/d\rfloor}(L-jd)
 \ \ge\ hqL/2=8M,
$$
by taking the first $q$ terms. [Lean](SharedDenominator.lean) checks the sum and the overlapping multiplicity estimate. Hence $C$ clears each denominator over the integers by monic division. For every retained term the resulting polynomial degree is at most $\deg C$, since the normalized numerator degree does not exceed its denominator degree.

## 2. Descent

The [Fejér bound](dyadic-lift.md#4-a-denominator-with-small-house) gives
$$
 \deg C=h(L^3-L)/6,\qquad \log_2\max_{|Z|=1}|C(Z)|
 \le hL\log_2 L\le M/2.
$$
Indeed $a\ge2$, $\log_2 L\le12+2a\le8a$ and $hqL=16M$. Also $2\deg C\le3072Mt^2q$.

Multiplying back by $E$ of radius at most $3S$ shows that $\zeta^{3S} C(\zeta)Y$ is congruent modulo $2^{M+1}$ to an integer polynomial in $\zeta$ of degree at most $\deg C+6S$. Its coefficients in the standard integral basis are bounded by $2H^t 2^{M/2}\le2^{3M/4}$ by Fourier inversion. The coefficients beyond degree $\deg C+6S$ are therefore zero. As in [the square identity](dyadic-lift.md#5-an-exact-polynomial-square-is-impossible), its representing polynomial $T$ satisfies
$$
                  T^2=Z^{6S} C^2 W
$$
since both sides have degree below $p-1$ by (1). This contradicts the simple zero at a root of $Z^{2\max I}=s\gamma$ where $\gamma$ is the nontorsion Lucas root ratio. The argument never divides by $C(\zeta)$.

**Flexible test.** One may instead take any positive integers $L\ge2,h,M$ such that
$$
 h\sum_{j=1}^{\lfloor L/(12t)\rfloor}(L-12tj)\ge8M,
 \qquad 2H^t L^{hL}<2^{M+1}.
$$
The sum is nonincreasing as the order increases. These are the only two estimates needed for (1). In particular no rounding penalty from $m_0$ is mandatory.

## 3. Effective consequence

Take $B=b^{10000}$ from [the effective theorem](effective-granville.md) and $\log p\ge600B$. At failure for either index the previous argument gives $\log H\le\log32+2p^{0.667}$. Suppose $r\le p^{0.11}$. Then $t\le2p^{0.11}$ and $q\le p^{0.001}$ since $256\log_2 p\le p^{0.001}$ in this range and $4t\le p$. Hence
$$
 M\le m_0+4\log_2(2H^t)\le128t p^{0.667},\qquad
 3100Mt^2q\le2^{23}p^{0.998}<p-1.
$$
This proves $r>p^{0.11}$ as a necessary condition for failure for all odd $Q$ in that window. It provides no upper bound on $r$. The remaining cost compared with the $4\mid Q$ argument arises from accommodating the possible poles across all indices, even when only one index takes a large exponent.

## 4. A quadratic dependence on rank for even $P$ and a small odd divisor of $Q$

There is another option when $P$ is even. Let $\ell\ne p$ be an odd prime dividing $Q$, $v=v_\ell(Q)$, and
$$
 m=\left\lfloor \frac{\log_\ell(2H_0^t)}{v}\right\rfloor .
$$
Choose positive integers $A<B$ with $B\equiv\pm A\ell^j\pmod p$ for some $j\ge0$. A sufficient condition for both indices is
$$
                          p-1>4B t m.                              \tag{2}
$$
One can always take $(A,B)=(1,\ell)$. One can also take $(1,2)$ whenever $2\in\pm\langle\ell\rangle$ modulo $p$. For bounded $B$ this matches the rank exponent of the $4\mid Q$ test. For example for $3\mid Q$ the necessary rank at failure in §3 improves to $r>p^{0.166}$. Indeed $m\le16t p^{0.667}$ and then $r\le p^{0.166}$ gives $12tm\le768p^{0.999}<p-1$.

To prove (2), observe that the square class of $R_i(\zeta)$ is independent of $i$. Write $u_i=\zeta^{i/2}$ using division modulo $p$. For $s=1$ we have $c_i=(u_i+u_i^{-1})^2$, and for $s=-1$, $c_i=-(u_i-u_i^{-1})^2$ with the ratio of any two differences real. Thus at failure the ratios $B_i/B_j$ at $\zeta$ still have rank at most $r$. We obtain $y^2=\prod_{i\in I}B_i(\zeta)$ for a nonempty $I$ as before, with $Y=\sigma_A(y)\sigma_B(y)$ of house at most $H_0^t$.

By (2), $A,B<p$. At each prime over $\ell$, $\sigma_A(y)/P^{|I|}$ reduces to a sign since $\ell\nmid P$. Since $y$ is real, $\sigma_B(y)=\sigma_\ell^j\sigma_A(y)$. This Frobenius translate has the same sign in that residue field. Hence $Y/P^{2|I|}$ is the root reducing to one. It equals
$$
 \prod_{i\in I} \left(1-Qc_{Ai}(\zeta)/P^2\right)^{1/2}
                \left(1-Qc_{Bi}(\zeta)/P^2\right)^{1/2}
$$
using the binomial series with constant coefficient one. Its binomial coefficients are $\ell$-integral by the Catalan formula. Truncating at total order $m$ gives a Laurent polynomial of radius $J=Btm$ modulo $\ell^{v(m+1)}$. All rational denominators here are units modulo that power and can be replaced by integer inverses. Multiplying back by $P^{2|I|}$ preserves the radius.

Now $2H_0^t<\ell^{v(m+1)}$ and $m\ge t$ because $H_0\ge\ell^v$. The square on the right has Laurent radius at most $(A+B)S\le2J$. As above the representing polynomial of $\zeta^JY$ has degree at most $2J$ and its square agrees identically with $Z^{2J}\prod B_{Ai}(Z)B_{Bi}(Z)$ by (2). This contradicts the simple zero coming from the unique largest exponent $B\max I$.

This argument uses even $P$ to remove the twists before taking the local expansion. When $P,Q$ are both odd the twists need not have constant square class.

## Verification scope

The [Lean file](SharedDenominator.lean) formalizes the common multiplicity budget, the degree estimate for the chosen parameters, and a residue identity for the odd-place argument. The [audit script](audit-shared-denominator.py) checks the individual numerator and denominator bounds, integer size inequalities and odd-place branch on sample inputs. The arithmetic reduction, series, house, final polynomial descent and numerical window implications remain paper arguments.
