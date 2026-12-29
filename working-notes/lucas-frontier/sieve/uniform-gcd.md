# Bounding the common exponent with varying Lucas coefficients

**Proposed theorem.** Fix two finite sets of primes. Across **all coprime nondegenerate Lucas and Lehmer sequences** in the [trace conventions](trace-height.md), there are effectively only finitely many triples $(A,Q,n)$ with

* $Q$ supported on the first set and $n$ on the second,
* $\varphi(n)\ge6$, and
* the greatest common divisor $g_n$ of the new valuations different from one.

Here a new valuation is the exponent of a prime first appearing at $n$ and outside the discriminant. The gcd of an empty list is zero. No bound is imposed on $A$ or the exponents in $Q,n$. The third condition includes every failure of an odd-exponent witness. It also includes, for example, lists consisting solely of multiples of three.

For **ordinary Lucas sequences** we can allow $\varphi(n)\ge4$. Section 5 gives the sharp thresholds and the corresponding exclusions of higher powers.

The [fixed-sequence proof](gcd-height.md) used a place where a power of the characteristic-root ratio becomes small. As the coefficients vary, that place and the field containing the ratio can change. The replacement is to work with the **rational trace** $x$ and with two fixed conjugates $\xi_i$ and $\xi_j$. When $x$ is large, the quotient $(x-\xi_i)/(x-\xi_j)$ is very close to one. All its prime valuations away from a controlled set are still multiples of the proposed common exponent.

![Two linear factors have a fixed difference. Their quotient approaches one when the trace grows.](uniform-gcd.svg)

**Why keep the totient threshold?** At $n=5$ with $\varphi(n)=4$, set $Q=3^j$ for $j\ge1$ and $A=(5Q^2+6Q+1)/4$. These are coprime integers, since $Q$ is odd and $4A\equiv1\bmod Q$. The ratio $\gamma$ is nontorsion because its rational trace $A/Q-2$ is not integral. Yet the fifth Lehmer term is
$$
 A^2-3AQ+Q^2=\left(\frac{5Q^2-1}{4}\right)^2.
$$
Thus fixed prime supports and $\varphi(n)\ge4$ alone would allow infinitely many exceptions for Lehmer sequences. The first example, $Q=3,A=16$, is even a Lucas sequence, with $P=4$ and $U_5=121$.

## 1. Fixing the field and the allowed primes

Use $\gamma=\alpha/\beta$ and $h$ for absolute logarithmic height. Choose $r\mid n$ with the same prime support as $n$ and $\varphi(r)\ge6$, taking $r=\operatorname{rad}(n)$ unless extra powers are needed. As in [the trace argument](trace-height.md#consequences-for-witnesses), we can take $r\le20\operatorname{rad}(n)$ and $\varphi(r)\le20\varphi(\operatorname{rad}(n))$. For fixed allowed prime sets there are only finitely many choices. Put
$$
 t=n/r,\qquad x=\gamma^t+\gamma^{-t},\qquad
 E=\mathbb Q(\zeta_r+\zeta_r^{-1}),\qquad D=[E:\mathbb Q]=\varphi(r)/2.
$$
Let $S$ consist of the infinite places of $E$ and all places over $2rQ$. The distinct numbers $\xi_i=\zeta_r^i+\zeta_r^{-i}$, one for each pair of opposite units modulo $r$, give
$$
 B_n=\Phi_n(\alpha,\beta)=Q^{tD}\prod_i (x-\xi_i).
$$
Here $x$ is a rational $S$-integer and $B_n$ is a nonzero integer. Outside $S$ the factors have disjoint prime support because their roots stay distinct upon reduction. A prime ideal dividing a factor lies above a new rational prime, and its valuation in that factor equals the valuation of the Lucas or Lehmer term. Indeed the rational prime avoids $nQ$, so the reduced ratio has order $n$, and $E$ is unramified there. This uses [inverse pairing and the local argument](trace-height.md#the-curve-and-its-discriminant).

Suppose $g_n\ne1$. If no factor has a positive valuation outside $S$, take $k=2$. Otherwise let $k$ be a prime divisor of $g_n$. Then every valuation of each factor outside $S$ is divisible by $k$. With $H=1+h(x)$ we have $k\ll D H$, by the product formula at a nonzero valuation and $h(x-\xi_i)\le h(x)+\log4$.

## 2. Why the common prime exponent is bounded

For now all constants may depend on $r$ and the allowed primes of $Q$. The case of $k$ at most the class number of $E$ is already bounded. Otherwise, for two distinct conjugates set
$$
 a=\frac{x-\xi_1}{x-\xi_2}.
$$
The ideal of $a$ in the ring of $S$-integers is a $k$th power, say $\mathfrak b^k$. The class of $\mathfrak b$ is trivial since the class group of the ring of $S$-integers is a quotient of the ordinary class group and $k$ is prime and larger than its order. Hence $a$ is a $k$th power times an $S$-unit. Using a basis of the free part of the $S$-unit group and reducing exponents modulo $k$ gives
$$
 a=\rho Y^k \prod_{i=1}^{s-1}\eta_i^{b_i},
 \qquad 0\le b_i< k,\qquad s=|S|,
$$
where $\rho$ is a root of unity and $Y\in E^\times$. Since $h(a)\le 2h(x)+2\log4$, we have $h(Y)\ll 1+H/k$.

Use absolute values normalized as in [Bérczes, Evertse and Győry, (2.1)](https://arxiv.org/abs/1301.7168), hereafter BEG. At some $v\in S$ we have $\log\max(1,|x|_v)\ge D h(x)/s$. For sufficiently large $H$, at this place
$$
 \log |a-1|_v
 =\log\left|\frac{\xi_2-\xi_1}{x-\xi_2}\right|_v
 \le \log 8-Dh(x)/s .
$$
Indeed the conjugates are bounded by 2 at real places and integral at finite places. Also $a\ne1$. Applying BEG Proposition 3.10 to the displayed product for $a$ gives
$$
 H\ll(1+H/k)\log(2k).
$$
All factors except $Y$ have bounded height, and the largest exponent is $k$. As $k\ll H$, this bounds $k$ effectively.

## 3. Finishing the fixed-support proof

Take $f(X)=(X-\xi_1)(X-\xi_2)(X-\xi_3)$ and $F=E(\sqrt[k]{f(x)})$. This uses $D\ge3$. Outside $S$ and primes over $k$ the extension is unramified by BEG Lemma 3.4. Its degree and discriminant are effectively bounded by the tower formula and BEG Lemma 3.2. With the places above $S$ the equation
$$
 y^k=f(x)
$$
has both coordinates integral outside those places. The cubic has distinct roots and bounded coefficient height. BEG Theorem 2.1 for $k\ge3$ and Theorem 2.2 for $k=2$ now bound $H$. Finally $t h(\gamma)\le h(x)+\log2$. The uniform lower bound $h(\gamma)\ge(\log2)/2$ and the primitive polynomial $QZ^2-(A-2Q)Z+Q$ then bound $n,A,Q$ as in [the trace proof](trace-height.md#consequences-for-witnesses).

## 4. Tracking growing prime sets

The following optional estimate has an absolute effective implied constant. With $R=\operatorname{rad}(|Q|)$ and $R_n=\operatorname{rad}(n)$, a failure of $g_n=1$ with $\varphi(n)\ge6$ requires
$$
 \log\log(3+n h(\gamma))\ll \varphi(R_n)\log(2R_n R).
$$
The additional logarithm compared with [the odd-exponent bound](trace-height.md) comes from controlling the common exponent.

Put $T=\log(2rR)$ and $L=DT$. We write $\exp(O(L))$ for an effective absolute upper bound. Then $s\log(2s)\ll L$ by [the place count](trace-height.md#counting-the-places-in-the-height-estimate), using $2rQ$ instead of $Q$ there. Also $\log|\operatorname{disc}E|\le D\log r$ and the sum of log norms of the finite places of $S$ is at most $DT$. By BEG Lemma 3.5 and (3.8), the class number and the $S$-regulator $R_S$ are each $\exp(O(L))$. Indeed the product of the log norms in (3.8) is at most the product of the norms, and $D\log(2+D\log r)\ll L$.

To control the units, delete one coordinate of their logarithmic lattice, of rank $m=s-1$ and covolume $R_S$. By Minkowski’s second theorem for the unit cube, we can choose $m$ independent units $\eta_i$ with product of the sup norms of their projected log vectors at most $R_S$. Their index $J$ modulo torsion is at most $m^{m/2}$ by the determinant bound. If the prime $k\le J$ we already have $k\le\exp(O(L))$. Otherwise these units still generate modulo $k$th powers and torsion, since raising to the $k$th power is bijective on the finite quotient. Each height is at most $m/D$ times the corresponding sup norm by the product formula. The lower bound in BEG Lemma 3.9 gives $h(\eta_i)\gg 1/(D\log^3(3D))$. Thus
$$
 \prod_i \max(1,h(\eta_i))\le \exp(O(L)),
$$
since $s\log(2s)\ll L$ and $D\le s$.

Consequently $h(Y)\le\exp(O(L))(1+H/k)$. In BEG Proposition 3.10 the number of factors is $s+1$, the degree is $D$, and the place norm is at most $\exp(O(L))$. Its constant and the product of the fixed-factor heights are each at most $\exp(O(L))$. Section 2 therefore gives
$$
 H\le\exp(O(L))(1+H/k)\log(2k).
$$
This includes the small-height case $Dh(x)/s\le\log 8$. Using $k\ll DH$ gives $\log k\ll L$.

In §3, BEG Lemmas 3.2–3.4 now give
$$
 \log|\operatorname{disc}F|
 \le k\log|\operatorname{disc}E|+kD(T+\log k+\log(k!))
 \le\exp(O(L)).
$$
There are at most $ks$ places above $S$ and their finite log norms sum to at most $kDT$. Thus taking logarithms of BEG (2.4) or (2.6) gives $\log H\le\exp(O(L))$. The bound on $t h(\gamma)$ and the choice of $r$ prove the estimate.

## 5. Sharp thresholds at small indices

For ordinary Lucas sequences we can lower the totient threshold to **four**. The extra fact is $A=P^2$. More generally, fixing the square class of $A$ in the Lehmer family also suffices. Here are the results including one step below each threshold. They all keep the finite sets of allowed prime factors of $n$ and $Q$ fixed.

| Family | $g_n=1$ apart from effectively finitely many triples | $g_n\in\{1,2\}$ apart from effectively finitely many triples |
|---|---|---|
| Lucas or fixed square class of $A$ | $\varphi(n)\ge4$ | $\varphi(n)\ge2$ |
| Lehmer with unrestricted $A$ | $\varphi(n)\ge6$ | $\varphi(n)\ge4$ |

**A reusable fact.** Let $f$ be a fixed separable polynomial in $\mathbb Z[X]$ and $x$ a rational number integral away from a fixed finite set of primes. Suppose $f(x)\ne0$ and every valuation of $f(x)$ away from that set is divisible by a common integer $k\ge2$. There are effectively only finitely many possible $x$ if the degree is at least three. Degree two suffices if $k\ge3$.

Indeed enlarge the set by the primes of the leading coefficient, discriminant and ramification in a fixed splitting field. There the different linear factors have disjoint support off the set. If $k\ge3$, replace it by an odd prime divisor or by four when it is a power of two. If all valuations outside the enlarged set are zero, we may simply use three. Otherwise, for a prime exponent the argument of §2 with any two roots in place of the two trace roots bounds the exponent effectively. The roots have fixed heights and fixed local absolute values, so the same proof applies at the finitely many places, including complex places with squared absolute value. Four is already bounded. Finally adjoin a $k$th root of $f(x)$ as in §3 and use BEG Theorems 2.1 and 2.2 with $f$ itself. Theorem 2.1 permits degree two for $k\ge3$.

**Application.** Write $B_n$ in the following table. These are all indices of totient two and four, by the formula for the totient. The entries follow from the homogeneous cyclotomic polynomials.

| $n$ | $B_n$ |
|---|---|
| 3, 4, 6 respectively | $A-cQ$, with $c=1,2,3$ respectively |
| 5, 8, 10, 12 respectively | $A^2-cAQ+eQ^2$, with $(c,e)=(3,1),(4,2),(5,5),(4,1)$ respectively |

At primes outside the allowed sets and 2, every prime divisor of $B_n$ has exact order $n$ and gives a new valuation, as in §1. If $g_n\ne1$, all those valuations have a common divisor at least two, using two for an empty list. If $g_n\notin\{1,2\}$ we can instead take a divisor at least three, using three for an empty list.

* For unrestricted $A$ at totient four, divide by $Q^2$ to get the quadratic $f(x)=x^2-cx+e$ at $x=A/Q$. Its discriminant is nonzero. The degree-two assertion applies, and the reduced fraction determines $A,Q$ up to simultaneous sign.
* For fixed square class write $A=aP_0^2$ with fixed signed squarefree $a$. Write $Q=d b^2$ with $b>0$ and $d$ signed squarefree, with finitely many choices for $d$. At $x=P_0/b$, divide the two rows by $b^2$ and $b^4$ respectively. The polynomials are
$$
 a x^2-cd,\qquad a^2 x^4-cad x^2+e d^2 .
$$
They are separable since $c,d,e$ are nonzero and $c^2\ne4e$ in the second row. The fraction $P_0/b$ is reduced by coprimality, so a bound for $x$ bounds both coefficients. This proves the table.

**Sharpness.** The example at the start shows why the unrestricted Lehmer family needs totient six for $g_n=1$. Already at $n=3$, take $Q=3^j$, $P=(Q+1)/2$ for $j\ge2$. Then $U_3=P^2-Q=((Q-1)/2)^2$, with coprime coefficients and nontorsion ratio, since $P^2/Q$ is nonintegral. This excludes totient two for the Lucas conclusion $g_n=1$. And at $n=3$, $Q=1$, $A=1+2^j$ for $j\ge3$ gives Lehmer term $2^j$ with $g_3=j$ since the first two positive terms are 1 and $A-4$ is odd. Thus the second Lehmer threshold cannot be lowered to two either.

The [integer checks](uniform-gcd.py) verify the counterexample family for the first 30 exponents and the trace identities and disjoint-support argument on sample data. The proof is on paper. The height estimates and the $S$-unit argument have not been formalized. No priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and writing. Independent review is pending.
