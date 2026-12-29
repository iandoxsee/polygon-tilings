# Short chains force full signs higher in the tower

**Proposed theorem for independent review.** Let $q\ge5$ be a prime, and let $D_j$ be the new sign deficiency at $q^j$ in [the prime-power test](windows.md#4-what-would-have-to-go-wrong-at-every-higher-power). Set
$$
 w=v_q(2^{q-1}-1),\quad h=(q-1)/2,\quad f=\varphi(2h),\quad
 A=2^{\omega(2h)-1},\quad
 B=1+(4A+1)\lceil\sqrt h\rceil .
$$
Here $\omega$ counts distinct prime divisors. Then
$$
 q^{j-2w}>(2B+2h/\sqrt f)^f
 \quad\Longrightarrow\quad D_j=0. \tag{1}
$$
In particular a sufficient threshold is $j>2w+(1/2+o(1))f$ as $q\to\infty$, since $A=q^{o(1)}$ and $f=q^{1+o(1)}$. Keep the smaller of this and [the previous bound](rank.md) at small primes. In the repeated-prime setting of [the old-prime test](windows.md), this bounds the exponent of the largest prime in any counterexample. The uniform estimate does not decide the second layer. Section 5 addresses this level under an extra cofactor condition.

**Idea.** The earlier bound kept all the numerator shifts distinct. Here the shifts can be arbitrary. Clearing denominators gives one translated product per direction. In any chosen direction, one term of its own product is isolated. All the other products come in adjacent pairs along that direction. To cancel the isolated term they must fill a long chain of consecutive positions. Two well-separated products on one such chain cannot be well separated on a chain in a different direction. Counting pairs gives the contradiction.

![Sufficient exponents at 257 and 1093 before and after counting chains](towerupper.svg)

## 1. Reduce to arbitrary translates

Put $m=q^j$, $d=q^w$, $M=m/d$ and $L=M/d$. By (1) we have $j>2w$. Let $U$ consist of $u=\eta^i$ for $0\le i<h$, where $\eta$ generates the order-$2h$ subgroup modulo $m$. Suppose $D_j>0$. By [the multiplicative and additive transforms, §§1–2](rank.md#1-separate-the-multiplicative-sums), there are nonzero scalars $c_u$ in the algebraic closure of $\mathbb F_2$ and an element $X$ of order $d$ such that
$$
 \sum_{u\in U} c_u\frac{Z^{r_u/u}}{1+Z^{d/u}}=0
 \quad\text{whenever }Z^M=X,
 \qquad r_u=u\bmod d.
$$
Take $b_u=1/u$ modulo $m$. Then $r_ub_u\equiv1\bmod d$. Divide by $Z$, put $Y=Z^d$ and take $a_u=(r_ub_u-1)/d$. Every root of $Y^L=X$ arises, and the denominators are nonzero since $Y$ has order $M$. Clearing them gives
$$
 P(Y)=\sum_{u\in U} c_u Y^{a_u}\prod_{v\ne u}(1+Y^{b_v})=0
 \qquad\text{in }\overline{\mathbb F}_2[Y,Y^{-1}]/(Y^L-X). \tag{2}
$$
Indeed $L$ is odd, so the $L$ roots are distinct. Below we rule out (2) for **any** integer shifts $a_u$.

In this quotient coefficients are grouped by exponents modulo $L$, with a nonzero weight $X^t$ for a shift by $tL$. A convenient convention is to define the coefficient at an arbitrary integer $n$ as the coefficient of residue zero of $Y^{-n}P$. Thus multiplication by $Y^b$ shifts this coefficient exactly by $b$, including at a wrap.

## 2. Two estimates on directions

Use the complex primitive $2h$th root $\zeta$ and $\alpha_u=\zeta^{-i}$ when $u=\eta^i$. Reduction $\zeta\mapsto\eta$ modulo $L$ is defined since the order remains $2h$ modulo $q$. In particular $\alpha_u$ reduces to $b_u$. For $z\in\mathbb Q(\zeta)$ let $\|z\|$ denote the root mean square of the absolute values over its $f$ embeddings. We will use these two facts.

* An algebraic integer in $\mathbb Z[\zeta]$ reducing to zero modulo $L$ and of norm $\|z\|\le2B+2h/\sqrt f$ must vanish. Otherwise its absolute field norm is a positive multiple of $L$ and is at most $\|z\|^f<L$. Also $\|\alpha_u\|=1$, and a sum $\sum_v e_v\alpha_v$ with $e_v\in\{-1,0,1\}$ has norm at most $h/\sqrt f$, by summing squared moduli over all odd exponents of $\zeta$ as in [the earlier argument](rank.md#3-show-that-a-coefficient-survives).
* Define $\ell_u(z)=\operatorname{Tr}(z/\alpha_u)/f$. Then $\ell_u(\alpha_u)=1$, $|\ell_u(\alpha_v)|\le1/2$ for $v\ne u$, and $\sum_v |\ell_u(\alpha_v)|=A$. Indeed the normalized trace of a root of unity of order $s\mid2h$ is $\mu(s)/\varphi(s)$ by summing the primitive $s$th roots. Distinct directions do not differ by sign, and the sum of absolute values over all $2h$ roots is $\sum_{s\mid2h}|\mu(s)|=2A$. Taking one from each opposite pair halves the sum.

Call a subset sum of the directions $\alpha_v$ a position. Differences of positions satisfy the first estimate and have absolute $\ell_u$-value at most $A$.

## 3. An isolated contribution forces a chain

Fix $u$. Use the linear functional $z\mapsto\operatorname{Im}(z/\alpha_u)$. It vanishes on $\alpha_u$ and is nonzero on every other direction since the only real roots of unity are $\pm1$. Among the subsets of directions excluding $u$ the functional has a unique maximizing subset, consisting of the positive directions. Write $\beta$ for its sum and $n$ for $a_u$ plus the sum of the corresponding $b_v$.

The $u$ summand of (2) has coefficient $c_u$ at $n$ and zero at $n+k b_u$ for $0<|k|\le B$. Indeed another subset with position $\gamma$ contributing there would give
$$
 \gamma-\beta-k\alpha_u\equiv0\pmod L
$$
under reduction. By §2 this is equality in the number field. Applying the functional forces the maximizing subset itself, hence $k=0$.

Write all the other summands together as $(1+Y^{b_u})Q_u$. Denote the coefficient of $Q_u$ at $n+k b_u$ by $d_k$. By (2),
$$
 d_k+d_{k-1}=c_u[k=0]\qquad(-B\le k\le B).
$$
Thus either $d_0,\ldots,d_{B-1}$ or $d_{-1},\ldots,d_{-B}$ are all nonzero. Choose a nonzero run of $B$ consecutive slots. In each slot choose one contributing product. Its label is some $v\ne u$ and, for a position $\gamma_k$ using neither $u$ nor $v$, it satisfies
$$
 a_v+\operatorname{red}(\gamma_k)\equiv n+k b_u\pmod L. \tag{3}
$$

## 4. Count pairs of products

Sample every $4A+1$ slots in this chain, starting at its first slot. There are $s=1+\lceil\sqrt h\rceil$ samples. All chosen labels are distinct. Otherwise subtract (3) at two occurrences of one label. Lifting the congruence by §2 would express $t\alpha_u$ as a difference of positions with $|t|\ge4A+1$, contrary to $|\ell_u|\le A$ on such differences.

No unordered pair of sampled labels can recur for another direction $u'$. Indeed order the two labels the same way on both chains and subtract their two instances of (3) on each chain, then subtract the results to eliminate the shifts. This gives
$$
 t\alpha_u-t'\alpha_{u'}\equiv
 (\gamma_1-\gamma_2)-(\gamma'_1-\gamma'_2)\pmod L
$$
under reduction, where $4A+1\le |t|,|t'|\le B$. The difference has norm at most $2B+2h/\sqrt f$, so the equality lifts. Suppose $|t|\ge |t'|$, exchanging the chains if necessary. Applying $\ell_u$ gives
$$
 |t|/2\le |t|-|t'|/2\le2A,
$$
a contradiction.

There are $h$ directions, so this would require $h\binom{s}{2}$ distinct pairs of labels among $\binom h2$ available. The former is larger since $s(s-1)>h-1$. This proves (1).


## 5. A second bound starting at the square

There is a different estimate at the bottom of the tower if $h=cP$ with $P$ an odd prime not dividing $c$. Write $c_o$ for the odd part of $c$ and use order one at modulus one. Suppose
$$
 \operatorname{ord}_P(2)=P-1,\qquad
 \gcd\big(\operatorname{lcm}(\operatorname{ord}_{c_o}(2),\operatorname{ord}_q(2)),P-1\big)=1,
 \qquad q>\big(4c(c+1)+1\big)^{3c}.
$$
Then
$$
 D_j\le c\,\varphi(q^{j-1})
$$
at $j=2$, and also at every $j\ge3$ if $w=1$. In particular this is incompatible at the square, for sufficiently large $q$, with [the inverse-label lower bound](inverse.md) under a missing witness, since the size condition gives $c=O(\log q)$. The separate [prime-level criterion](upper.md) already handles such cofactor conditions in the Lucas application. This result gives additional information about the signs themselves.

**Proof.** For this argument set $M=q^{j-1}$ and $K=\{1+tM:t\bmod q\}$. Split the roots of unity of order dividing $q-1$ modulo $q^j$ into subgroups of orders $2c$ and $P$, writing $U_0$ for representatives up to sign of the first subgroup and $V$ for the second subgroup. Suppose a missing character on the new part is nontrivial on $V$. Write $\theta$ for its component on $U_0$, and $X$ for its value at $1+M$, of order $q$.

Just as in [the separation argument](rank.md#1-separate-the-multiplicative-sums), its weighted sign sum vanishes separately on every coset of the subgroup generated by $U_0,V,K$. At $j=2$ this is automatic. At higher layers it follows from $w=1$. The sign sum vanishes for every odd multiplier, including $1+2M$. Taking Frobenius powers keeping $\theta,X$ fixed makes the component on $V$ range over every nontrivial character there, by the coprimality condition. Fourier inversion on $V$ now says that
$$
 G(y)=\sum_{u\in U_0}\theta(u)\sum_{t\bmod q}X^t S_{1+2M}(uy(1+tM))
$$
is invariant under multiplying the unit $y$ by any member of $V$. Under the order-$2c$ subgroup it transforms by the inverse of $\theta$, since signs are even. Choose $y_0$ in the subgroup of order $q-1$ reducing to $1/2$ modulo $q$. Thus $G(y_0)=\gamma G(1)$ with $\gamma$ a nonzero scalar fixed by any Frobenius power fixing $\theta$.

The inner sum, as in [the additive transform](rank.md#2-transform-the-sums-in-an-additive-variable), is
$$
 (1+X^{-2})\frac{X^{-\lfloor uy/M\rfloor/(uy)}}{1+X^{1/(uy)}}.
$$
Cancel the common factor. Writing $b_u=1/u\bmod q$, we obtain for some exponents $a_u,d_u$ modulo $q$
$$
 \sum_{u\in U_0}\theta(u)
 \left(\frac{X^{a_u}}{1+X^{2b_u}}+
 \gamma\frac{X^{d_u}}{1+X^{b_u}}\right)=0. \tag{4}
$$
Frobenius supplies at least $P$ distinct nonidentity roots for (4). Indeed $P\mid\operatorname{ord}_q(2)$, since otherwise that order divides $2c$ and $q\le 2^{2c}-1$. Also $P\nmid\operatorname{ord}_{c_o}(2)$ since $P>c$. The Frobenius orbit of $X$ over the field of the coefficients therefore has length divisible by $P$.

Put $R=4c(c+1)+1$. Among the $q$ multiples of the vector with $3c$ coordinates $a_u,d_u,b_u$, two have their representatives in the same box on dividing each interval $[0,q)$ into $R$ equal pieces. Subtracting gives a common nonzero dilation with all exponents represented by integers of absolute value below $q/R$. Replace the exponents by these representatives. The dilation permutes the nonidentity roots, so there are still at least $P$ zeros.

The resulting rational function is nonzero. The absolute values of the compressed $b_u$ are distinct, since $U_0$ uses representatives up to sign. Choose the largest, say $b$ in absolute value. At a primitive root of order the odd part of $b$, the denominator with exponent $2b$ has strictly greater vanishing order than any other denominator. Indeed an exponent must be divisible by that odd part to give a zero, and matching its multiplicity would require divisibility by $2b$. The numerator monomial does not vanish there.

Clear denominators by the product of the $c$ factors with doubled exponents, which are squares in characteristic two. The resulting nonzero Laurent polynomial has exponent width less than $(2c+2)q/R<P$. Each numerator shifts the product range by at most $q/R$ in either direction. This contradicts the root count and excludes a nontrivial component on $V$.

There remain at most $c_o\varphi(q^{j-1})$ roots of the sign polynomial on the new part, of multiplicity at most $c/c_o$ by the cyclic model. This proves the second bound.

## 6. Checks and scale

The [audit](towerupper.py) computes both cutoffs with exact integer comparisons. For $q=257$ the threshold falls from 185 to 117. At the Wieferich prime $1093$ it falls from 721 to 309. These are sufficient thresholds and say nothing about how early stabilization actually begins.

At $q=5,7,11,13,17$ the script checks the trace sums, isolates the extreme subset in every direction, and tries all coefficient vectors in $\{-2,-1,0,1,2\}^h$ against all pairs of well-separated displacements on distinct chains. For §5 it checks the conditions at $q=839$, then computes $D_2$ directly by the binary polynomial gcd. It finds zero, within the proved upper bound of 838. [Output](towerupper.txt). Run with Python 3 and SymPy.

~~~sh
python3 -B towerupper.py | diff - towerupper.txt
~~~

**Scope.** The new counting argument is conditional only on the transform of the earlier sign draft for the assertion about $D_j$. It needs neither class number estimates nor a computation. It has not been Lean-verified. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and writing. No priority claim is intended.
