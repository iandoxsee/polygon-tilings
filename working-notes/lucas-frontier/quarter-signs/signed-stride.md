# Negating one powered root

[Lean transfer](SignedStride.lean) · [Census and independent checks](check_signed_stride.py) · [Run log](signed-stride-checks.txt) · [Earlier report](parallel.md)

**A uniform family.** Let $a>|b|>0$ be coprime integers with $ab\equiv2\pmod4$. For **every** $d\ge4$ and **every** $n\ge2$, the Lucas sequence with
$$
           P=\pm(a^d-b^d),\qquad Q=-(ab)^d
$$
has a witness at $n$. The lower bound 4 on the stride is sharp. For example, taking $a=2,b=1$ gives $(2^d-1,-2^d)$ for all $d\ge4$. Both the coefficient size and the powers of two in $Q$ are unbounded.

This is a paper proof using Granville's Theorem 3. The general transfer and two cutoff implications are checked in Lean 4.24 with Std. Neither the published input nor the small-stride argument nor the counting estimates below are part of that formalization. The wider census includes earlier proof drafts. The general conjecture remains open.

## 1. Transfer with exact multiplicity

Write $U_0=0$, $U_1=1$, $U_{k+2}=P U_{k+1}-Q U_k$. A witness at $m$ is a prime away from $P^2-4Q$ dividing $U_m$ to odd order and dividing no earlier positive term. Changing the sign of $P$ multiplies $U_k$ by $(-1)^{k-1}$ for $k\ge1$, so we use positive $P$.

For $a>|b|>0$ coprime, drop the parity restriction on $ab$. Put
$$
 \tau(n)=\begin{cases}
 2n & n\text{ odd},\\
 n/2 & n\equiv2\pmod4,\\
 n & 4\mid n.
 \end{cases}
$$
This involution interchanges odd indices and twice-odd indices. It preserves the set of indices above 2.

**Transfer.** For $d\ge1$, $n\ge2$, any odd witness at $d\tau(n)$ for $(a+b,ab)$ is a witness at $n$ for $(a^d-b^d,-(ab)^d)$ with exactly the same exponent. There is no coprimality condition on $d,n$.

*Proof.* A source witness $\ell$ misses $ab$ by the recurrence and misses $a-b$ by the discriminant. Since $(a-b)U_j=a^j-b^j$, the order of $a/b$ modulo $\ell$ is precisely $d\tau(n)$. Thus $x/y$ with $x=a^d,y=b^d$ has order $\tau(n)$. Negating an element of odd order doubles its order, negating one of twice-odd order halves it, and negating one of order divisible by four preserves its order. This follows from uniqueness of the element of order 2 in the field. Hence $-x/y$ has order $n$ and $\ell$ misses $x+y$, whose square is the target discriminant.

The denominators in the two formulas for $U$ are therefore units. Compare the numerators.

* For odd $n$, the source numerator is $(x^n-y^n)(x^n+y^n)$. The first factor is a unit and the second is the target numerator.
* For $n=2m$ with $m$ odd, the target numerator is $(x^m-y^m)(x^m+y^m)$. The first factor is the source numerator and the second is a unit since $x^m\equiv y^m\not\equiv0$ and $\ell$ is odd.
* For $4\mid n$ the numerators agree.

This proves equality of valuations, including at $n=2$. The rank statement also shows why the formal definition asking for divisibility exactly at multiples agrees with first occurrence. In the Lean file, `PrimeLaw` supplies nonvanishing and Euclid's lemma, and the prime must miss 2. For coprime integer roots the prime 2 cannot be a witness above index 2. It either divides $U_2$ or misses every positive term.

**Consequences.** Suppose all source indices $m\ge N$ have witnesses, $N\ge3$. All target indices $n\ge2$ with $d\tau(n)\ge N$ work. In particular

* $d\ge N$ gives every $n\ge2$,
* $3d\ge N$ gives every $n\ge3$,
* an arbitrary $d$ gives every $n\ge\max(2,\lceil2N/d\rceil)$.

For $v_2(ab)=2,3$ this applies directly using [Signed cutoffs](../sieve/signed-cutoffs.md). For positive $ab$, let $D$ be the odd squarefree part of $ab$ after discarding the factor of two. One may take $N=12D(8\sigma(D))^3$, or 13 and 25 respectively for $D=1,3$. For an odd-product example, $(3^d-1,-3^d)$ has every $n\ge3$ for $d\ge5$ by the [separate draft at $(4,3)$](q3.md) with $N=13$.

## 2. A sharp uniform stride

Now assume $ab\equiv2\pmod4$. The source $(a+b,ab)$ is coprime with discriminant $(a-b)^2>0$. [Granville, Theorem 3](https://arxiv.org/abs/1212.6306), in [the census convention](../census/README.md), supplies $N=7$. The transfer gives **every $n\ge3$ for every $d\ge3$**, and gives $n=2$ for $d\ge7$.

At $n=2$ the term is $A=a^d-b^d$, positive and odd, and $\gcd(A,a^d+b^d)=1$. So it suffices to show $A$ is nonsquare. For each remaining stride we find a factor $F$ with an odd-exponent prime absent from the complementary factor.

* **4.** Take $F=a^2+b^2\equiv5\pmod8$. It is coprime to $a^2-b^2$.
* **5.** Take $F=A/(a-b)$. Of its five terms the odd fourth power contributes 1, the mixed square contributes 4, the term linear in the even root contributes 2 or 6, and the others vanish modulo 8. Thus $F\equiv3$ or $7$. Its gcd with $a-b$ divides 5 by substitution. Neither a square nor five times a square can have that residue.
* **6.** Of $a^2+ab+b^2$ and $a^2-ab+b^2$ one is 7 modulo 8. Choose that one for $F$. The two are coprime since their difference is $2ab$ and they are odd and coprime to $ab$. Each can share only 3 with $(a-b)(a+b)$, by substituting $a=\pm b$. Thus $F$ would have to be a square or three times a square if $A$ were square, impossible modulo 8.

This proves the opening claim. For $d=3$, the coprime positive roots $74,47$ have product 2 modulo 4 and $74^3-47^3=549^2$. The target fails at index 2. No smaller uniform stride threshold works.

For $d=2^j$ with $j\ge2$ this gives an infinite family outside the earlier rules even with ordinary sampling. The target has $Q<0$ and $v_2(Q)=2^j$. Any nontrivial ordinary parent would require an odd stride greater than one dividing $2^j$.

## 3. How far can the transfer go?

Let $R=\alpha/\beta$ for any real, nondegenerate, coprime Lucas pair $(P,Q)$, with $\Delta=P^2-4Q$. If a second coprime integer Lucas pair has root ratio $-R^d$ or its inverse, then
$$
 \frac{P'^2}{Q'}=2-R^d-R^{-d}=-\frac{\Delta U_d(P,Q)^2}{Q^d}.
$$
Both fractions are reduced since $U_d\equiv P^{d-1}\pmod Q$ and $\gcd(\Delta,Q)=1$. Their absolute numerators agree, so $\Delta$ must be square. This already accounts for arbitrary rescalings of the two new roots by a common factor. Conversely a square discriminant gives integer roots by parity. Thus the square condition is exact for this operation.

Ordinary sampling preserves the discriminant square class by $\Delta_d=\Delta U_d^2$. A succession of ordinary and signed powers of a ratio reduces to $R^d$ or $-R^d$, up to inversion. Consequently one signed step from each direct source, alongside the old ordinary samples, exhausts this closure. These arguments limit the operation, leaving other approaches to nonsquare discriminants open.

## 4. Growth of the actual gain

Extend the [original direct rules](../census/census.py) and [stages through 2](scaling_census.py) unchanged to $|P|,|Q|\le B$. Include all ordinary samples as before. Let $G(B)$ be the number of **additional signed pairs** reached using §1, counting both signs of $P$. This measures the specified rules, independently of any claims of historical priority. Then
$$
 G(B)=\frac{3}{4\pi^2}\sqrt B\log B+O(\sqrt B).
$$
In particular this is an unbounded gain of density zero. The leading term uses only the existing signed-cutoff theorem and the transfer.

**Main families.** Write $H(Y)$ for the number of ordered pairs of positive coprime odd integers $u,v$ with $uv\le Y$. For $c=4,8$ take the two positive roots $cu,v$ in decreasing order and $d=2$. They give
$$
 (P,Q)=(\pm((cu)^2-v^2),-(cuv)^2),\qquad uv\le\sqrt B/c.
$$
The bound on $|Q|$ implies the one on $|P|$. From $\sqrt\Delta=(cu)^2+v^2$ and $|P|$ we recover the squared roots and identify the even one. The two families have different $v_2(Q)$. There are exactly $2H(\sqrt B/4)+2H(\sqrt B/8)$ signed pairs before removing ordinary samples. Direct coverage fails since $16\mid Q$ and $Q<0$. A nontrivial ordinary stride must be odd and divide 4 or 6, leaving only stride 3 when $c=8$. In that case $uv$ must be a cube, so both $u,v$ are cubes. This removes at most $O(B^{1/6}\log B)$ pairs.

**Exhaustion up to smaller terms.** We use $a>|b|>0$ and $t=|ab|\ge2$. For $d\ge3$ there are $O(B^{1/3}\log B)$ possibilities in total by counting pairs with $t\le B^{1/d}$. The $d=3$ term has this bound and the at most $\log_2 B$ remaining terms each cost $O(B^{1/4}\log B)$.

For $d=1,2$ use the following features of the direct classifier.

* If $t$ is even, at stride 1 a change of sign can add a pair only from a positive square $t$ with $v_2(\sqrt t)=2,3$. The two coprime roots are squares, giving precisely a construction already included among the main families. At stride 2 the case $v_2(t)=1$ is directly covered at the target. Valuations 2 and 3 give the main families for either source sign. Higher source valuations require a positive square $t\le\sqrt B$, costing $O(B^{1/4+\epsilon})$ by the divisor bound.
* If $t$ is odd, write the absolute roots as $a$ and $h=|b|$. For $t\equiv3\pmod4$ the positive-product pair has $4\mid a+h$ and the negative-product pair has $2\parallel a-h$. Their tested odd squarefree parts coincide, because $((a-h)/2)^2+t=((a+h)/2)^2$. Both are therefore covered together or missed together. For $t\equiv1\pmod4$ the negative-product pair has $4\mid a-h$ and is outside the direct rules. The positive-product pair has $2\parallel a+h$ and needs $t$ square. The earlier negative-square conic never intervenes here since $t$ square forces $4\mid a-h$.
* Thus at stride 2 with $t$ odd, the direct source requires $t$ to be a square or 3 or 5 times a square, with $t\le\sqrt B$. At stride 1 a gain needs $a=x^2,h=y^2$ with $xy\le\sqrt B$. The second splitting then tests the odd squarefree part of $xy(x+y)^2$, so $xy$ is a square or 3 or 5 times a square. Each count is $O(B^{1/4+\epsilon})$, again by the divisor bound.

This gives
$$
 G(B)=2H(\sqrt B/4)+2H(\sqrt B/8)+O(B^{1/3}\log B).
$$
Without coprimality the odd hyperbola count is $Y\log Y/4+O(Y)$ by summing over the first odd variable. Möbius inversion over the odd common divisors multiplies the leading coefficient by $\sum_{k\ \mathrm{odd}}\mu(k)/k^2=8/\pi^2$, with the log-weighted error still $O(Y)$. Substitution gives the claimed constant.

## 5. Reproducible census

At $B=1000$ the denominator is 2,433,528 eligible signed pairs. Each row below is a separate comparison using the same source assumptions before and after. The last row assumes the [rank hypothesis](parallel.md) and has no bearing on the unconditional transfer.

| Source rules | Ordinary included | Added by signed strides | Combined |
|---|---:|---:|---:|
| Original census including its drafts | 1,499,778 | 20 | 1,499,798 |
| Through the drafts at 3 and 5 | 1,507,678 | 26 | 1,507,704 |
| Conditional projection including row C | 1,992,288 | 40 | 1,992,328 |

The [log](signed-stride-checks.txt) lists all 13 positive-$P$ representatives in the middle row and the inputs $(a,b,d,N)$. The ten with even $Q$ use the [signed theorem](../sieve/signed-cutoffs.md) at the source. The other three use the [draft at 3](q3.md). For the sharper individual cutoffs, $D=5,7$ also use [extended calculations](../sieve/cutoff-lean.md). All the chosen strides are at least 2 and all the source cutoffs are at most 31, so every $n\ge31$ follows from $d\tau(n)\ge n$. Direct checks from 2 through 120 complete the short range. **All 26 work from index 3, and 22 work from index 2.** The exceptions at 2 have $(|P|,Q)=(8,-9),(9,-400)$. In the former case 2 divides the discriminant, and in the latter $|U_2|=9$.

Run from this directory in the repository, with assertions enabled.

~~~sh
python3 check_signed_stride.py
lean -DwarningAsError=true SignedStride.lean
~~~

The checker compares the original direct rules and ordinary sample destinations with the sibling census, then enumerates the signed steps in two directions. The forward search bounds the product of the source roots, allowing the source trace to exceed the box. The reverse search takes square discriminants at the targets and uses exact integer power lookups. Both searches must find the same set of sources for each gain. The separate recurrence audit tests first occurrences and valuations directly, including negative second roots. The finite checks serve as regression tests. The proofs above supply the unbounded conclusions.
