# All old-prime returns outside a thin set of primes

[Real returns](../sieve/return-rank.md) · [Smooth periods](smooth-periods.md) · [Integer checks](check_return_next.py)

**Research draft for review.** There exist absolute constants $b,c>0$ with the following property. Set
$$
 L=\log X,\qquad W=\sqrt{L\log L},\qquad B=\exp(bW).
$$
Apart from $O(X\exp(-cW))$ odd primes $q\le X$, the statement below holds simultaneously for **all** coprime nonzero integers $|P|,|Q|\le B$ with nontorsion characteristic-root ratio.

For every $H>2$ dividing either $q-1$ or $q+1$, and every $e\ge1$, the signed homogeneous cyclotomic factor satisfies
$$
                C_{Hq^e}=\Phi_{Hq^e}(\alpha,\beta)\ne\pm q y^2
                  \qquad (y\in\mathbb Z).                         \tag{1}
$$
In particular, if $q\nmid PQ\Delta$ with $\Delta=P^2-4Q$ and $H$ is the first positive index with $q\mid U_H$, every return $Hq^e$ has a witness. Here $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness first divides at the indicated index, avoids $\Delta$ and occurs to odd order. **Both signs of the discriminant are allowed.** No divisor of $H$ is prescribed. The exceptional primes for any fixed sequence have convergent reciprocal sum by dyadic summation.

The real-root [Return theorem](../sieve/return-rank.md) is stronger on actual real returns. The point here is the nonreal case, including all exponents at once, and excluding the two twisted forms even when $H$ is only a possible rank. This permits infinitely many exceptional primes. At $(P,Q)=(1,2)$ the prime $5$ first occurs at $6$, and $C_{30}=-5$. A claim starting at 13 for all complex returns would be false.

## 1. The arithmetic reduction

We may omit $q\le\exp(W)+1$, so take $q>5$. At a true return the reduced ratio has order $H>2$ dividing $q\pm1$ by Frobenius. The valuation of $C_{Hq^e}$ at $q$ is **exactly one**. Indeed at a place above $q$ in the root field the roots are units and the field is unramified. For the ratio $g=\alpha/\beta$, $g^{Hq^{e-1}}-1$ has positive valuation. Raising $1+x$ to the odd prime $q$ increases the valuation of its difference from one by exactly one, by the binomial theorem. In $U_{Hq^e}/U_{Hq^{e-1}}$ the only factor divisible by $q$ is $C_{Hq^e}$ by the order calculation. This step of [Return §1](../sieve/return-rank.md) uses no real-root hypothesis.

For any rational prime $t$ dividing $C_n$, $t\nmid Q$ and the reduced order is $n/t^{v_t(n)}$, dividing $t\pm1$. These follow by cyclotomic reduction and Frobenius, including order one at repeated roots. At $n=Hq^e$ no other index prime can divide $C_n$, since every prime of $H$ is below $q$ and would have to admit an order divisible by $q$. Off the index the order is $n$, so such primes are primitive outside the discriminant, with unchanged valuations in $U_n$. Failure now implies one of the two forbidden forms in (1). This proves the application once (1) is established.

## 2. A variable prime divisor of the neighbor

Fix $\epsilon=\pm1$ and write $q=Mr+\epsilon$ with $r$ a **prime** in $(R,2R]$, $R\ge\exp W$, $M\le(X+1)/R$. Temporarily fix $M,P,Q$, and a divisor $H_0\mid M$. Consider either
$$
                   H=H_0\quad\text{or}\quad H=rH_0,
$$
requiring $H>2$. This accounts for all divisors of $q-\epsilon$ even if $r\mid M$ by assigning the extra copy as needed. We count the candidate $r$ in this interval, with a saving of a fixed power of $R$. The pivotal fact is that the **twist** $q$ varies independently of the local value of $C_{Hq^e}$.

Choose a small absolute $\sigma>0$ as in §3 and take $Y=\lfloor(\log R)^{1+\sigma}\rfloor$. Use odd auxiliary primes $Y<\ell\le2Y$ not dividing $M Q\Delta$. Reduce both roots in $\mathbb F_{\ell^2}$, fix an ordering, and put $D=\ell^2-1$ and $g=\alpha/\beta$ there. In the constant case $H=H_0$ omit also tests where the order of $g$ equals $H_0$. No analogous removal is needed in the variable case since $H\ge r>D$. Thus
$$
 C_{Hq^e}=\beta^{\varphi(H)(q-1)q^{e-1}}
           \frac{\Phi_H(g^{q^e})}{\Phi_H(g^{q^{e-1}})}                 \tag{2}
$$
has nonzero numerator and denominator in the field, with the ordinary polynomial on the right. Indeed $\ell\nmid H$ and $q>D$ is prime at the actual points, hence raising to $q$ preserves orders.

**Local claim.** At these points the value of (2) depends only on $r\bmod D$ and $e\bmod\varphi(D)$ for the fixed data. This is immediate at constant $H$. In the variable case $r\mid M$ is possible, but $r\nmid H_0$ is needed below. We therefore discard the points $r\mid M$ at the outset, at most $O(\log X)$ per $M$, or globally $O(X\exp(-W))$ by summing the multiples of $r^2$.

Now $\varphi(H)=\varphi(H_0)(r-1)$ and $\Phi_H(z)=\Phi_{H_0}(z^r)/\Phi_{H_0}(z)$. The orders of both input values $z$ in (2) coincide. If that order is different from $H_0$ the quotients are ordinary evaluations depending only on $r\bmod D$. If the order is $H_0$, use instead
$$
 \Phi_H(z)=r z^{r-1}\frac{\Phi_{H_0}'(z^r)}{\Phi_{H_0}'(z)} .
$$
The zeros are simple since $\ell\nmid H_0$ and $r$ is prime to $D$. The scalar $r$ modulo $\ell$ cancels **between the two evaluations**. This cancellation is essential for the local claim. The argument includes $H_0=1,2$. A sign for the ordering of the roots need not be specified since (2) lies in the prime field.

For formal residues $r\bmod D$ define a bounded score factor $A_\ell(r)$ equal to the Legendre symbol of (2) at the actual prime points, for one fixed exponent class. Set it to zero on any residue not realized, or use the formulas where defined. The local claim makes the function well defined. Fix one candidate sign $\xi=\pm1$ and put
$$
            S_\ell(r)= A_\ell(r)\left(\frac{\xi(Mr+\epsilon)}\ell\right).
$$
Every candidate with $C_{Hq^e}=\xi q y^2$ scores **one at every retained test**. The score has absolute value at most one, period $\ell D$, and conditional mean zero over $r\bmod\ell$ at fixed $r\bmod D$, since $\ell\nmid M$. Unlike in the untwisted sieve, we need no estimate for the bias of $A_\ell$.

## 3. Restricting all exponents at once

Use the [smooth-period argument](smooth-periods.md#3-the-common-period-is-the-decisive-issue) for both neighbors. There is a fixed $\eta>0$ such that $\gg Y/\log Y$ primes $\ell\in(Y,2Y]$ have every prime factor of $\ell-1$ and $\ell+1$ at most $Y^{1-\eta}$. Indeed if a larger prime $v$ divides either neighbor, write $\ell=av\pm1$, $a\le3Y^\eta$ even. The standard upper-bound sieve for the two linear forms $v,av\pm1$ used there gives
$$
 \ll \frac{a}{\varphi(a)}\frac{Y/a}{\log^2 Y}
$$
possible $v$ for each $a$ and sign. The two signs have identical local root counts. Summing costs $O((\eta+1/\log Y)Y/\log Y)$, so choose $\eta$ small. Take $\sigma>0$ with $(1+\sigma)(1-\eta)<1$. The common exponent period
$$
 E=\operatorname{lcm}_{\ell}\varphi(\ell^2-1)
$$
satisfies $\log E\ll Y^{1-\eta}=o(\log R)$ since every prime in those totients is at most $Y^{1-\eta}$ and each contributes at most $\log(4Y^2)$, by the prime-counting bound.

The exclusions from $Q\Delta$ cost $O(1+\log B)=O(\log R)=o(Y/\log Y)$. At fixed $H_0$ every discarded order-$H_0$ test divides $U_{H_0}$ and satisfies $\ell\equiv\pm1\bmod H_0$. Since $\log |U_{H_0}|\ll H_0\log(2B)$, their count is
$$
 \ll \min(H_0\log(2B),1+Y/H_0)\ll 1+\sqrt{Y\log(2B)}
 =o(Y/\log Y).
$$
Finally discard $M$ divisible by at least $J_0/2$ of the $J_0$ initial smooth tests. For $M\le (X+1)/R$, counting multiples of products gives at most
$$
             ((X+1)/R)\, 2^{J_0}Y^{-J_0/2}
$$
such $M$. This discard is per $M$, before choosing any divisors or coefficients. Otherwise $J\gg Y/\log Y$ tests remain.

## 4. A power saving in each variable-prime interval

For fixed data including an exponent class and the two sign choices, take
$$
                  k=\left\lfloor\frac{\log R}{12\log(2Y)}\right\rfloor.
$$
Expand the $2k$th moment of $J^{-1}\sum S_\ell(r)$ for **integer** $R<r\le2R$. Each monomial has period at most $(2Y)^{6k}\le\sqrt R$. Its interval mean differs from the complete mean by $O(R^{-1/2})$ by summing full periods, hence the same is true for the normalized moment.

In the complete model first condition on every $r\bmod(\ell^2-1)$. Each test prime exceeds every factor of every such period by the smoothness requirement. CRT therefore makes the $r\bmod\ell$ independent uniform residues under this conditioning. The scores are conditionally independent, bounded by one and centered. The mean of the normalized $2k$th power is at most $(Ck/J)^k$ for an absolute constant $C$, by integrating the Hoeffding tail $2\exp(-Jv^2/2)$. This argument with the full common modulus gives all the complete monomial means without using that modulus as an interval length.

The fraction scoring one throughout is consequently at most
$$
 (Ck/J)^k+O(R^{-1/2})\le R^{-\sigma/(12(1+\sigma))+o(1)}.
$$
Indeed $\log(J/k)\ge\sigma\log\log R-O(1)$. A union over the two target signs and $E=R^{o(1)}$ exponent classes leaves $O(R^{1-\delta})$ candidates with $\delta=\sigma/(24(1+\sigma))$. This estimate has absolute constants for sufficiently large $X$ and $0<b\le1$.

## 5. Summing over neighbors and coefficients

On each dyadic range the sum over $M$ and the two kinds of divisor $H$ costs $O((X/R)\log X)$ choices, by the elementary mean bound for the divisor function. The ordinary cases therefore cost
$$
                O(B^2 X R^{-\delta}\log X).
$$
Summing over $O(\log X)$ ranges and the two neighbors is admissible if $b<\delta/4$. Exceptional $M$ from §3 cost $O(X\exp(-c_1Y))$ points per range with absolute $c_1>0$, by counting every $r$ there. The repeated-prime discard in §2 is harmless.

It remains to count neighbors having no prime factor above $Z=\exp W$. This can be done over all integers. Take $u=1-(\log L)/(4W)$. Rankin's bound gives
$$
 \#\{j\le X+1:\ p\mid j\Rightarrow p\le Z\}
 \le (X+1)^u\prod_{p\le Z}(1-p^{-u})^{-1}
 \le X\exp(-W/4+o(W)).
$$
Here the logarithm of the product is $O(L^{1/4}\log L)$ since $p^{1-u}\le L^{1/4}$ and the reciprocal-prime sum is $O(\log\log Z)$. This completes (1). The union indeed precedes the choice of the sequence, neighbor, divisor and exponent. No assumption about independence of rank and prime congruences enters the proof.

## Scope and comparisons

The [rank-independence result](../sieve/rank-independence.md) gives a different test depending on the prime alone once specified divisors are known in the rank. Here we count primes for which *any* twisted identity can survive across all divisors of either neighbor. The proof uses the rank only to turn this into a statement about actual returns. It provides no bound excluding the last exceptional prime of an individual sequence. A signed **untwisted** square at a non-return index has no independent character modulo the test prime, so this proof gives no analogous conclusion for it.

The argument combines the [moving twist](combined-lines.md#4-a-moving-old-prime) with [smooth periods](smooth-periods.md). Neither the older fixed-rank results nor a proof that infinitely many primes return at prescribed ranks is required. The analytic dependencies are the classical two-linear-form upper-bound sieve, the prime number theorem, the reciprocal-prime bound and Hoeffding's inequality. The asymptotic statements are written proofs.

## 6. What Lean verifies

[ReturnLift.lean](ReturnLift.lean) imports [LucasTwist](LucasTwist.lean). The theorem `exactLift` proves the valuation step in §1 from the integer recurrence alone. For every odd prime $q$ and coprime $P,Q$,
$$
 q\mid U_d\quad\Longrightarrow\quad
 U_{dq}=U_d q z\quad\text{for some }z\in\mathbb Z,\quad q\nmid z.
$$
There is no discriminant condition. The proof expands one order further than the previous linear approximation. Write $a=U_d$, $b=U_{d+1}$. The checked lemma `quadratic` produces $l,x,y,z$ with
$$
 U_{dk}=a l,\qquad U_{dk+1}=b^k+a^2x,\qquad
 lb=kb^k+ay,\qquad
 2lb^2=2kb^{k+1}-Pa k(k-1)b^k+a^2z.
$$
At $k=q$ the last two terms on the right are divisible by $q^2$, while $2b^{k+1}$ is a unit. This proves the exact lifting result.

For a return $n=Hq^e$ write $H=t\operatorname{rad}(s)$ with $s$ the list of distinct primes of $H$, and take $w=tq^{e-1}$. Given the rank law at $H$, `sampledLaw` yields
$$
                q\mid U_{wj}\quad\Longleftrightarrow\quad\operatorname{rad}(s)\mid j.
$$
Assume this sampled law, a complete nonrepeating support list $q::s$ of $n=wq\operatorname{rad}(s)>12$, $w>0$ and $U_{n/q}\ne0$. The theorem `returnOdd` proves odd valuation at $q$ of the product $A$ of absolute Lucas terms at all divisor corners $n/d$ with squarefree $d\mid n$. Only the corners $n/q,n$ contribute to that valuation, and their valuations differ by one. Combining this with the [one-twist criterion](single-twist.md) gives the checked equivalence
$$
               \texttt{HasWitness}(P,Q,n)\iff qA\text{ is not a square}
$$
in `returnCriterion`. This avoids introducing a signed cyclotomic polynomial in Lean. The relation between the product and the signed cyclotomic factor, Frobenius divisibility by $q\pm1$, the local tests and the asymptotic argument above remain on paper.

Rebuild using Lean 4.24.0 in this directory with the same temporary-object approach as the [existing script](verify_twist.sh).

~~~sh
set -e
export LEAN_PATH="$(mktemp -d)"
for m in LayerPrimitive LucasLift LucasDiscriminant LucasCube LucasRank LucasTwist ReturnLift
do
    lean -DwarningAsError=true -o "$LEAN_PATH/$m.olean" "$m.lean"
done
~~~
 The five axiom audits for `quadratic`, `exactLift`, `returnOdd`, `returnCriterion` and `sampledLaw` reported only standard Lean axioms.

## 7. Finite checks

Run `python3 -B check_return_next.py` with assertions enabled. The code lifts the ordinary Lucas recurrence modulo $\ell^8$ and strips factors of $\ell$ at the Möbius corners individually. Thus the periodicity comparison uses neither the derivative formula nor finite-field polynomial arithmetic. Among six sequences the checks included 56,202 unit evaluations, 44,781 inert cases, 6,954 cases requiring the derivative in §2, 31,250 comparisons with a different $r$ in the same class and 18,734 exponent comparisons. Direct integer evaluations agreed in 1,136 small cases. Separately 177 actual return factors (49 negative) had the asserted exact valuation, and none was a signed twist of a square. These examples test the algebra only.
