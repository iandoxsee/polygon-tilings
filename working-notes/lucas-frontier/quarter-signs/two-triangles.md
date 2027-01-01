# Two triangles whose real signs cancel

[Earlier triangle](../sieve/triangle.md) · [Square ratios](../sieve/cycle.md) · [Lean sign check](TwoTriangles.lean) · [Arithmetic checker](audit-two-triangles.py) · [Output](audit-two-triangles.txt)

**Proof draft for independent review.** The earlier triangle test uses one real sign mask. We use two triangles simultaneously. On certain embeddings neither triangle is known to be positive, but their signs are equal. Accounting for the cancellation excludes more primes in the shallow case at $+1$. The proof works with any splitting of two once the square ratios are supplied.

## 1. Claim and remaining scope

Take admissible coprime odd Lucas coefficients $P,Q$ with $Q\equiv5\bmod8$. Let $p\ge13$ be prime and put
$$
 K=\mathbb Q(\zeta_p)^+,\quad d=(p-1)/2,\quad
 \eta_j=\zeta_p^j+\zeta_p^{-j},\quad z=2-P^2/Q,\quad
 B_j=(z-\eta_j)/(1-\eta_j).
$$
Here $\zeta_p$ is a primitive complex $p$th root of unity. If
$$
 p\bmod252\in
 \{13,31,37,55,67,73,79,85,97,103,109,115,127,145,151,169,187,247\},
 \tag{1}
$$
the $B_j$ for $1\le j\le d$ **cannot all represent the same square class** in $K$.

Consequently there is a witness at $2p$ in these classes whenever the circular units have full dyadic digit rank as in [the earlier comparison](../sieve/plus.md). Indeed failure would give even valuations for each ratio, by the degree-one norm argument and cancellation at the unique place over $p$. Its dyadic digit vanishes since $B_j\equiv1\bmod4$. Full rank implies the ratios are squares by the prime-conductor circular-unit index formula. For a given application, any other proof of the square ratios at failure works equally well.

The [cycle restrictions](../sieve/cycle.md#5-the-coefficient-constraint-removes-five-more-residues) and [earlier triangle](../sieve/triangle.md) leave four possible residue classes modulo 144 for this coefficient row **in the inert, full-rank all-coefficient calculation**. Intersect them with the units modulo 5040 and remove $p\equiv31\bmod120$ by that earlier triangle. The counts below concern residue classes, with no claim about the frequency of primes passing the unit rank check.

| $p\bmod144$ | Classes modulo 5040 before (1) | After (1) |
|---|---:|---:|
| 7 | 18 | 6 |
| 43 | 24 | 8 |
| 55 | 18 | 12 |
| 91 | 24 | 16 |
| Total | 84 | 42 |

For instance $p=439$ is 7 modulo 144 and 79 modulo 120, so the earlier triangle gives no restriction. Its residue 187 modulo 252 now excludes common square class. This is a comparison of the uniform tests. Individual primes can also be covered by separate descent calculations.

## 2. Arithmetic and the two products

Assume common square class. Use [Cycle §5](../sieve/cycle.md#5-the-coefficient-constraint-removes-five-more-residues) in the case $s=-1$. It gives $Q>0$, $p\equiv1\bmod6$ and $Q B_i$ square for each $i$. Briefly, the ratios force all $B_i$ positive, since the traces straddle one and their extreme values rule out a common negative sign. This forces $|z|<2$. Away from $p$ all valuations of $Q B_i$ are even by separation of the trace factors. To see directly why the correction at $p$ vanishes, let $e$ be its parity and divide $Q B_1$ by $(-\pi)^e$, with $\pi=2-\eta_1$. The quotient has even valuations and is a square modulo four since $-\pi\equiv 2+\eta_1$ is congruent to a square. Its square class is Galois invariant by hypothesis and the sine square ratios. The quadratic extension obtained from it is abelian over $\mathbb Q$, since the kernel is central and the quotient cyclic. It is unramified over $K$ at finite places. The field fixed by inertia at $p$ is therefore unramified at every finite prime over $\mathbb Q$, hence trivial by Minkowski. The extension over $K$ must be trivial. Positivity gives $e=0$. Finally the square $Q B_1$ forces $\operatorname{Tr}(1+1/(1+\eta_1))=0$ modulo two, which gives $p\equiv1\bmod6$ as in Cycle.

Set $s_0=|P|$, take $s_1^2=Q B_1$, and set $s_2=\sigma s_1$, $s_4=\sigma^2 s_1$ where $\sigma$ doubles indices. Thus $s_j^2=Q B_j$ also at $j=0,2,4$. Define
$$
 V_i=\frac{(s_0+s_i)(s_i+s_4)(s_4+s_0)}8,\qquad i=1,2.
$$
Each has even valuations at odd places. Indeed differences of squares are
$$
 (Q-P^2)\frac{\eta_j-\eta_k}{(1-\eta_j)(1-\eta_k)}
$$
and so all have the same valuation at any fixed odd place. Here $P^2\ne Q$ by nontorsion, and trace differences involving zero also have valuation one above $p$ and zero elsewhere. If this common valuation is positive all three roots are units there, by coprimality and $p\nmid P$. The latter follows since $P^2-Q(2-\eta_1)$ would otherwise have valuation one over $p$. Now each sum has that common valuation precisely at a change of residue sign, and the number of changes around a triangle is even.

Use the real cyclotomic units $E_j=\zeta_p^{(1-j)/2}(1-\zeta_p^j)/(1-\zeta_p)$ with $j$ replaced throughout by $j+p$ when even. Take $W_1,W_2$ to be products of these units with respective lists
$$
 (2,3,6,7,9,14,18),\qquad (3,7,8,9,14,18,24).
$$
No listed index is divisible by $p$. At $t=l/p$ with $1\le l\le d$ the negative bit $w_i$ of $W_i$ is the sum of the listed floors $\lfloor jt\rfloor$ modulo two. The extra signs for even indices cancel because each list contains evenly many of them.

## 3. Simultaneous sign check

Put $h_j=\min(\{jt\},1-\{jt\})$, where braces denote fractional part. The sign of $V_i$ is the sign of the middle root in order of absolute values, since the largest dominates twice. The squares are an affine function with nonzero slope of $1/(1-\eta_j)$. The middle entry does not depend on the direction of the ordering. The entry for 0 is $-1$, between the two entries whenever $h_i,h_4$ straddle $1/6$. In this case $V_i$ is positive. If both distances exceed $1/6$ and $h_i<h_4$, the middle entry is that of $s_4$.

[TwoTriangles.lean](TwoTriangles.lean) checks that at every embedding one of the following holds.

* For each active mask $w_i=1$, the distances $h_i,h_4$ straddle $1/6$.
* Both masks are active, all three distances exceed $1/6$, and $h_4$ is largest.

Indeed on $n/504<t<(n+1)/504$ every floor is constant. The denominator 504 is divisible by all listed indices and coprime to $p$. At the midpoint use distances in units of $1/1008$. Their errors on the open cell are less than the respective indices, since folded distance is 1-Lipschitz. Lean checks all 252 cells with these error margins. On the second kind of cell the sign of $s_4$ occurs **twice**. Thus the real contribution cancels in the product of the two Hilbert reciprocity equations. This case occurs, for example, throughout $5/14<t<7/18$.

More generally, one may use any finite collection of triangles through $s_0$ with one mask for each. It suffices that every nonzero vertex be selected as the middle entry an even number of times among the active triangles at each embedding. These are linear conditions on the binary exponents in the masks. For fixed trace indices they can be constructed on rational intervals independently of $p$. This gives a way to search for simultaneous tests that need not hold for any of the constituent triangles alone.

## 4. Binary computation

Write $L(u)=(\sigma u-u^2)/(2u^2)\bmod2$ and use the total binary trace on $\mathcal O_K/2$. The odd contributions vanish by §2. The dyadic formula from [One unit](../sieve/one-unit.md#2-the-forced-zero) and §3 therefore give
$$
 0=\operatorname{Tr}\big(L(W_1)L(V_1)+L(W_2)L(V_2)\big).
$$

Put $x=\eta_1\bmod2$, $A_j=1/(1+\eta_j)$, $A=A_1$, $a_j=A_j+A_j^2$ and $H_j=(s_j-1)/2\bmod2$. These last residues exist because the squares reduce to 1. Then
$$
 H_0=\epsilon=(|P|-1)/2\bmod2,\quad H_1=H,\quad H^2+H=1+A,\quad
 H_2=H+1+A,\quad H_4=H+a_1 .
$$
For the directed edges $0\to i\to4\to0$, sum
$$
 H_j^2+(H_j+H_k)^2
       \left(\frac{\eta_k}{\eta_j+\eta_k}+a_j+a_k\right)
 \tag{2}
$$
to get $L(V_i)$. This is [the sum formula](../sieve/cycle.md#4-taking-the-digit-of-a-sum) with the terms $A_j+A_k$ and the common constant times $(H_j+H_k)^2$ dropped after cyclic summation. It works at index zero too since $A_0=1$ and $\eta_0=0$ in characteristic two. The averages of roots are units there because $(H_j+H_k)^2+H_j+H_k=A_j+A_k$ is everywhere nonzero. In each mask compute $L(E_j)=(\sum_{k=1}^{j-1}\eta_k)/\eta_j$ as in Cycle.

Encode polynomials over the binary field by hexadecimal integers with bit $i$ giving the coefficient of $x^i$. The total trace input is
$$
 U+K_1 H^2+G\epsilon,
\quad U=\frac{\mathtt{60a80a0}}{\mathtt{b970b97}},\quad
 K_1=\frac{\mathtt{20c4608}}{\mathtt{15551555}},\quad
 G=\frac{\mathtt{65d574c}}{\mathtt{15551555}} .
$$
For $g=\mathtt{dd8}/\mathtt{7f7f}$ one has $K_1=g^2+g$. Thus $\operatorname{Tr}(K_1H^2)=\operatorname{Tr}(g(1+A))$ by invariance under squaring. This eliminates the unknown root at all dyadic places at once. Write
$$
 T=U+g(1+A)=\mathtt{7f269b0}/\mathtt{b970b97}.
$$

## 5. Verification at every prime in the stated classes

For either proper fraction $N/M=T,G$ form $F_0=1,F_1=1+x,F_{j+1}=xF_j+F_{j-1}$ over the binary field. Then $F_d$ has the distinct traces $\eta_1,\ldots,\eta_d$ as roots by the geometric sum identity. The total trace of $N/M$ is the coefficient at degree $\deg M-1$ in
$$
 N F_d' F_d^{-1}\bmod M.
$$
This follows by decomposing $NF_d'/(MF_d)$ into proper fractions with denominators $M$ and $F_d$ and comparing the coefficient at infinity. Only the linear factors of $F_d$ contribute the individual trace values, with no need for $M$ to be squarefree.

The [checker](audit-two-triangles.py) proves return of the recurrence pair modulo $M^2$ after 4032 steps for each fraction. This retains the derivative modulo $M$. It verifies invertibility for every needed residue, and the traces descend to $p\bmod252$ for $p\equiv1\bmod6$, $7\nmid p$. They are zero for $G$ and precisely the indicator of (1) for $T$. Thus in (1) the required total trace is one, a contradiction.

The checker separately recomputes the sign cancellation on rational intervals and the two triangle digits directly from (2). [Lean](TwoTriangles.lean) checks the interval bounds and cancellation implication with the stated geometric interpretation supplied on paper. The global arithmetic, rational identities and periodic trace table have not been formalized in Lean. The main remaining limitations are the need for common square class, the coefficient restriction supplying the rational root, and the surviving residue classes. No new conclusion for the $Q\equiv7\bmod8$ row is claimed.

~~~sh
lean TwoTriangles.lean
python3 -B audit-two-triangles.py
~~~
