# Applying the sign row twice for nonreal roots

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion ratio of the characteristic roots $a,b$ of $X^2-PX+Q$. Thus $Q\ge2$. Use $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. A witness first divides $U$ at positive index $n$, avoids $P^2-4Q$ and occurs to odd order. Put
$$
 m=\operatorname{rad}(n),\qquad t=n/m,\qquad W=\tfrac12\log_2 Q.
$$
**Claim.** For any fixed $c>1/(4\log_2 Q)$ every sufficiently large $n$ with
$$
 t\ge c\varphi(m),\qquad PQ\text{ even or }3\mid t
$$
has a witness. This includes **every sufficiently large squareful index for even $PQ$** and all sufficiently large squareful multiples of three for any admissible pair. Squareful means every prime present occurs at least twice. The threshold may depend on $P,Q,c$. The [older large-repeat estimate](complex-pade.md) left a possible returning prime even on cubes. Our proof uses ratios, in which the returning valuations cancel.

![Two applications of the middle-third row at 23](frobenius-signs.svg)

The first application makes a quadratic character trivial at the real places. The second kills that character even when the ordinary class number is even. A difference along Frobenius then aligns the square roots at a chosen coefficient prime. We can take all those differences together.

## 1. Removing real signs

Suppose failures occur at arbitrarily large eligible indices. Their largest prime $q$ tends to infinity by [fixed-support finiteness](free-prime.md). Use the [real proof, §1](squareful-real.md#1-the-square-products) with the same definitions $k=m/q$, $L=\mathbb Q(\zeta_q)^+$, $d=(q-1)/2$, $G=(\mathbb Z/q)^\times/\{\pm1\}$, $K=L\mathbb Q(a)$ and $z=(b/a)^t$. The root field is disjoint from $L$ since it is imaginary quadratic. In particular
$$
 F_i(X)=\prod_{j\in\{i,-i\}}\prod_{\xi\text{ primitive of order }k}
 (1-\zeta_q^j\xi X),\qquad D_i=a^{2t\varphi(k)}F_i(z).
$$
The finite-place proof there applies unchanged for even $PQ$. For odd $P,Q$ with $3\mid t$, the ratio $x=b/a$ satisfies $x+x^{-1}=P^2/Q-2\equiv1\bmod2$, so $x^3\equiv1\bmod2$. Thus $z\equiv1\bmod2$ as in the even-$P$ calculation. Every ratio $D_i/D_j$ defines a quadratic character unramified at all finite places. Its real signs are unknown.

Write $h_j$ for the automorphism indexed by $j$ and let $u=1+\zeta_q+\zeta_q^{-1}$. Write $R=\sum_{h\in G}[h(u)<0]h$ in $\mathbb F_2[G]$. For any square class $v$ unramified at finite places, $Rv$ is totally positive. At embedding $i$ its sign bit is the sum of the sign bits of $ih(v)$ weighted by the signs of $h(u)$. This is zero by Hilbert reciprocity on $i(v),u$, since a unit pairs trivially with an unramified class at each finite place.

Now $Rv$ gives an ordinary class character. By [polarization](polarization.md) as used in the real proof, the **reversed** row kills ordinary classes modulo doubles. Duality therefore gives $R^2v=0$. Write $I$ for the even subsets in the group algebra, and $\mathcal W$ for the space of even subsets $S$ with $D_S=\prod_{i\in S}D_i$ square in $L$. Applying this argument to all ratios gives
$$
                          R^2 I\subseteq\mathcal W.
$$

## 2. Squaring the row cannot erase all the differences

Take
$$
       V=\prod_{\ell\mid Q}(1+h_\ell^{-2}) R^2 I .
$$
All products indexed by $\ell$ here use distinct prime divisors. We claim $\dim V\to\infty$. Fix a prime $s\nmid Q$ and set $B=s\operatorname{rad}(Q)$. Then
$$
          v=R^2\prod_{\ell\mid B}(1+h_\ell^{-2})\in V
$$
is the group-ring square of the row with coefficients $f_B(j/q)$, where
$$
 f_B(x)=\sum_{b\mid B} f(bx)\pmod2,\qquad f(x)=[1/3<\{x\}<2/3].
$$
Indeed $f$ gives the negative signs of $u$. The first jump of $f_B$ occurs at $1/(3B)$ since only $b=B$ jumps there. Squaring sends the coefficient at $h$ to $h^2$, adding collisions. If $d$ is odd this permutes positions. If $d$ is even it adds positions $j$ and $wj$ where $w^2=-1\bmod q$.

If the dimension stayed bounded along a subsequence, some fixed positive power of translation by $h_2^2$ would fix $v$ there, since $V$ is stable and has bounded cardinality. Thus for a fixed $A=2^j>1$ the function $g(x)=f_B(x)+f_B(Ax)$ would vanish on the grid in the odd case, or satisfy $g(i/q)=g(wi/q)$ at every nonzero residue in the even case. Yet $g$ jumps first at $1/(3AB)$ and has intervals of both values. In the even case the points $(i/q,wi/q)$ modulo one become equidistributed on the two-torus. For every fixed nonzero integer pair $(a',b')$ the complete exponential average vanishes eventually, since $q\mid a'+b'w$ would imply $q\mid (a')^2+(b')^2$. Weyl's criterion contradicts the claimed equality. This proves the dimension assertion.

## 3. No weight is lost at infinity

Apply [the finite sign calculation](squareful-real.md#2-a-space-where-the-finite-signs-agree) with $h_\ell^{-2}$ in place of $h_\ell$. This too fixes every place over $\ell$ since it belongs to the decomposition group. A subspace of codimension at most $\omega(Q)$ in $V$ has positive signs at every finite place with $|z|_v\ne1$. By the same variance calculation as in §3 there, it contains $S$ with $|S|/d=1/2+o(1)$. Thus $F_S$ has degree $D=(1/2+o(1))\varphi(m)$ divisible by four, and has a square root at $z$ matching the series at **both ends at every contributing place**. Indeed $|z|=1$ at every archimedean embedding.

The [averaged estimates in the real proof, §4](squareful-real.md#4-a-height-comparison-for-the-selected-product) apply to the identical polynomials here. At the neutral complex embeddings the supremum bound still applies, counting both members of each conjugate pair in the normalized product formula. The matching weight is two, so we may take any $\eta<1/2$ sufficiently close to $1/2$ there and pass to the limit. Since $h_2(z)=tW$ by coprimality and the equal root moduli,
$$
                    \limsup tW/D\le1/4.
$$
But $\liminf tW/D\ge2cW>1/4$. This contradiction proves the claim.

**Limits.** When $P,Q$ are odd and $3\nmid t$, the dyadic reference in §1 need not be a square. Dividing by it would change the square classes used for the series in §3. Also $t=1$ for squarefree indices, outside this asymptotic range.

[Lean](NarrowSigns.lean) checks the two row applications given sign pairing, ordinary duality and polarization, plus cancellation for a fixed local sign. The ordinary character map on positive classes can be extended linearly to all classes by a vector-space complement. Its equivariance is used only on the positive subspace. The local arithmetic, actual Frobenius sign defects and analytic estimates remain paper arguments. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, tests and writing.
