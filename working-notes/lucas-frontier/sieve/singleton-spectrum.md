# An exact count for the test at one singleton prime

**Proof draft.** In [the inverse-slope comparison](reflection-bound.md) let $q\ge5$ be a prime occurring once, $m=qM$ the odd squarefree radical, $M>1$, and $q\nmid s$. Restrict the argument of the symmetry to $t=Ma$ with $a\ne0\bmod q$. This is an especially useful restriction because the inverse-slope transformation is a translation in the coordinate $1/a$ and hence gives a connected path. The count must therefore be constant in $a$ as in [the singleton test](singleton-note.md#1-how-translation-counts-the-units).

Here is a way to decide exactly when this one test can fail to distinguish positions. It permits arbitrarily many other primes and also allows them to exceed $q$. Let $o(x)$ be the order of $x\bmod q$ up to sign, that is, the least $j\ge1$ with $x^j=\pm1\bmod q$. Put
$$
 w(x)=
 \begin{cases}
  1/o(x)&\text{if }o(x)\text{ is a power of two, including one},\\
  0&\text{otherwise},
 \end{cases}
 \quad
 W_E=\sum_{p\mid M,\ p\text{ prime}}w(p),\qquad W_M=W_E+w(2).
$$

Write $h=(q-1)/2=2^b e$ with $e$ odd. Use the polynomial $G$ of [the signature test](sparse-steps.md#2-the-period-from-a-single-prime) and reduce the cyclotomic polynomial $\Phi_e$ modulo two.

**Claim.** If $\Phi_e\nmid G$, then on this fiber the count for (E) is constant exactly when $W_E\ge1$, and the count for (M) is constant exactly when $W_M\ge1$. Both sufficient conditions for constancy hold without the polynomial hypothesis. The hypothesis holds for every $5\le q\le104976$ prime by a check below.

For example if $q$ is the largest odd prime and $q\equiv3\bmod4$, neither count can be constant under the polynomial hypothesis. Every nonidentity element up to sign then has odd order, and neither 2 nor any smaller odd prime represents the identity. This excludes both symmetries **once the corresponding cutoff and signed-square hypotheses have been obtained**. It does not prove that those hypotheses always hold.

At $q=17$ and $M=3\cdot5\cdot7\cdot13$ the weights give $W_E=7/8$ and $W_M=9/8$. The [quarter test](full-quarter.md#2-test-just-one-singleton-even-without-dominance) is constant even though all eight classes of divisor steps occur with odd multiplicity. Appending 11 also makes the half test constant. These are examples of loss of information on the restricted fiber. No Lucas failure is asserted.

![Order contributions at 17 cross the threshold when 2 is added.](singleton-spectrum.svg)

## 1. The shift polynomial

Choose a positive odd primitive root $g\bmod q$. For each multiplier $x$ choose $j(x)\ge0$ with $g^{j(x)}=x\bmod q$. Write $H(x)=[2(x\bmod q)>q]$. The half count on this fiber is
$$
 \sum_{d\mid M}H(da)
$$
by the divisor formula. The quarter count adds the same expression at $a/2$. Constancy is unaffected by a change of variable $a\mapsto2a$, so for that count we may instead add the expression at $2a$.

Write $a=g^i/2$ with division in the field. The word $Z_i=H(g^i/2)$ is the parity of the least positive representative $y_i$ of $g^i$. It satisfies $Z_{i+h}=1+Z_i$. Its first difference is
$$
 Z_i+Z_{i+1}=\lfloor g y_i/q\rfloor\bmod2,
$$
since $g,q$ are odd. On either list of multipliers $\mathcal L$, consisting of the prime divisors of $M$ with 2 added for (M), use
$$
 R(T)=\prod_{x\in\mathcal L}(1+T^{j(x)}).
$$
Acting on $Z$ by forward shift this gives the relevant count. The count is constant exactly when its first difference vanishes. This first difference is $h$-periodic. Thus the exact criterion, valid without any hypothesis, is
$$
 R(T)\,B_g(T^{-1})=0\bmod T^h-1,\qquad
 B_g(T)=\sum_{i=0}^{h-1}\lfloor g y_i/q\rfloor T^i .
$$
Indeed encoding a sequence with reversed exponents makes the forward shift multiplication by $T$. Here $G=\gcd(B_g,T^h-1)$.

## 2. The component of exact odd order

Work over an algebraic closure of the binary field. Each root of $T^h-1$ has multiplicity $2^b$. At every primitive $e$th root a factor $1+T^j$ vanishes precisely when $e\mid j$, equivalent to $o(g^j)$ a power of two. In that case its multiplicity truncated at $2^b$ is $2^b/o(g^j)$, by extracting the power of two in $j$. The case $j=0$ denotes the zero polynomial and contributes the full $2^b$. These multiplicities are at least as large at every root of order dividing $e$.

Consequently weight at least one makes $R$ itself zero in the cyclic ring. Conversely, if $\Phi_e\nmid G$ there is a primitive $e$th root at which $B_g(T^{-1})$ is nonzero, since inversion permutes the primitive roots and $\Phi_e$ is separable in characteristic two. At this root weight less than one gives multiplicity strictly less than $2^b$. This proves the claim. In particular the hypothesis is automatic when $e=1$ by $B_g(1)=1$.

## 3. Compressing a long list without a signature computation

There is also a criterion depending on the orders alone, with no hypothesis on $G$. Use either multiplier list $\mathcal L$ and suppose its weight $W$ is less than one. Put $N=2^b W$, an integer. Choose a set $D$ of odd primes dividing $e$ such that every $o(x)$ on the list which is not a power of two has some divisor in $D$. Write
$$
 J=2^{|D|+\operatorname{wt}_2(N)},
$$
where $\operatorname{wt}_2$ counts ones in the binary expansion. **The count cannot be constant if**
$$
 q>(4J-3)^{J/2}. \tag{3}
$$
For example, if one odd prime divides all the orders on the list then $N=0,J=2$ and every $q>5$ works. Two odd primes covering the list give $J=4$, sufficient for $q>169$. These tests do not limit the number of index primes.

To prove this, suppose the count is constant. Replace $R$ in the cyclic ring by
$$
 R_0=(1+T^e)^N\prod_{\ell\in D}(1+T^{h/\ell}).
$$
We still have $R_0 B_g(T^{-1})=0$. Indeed at an $e$th root where some displayed product factor vanishes, its multiplicity is at least $2^b$. At any other such root $\zeta$, each original multiplier whose order has an odd divisor in $D$ contributes no zero. If $\zeta^{j(x)}=1$, its character on the cyclic group of order $h$ would be trivial on the subgroup of order $\ell\mid o(x)$ and we would have $\zeta^{h/\ell}=1$. The remaining multipliers, of power-of-two order, contribute total multiplicity $N$, exactly that of $(1+T^e)^N$.

At a primitive $e$th root the multiplicity of $R_0$ is exactly $N<2^b$. Thus its reduced coefficient list is nonempty. The list has even length by evaluation at one, since $\mathcal L$ is nonempty. It has at most $J$ terms, by repeated squaring in the first factor. Now $A_q(g^i/2)=H(g^i/2)+H(g^i)$ for the middle-half indicator $A_q$ of the [quarter relation](full-quarter.md#2-test-just-one-singleton-even-without-dominance). It is a sum of consecutive shifts of the first difference of $Z$, by telescoping from $i$ to $i+j(2)$. Thus $R_0$ annihilates this quarter word as well. Its surviving terms give distinct steps modulo sign since we reduced modulo $T^h-1$. The reciprocal-denominator argument of the linked proof applies to any such set of steps, contradicting (3).

The same method even verifies the polynomial hypothesis itself if (3) holds with $J=2^{b+\omega(e)}$. Take $N=2^b-1$ and all primes of $e$ for $D$. If $\Phi_e\mid G$, then $R_0 B_g(T^{-1})$ vanishes also in this case. At each primitive root the signature supplies the one missing zero. Every nonprimitive root vanishes on a prime-order subgroup and hence gets the full multiplicity from the product. The same contradiction applies. For $e=1$ we already proved the hypothesis directly.

## 4. Checking the hypothesis

For $251<q\le104976$ the [published calculation](sparse-steps.md#3-testing-nine-disjoint-sets-of-rows) gives $\deg G\le15$. Thus only $\varphi(e)\le15$ needs a new check. For odd $e$, $\varphi(e)\ge\sqrt e$ by multiplication of the prime-power inequalities, so one need only check $e\le225$ in this range. The [cross-check](audit_singleton_spectrum.py) computes $G$ directly at all smaller primes from five onwards and the remaining cases above 251. All 74 checks pass. It also checks the two counts directly on every nonempty subset of smaller odd primes through $q=41$, covering 4,083 supports.

~~~sh
python3 -B audit_sparse_steps.py
python3 -B audit_singleton_spectrum.py
~~~

The computation does not show $\Phi_e\nmid G$ for all primes. The proof is on paper, with no claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
