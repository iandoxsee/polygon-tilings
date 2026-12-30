# When the two interval steps have the same orbit

**Proof draft.** In the [small rotation argument](small-rotation.md), steps 1 and $p$ can fall in the same orbit modulo sign. At order three the resulting ambiguity has a very short description. The two interval lengths have to be equal or differ by at most four. In the latter case even their sum lies in a short list. We use the smaller prime to settle some of these collisions for every exponent pattern.

Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$, and put $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ first dividing $U$ at the specified positive index and occurring there to odd order. Take odd primes $p<q$, $q>104976$, and write $e$ for the odd part of $q-1$. Suppose
$$
 3\mid e,\qquad 2^j\equiv-1\bmod(e/3)\ \text{for some }j\ge0,\qquad
 p^6\equiv1\bmod q .
$$
Modulus one is allowed. Choose $\epsilon=\pm1$ with $q\mid p^2+\epsilon p+1$, possible since $p\ne\pm1\bmod q$. In particular $p>300$.

**Claim.** Suppose also that $q\not\equiv\pm1\bmod p$ and either

* some power of two is $-1$ modulo the odd part of $p-1$, or
* $(p-1)/t_p\ge64$, with $t_p$ the [signature period](sparse-steps.md#2-the-period-from-a-single-prime) at $p$.

Then there is a witness at $2^c p^a q^b$ for every $a,b\ge1$ and $c\ge0$. An example is $p=105143$, $q=1078657$. The reduction in §2 needs **neither** additional assumption. The case $q=p^2+\epsilon p+1$ in particular is outside the claim.

![A pair of parallel strings and the four strings that can meet them.](cubic-collision.svg)

## 1. Two projections and a common cutoff

Use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots and the previously treated squarefree and stride-two cases as in [the even-conductor proof](full-quarter.md#1-what-is-visible-at-conductor-four). In the remaining nonreal cases suppose a witness missing. Put $m=pq$. We use a single integer $K$ between 0 and $(m-1)/2$.

* For $c=0,1$ take the [folded prefix](mixed_rigidity.md#1-a-mask-with-two-intervals) modulo $m$.
* For $c\ge2$ take $K=z$ in [the complement calculation](sampled-quarter.md#1-the-same-test-at-the-odd-radical). Its change of variable $j=m-2y$ works simultaneously at both prime coordinates, and rescales the projections by a unit.

Write $h=(q-1)/2$, $D=\min(K\bmod q,q-1-(K\bmod q))$ and $L=\lfloor K/p\rfloor$. Use $f_j$ for the indicator of the first $j$ opposite pairs $\pm1,\ldots,\pm j$, with the prime modulus understood. Let $E$ denote the parity of the possible old valuation over $q$. The projected signs at $q$ up to rescaling are
$$
 F(x)=f_D(x)+f_L(x/p).
$$
Let $H$ be the subgroup of order three modulo $q$. By [the orbit argument](small-rotation.md#1-the-orbit-equation) for $c\le1$ and [the conductor-four version](full-quarter.md#1-what-is-visible-at-conductor-four) otherwise,
$$
 \sum_{w\in H} F(x/w)=E \qquad(x\ne0). \tag{1}
$$
Indeed the sum is constant by projection to the full unit group modulo $H$ before identifying opposite signs. The lower sine-unit test makes $F+E$ orthogonal to all translates of an odd-weight signature. Summing over the three rotations gives the stated constant. Neither argument uses distinctness of the rotated steps at this stage.

Once $E=0$, we will use two more facts.

1. The multiplicative autocorrelation of $F$ on opposite pairs vanishes modulo two at every multiplier. Indeed take the norm of the Lucas factor to the real field of conductor $q$. It is one modulo four by the same trace calculation used in the lower test. All its odd valuations are even. Pairing with each conjugate gives the assertion by Hilbert reciprocity, as in [the conductor-$q$ pairing](quarter-turn.md#1-a-pairing-at-conductor-q).
2. Under either additional sign condition at $p$, writing $t=K\bmod p$ and $J=\lfloor K/q\rfloor$, one has
$$
 f_{\min(t,p-1-t)}(x)+f_J(x/q)=0 \qquad(x\ne0\bmod p). \tag{2}
$$
Indeed the lower sign comparison at $p$ now has no exceptional odd valuation. Under the first condition interchange the coordinates in [the quadratic extension](sign-extension.md#3-how-the-two-signs-are-recovered) or the conductor-four argument. The only need to fix the $q$-place was its possible odd valuation, now excluded. The second condition uses [the sparse difference argument](sparse-steps.md#2-the-period-from-a-single-prime), which requires only the two intervals and the orthogonality at $p$. In either case the odd-weight signature forces the constant to be zero.

## 2. A cubic orbit lemma

In (1) we have $p\in\pm H$, so we can replace $f_L(x/p)$ by $f_L(x)$ inside the orbit sum. We prove that one of the following holds.

* The unrotated sum $f_D+f_L$ is constant, so $D=L$ or $\{D,L\}=\{0,h\}$.
* $E=0$, $|D-L|\in\{2,4\}$ and for some $\gamma\in\{1,3\}$,
$$
 \gamma(D+L+1)\equiv\pm(2p+\epsilon)\pmod q. \tag{3}
$$

Let $z=\epsilon p\bmod q$, a primitive cube root. With $[v]=X^v+X^{-v}$, Fourier summation against $X^{2x}$ in characteristic two gives
$$
 \sum_{i=0}^2
 \frac{[z^i U]+[z^i V]}{[z^i A]}=E,
 \qquad A=1,\quad U=2D+1,\quad V=2L+1
$$
on all nonidentity $q$th roots. Both centers were added, cancelling. Clear the three denominators and use [the lattice lift](small-rotation.md#2-separating-the-rotations) with formal symbols $A,U,V$ over $\mathbb Z[\zeta_3]$. To check its size requirement here, each monomial exponent uses at most three signed cube roots in the $A$ coordinate, of total magnitude at most two, and at most one unit in the other two coordinates together. Each difference row has length at most $2\sqrt5$ in both embeddings. Thus any nonzero minor has norm at most $20^3<q$. The cleared identity also holds at 1, so all evaluated exponents can be paired and cancelled. Quotienting by the row span over $\mathbb Q(\zeta_3)$ preserves evaluation by the minor bound and Cramer's rule. We now work in the Laurent ring of the resulting image lattice with $z$ denoting the formal cube root.

The denominators lie on three distinct rational lines, so each quotient is Laurent by coprimality across lines. If $U,V$ both lie on the line of $A$, each quotient is supported on its own line and therefore constant. Specializing the first quotient alone and using Fourier inversion off zero gives the first alternative.

Otherwise suppose $U$ is off that line. In each coset modulo the primitive lattice line, a single numerator monomial cannot be divisible by the denominator. Thus $V$ lies in the same coset as $U$ up to sign. Choose that sign. The two monomials in this coset are divisible as a sum by $[A]$, so $U-V=2kA$ for some integer $k$. Indeed in a primitive line coordinate with $A$ of length $b$, divisibility of $1+X^a$ by $1+X^{2b}$ requires $2b\mid a$. If $k=0$ the first alternative applies. Swapping if needed let $k>0$, and put $C=U-kA=V+kA$.

The first quotient now has exactly the monomials with exponents
$$
 \pm C+i A,\qquad i=1-k,3-k,\ldots,k-1.
$$
These are two disjoint parallel strings, neither containing zero. Thus $E=0$. Every point of the first string must meet one of the four strings rotated by $z,z^2$. Each such string meets it at most once by nonparallelism, so $k\le4$.

For every $i$ there is another offset $j$ with
$$
 C+i A=\pm z^a(C+j A),\qquad a=1\ \text{or}\ 2.
$$
This forces $C$ to be a scalar multiple of $A$ over $\mathbb Q(\zeta_3)$. Write $C=wA$ and view $w$ in the complex numbers. We have $i\ne j$ since $C$ is off the rational line. Comparing lengths gives $i+j=-2\Re w$. The offsets therefore admit reflection about a common center. Since their extrema are opposite the center must be zero, so every partner is $-i$ and $k$ is even. Using $i=1$ gives
$$
 w+1=\pm z^a(w-1),
 \qquad w\in\{\pm(2z+1),\ \pm(2z+1)/3\}
$$
by $z^2+z+1=0$.

On reduction, if the signs of the original $U,V$ agree we have $|D-L|=k$ and (3). If opposite, $D+L+1\equiv\pm k\bmod q$. Then $|D-L|\le k$ since $1\le D+L+1\le q$ and both lengths are at most $h$. But in this case $w$ reduces to $\pm(D-L)$ and $(\gamma w)^2=-3\bmod q$, impossible since $9k^2+3<q$. This proves the alternatives.

If the two lengths are $0,h$ in some order, (1) forces $E=1$. The return order then requires $p\mid q\pm1$, so $p\le(q+1)/2$. For $L=h$ we have $K=ph+t$ with $0\le t\le(p-1)/2$, so $K\bmod q=(q-p)/2+t$ precludes $D=0$. For $L=0,D=h$ one would have $K=h<p$, requiring $p=(q+1)/2$. This would give $q=2p-1$, inconsistent with $q\mid p^2+\epsilon p+1$ since then $q\mid5+2\epsilon$. Thus in all cases $E=0$ and $|D-L|\le4$.

## 3. What the smaller prime now forces

Use (2) and $q\not\equiv\pm1\bmod p$. Comparing cardinalities and then sums of squares shows that the common interval length in (2) is zero or $(p-1)/2$, as in [the two-interval calculation](mixed_rigidity.md#3-only-three-cutoffs-remain).

If $J=(p-1)/2$, then $K\ge q(p-1)/2$, so $L\ge q(p-1)/(2p)-1$. Moreover $K-Jq\le(q-1)/2$. We must rule out a possible noncentral $K$ here. Write $K=Jq+r$ with $0\le r\le h$, so $D=r$. Equation (2) gives $K\bmod p=(p-1)/2$. Consequently for $u=(pq-1)/2-K$ we have $p\mid u$, $D=h-u$ and $L=h-u/p$. Since $|D-L|\le4$ we have $u=0$.

Otherwise $J=0$, so $K=pL+t<q$ and $t$ is either 0 or $p-1$. If $D=K$, then $D-L=(p-1)L+t\le4$ forces $K=0$. We are left with $D=q-1-K$. Put $\delta=D-L$, $a_0=t/(p-1)\in\{0,1\}$, and $k_0=(p^2+\epsilon p+1)/q$. Thus
$$
 q=(p+1)L+t+1+\delta,\qquad 1\le k_0<p ,
$$
the strict bound using $q\ge p+2$.

If $\delta=0$, reduction modulo $p+1$ gives $(-1)^{a_0}k_0\equiv2-\epsilon$. For $a_0=1$ this would require $k_0=p$ or $p-2$. The latter cannot divide $p^2+\epsilon p+1$ since $p-2>7$. For $a_0=0$ we have $k_0=1$ or 3. The former gives $q\equiv1\bmod p$. Thus $k_0=3$, $\epsilon=-1$ and $D=L=(p-2)/3$.

If $\delta\ne0$ put $C_0=D+L+1\le2q/p+5$. First $q>3p$, since otherwise $C_0\le11$ and (3) forces $q\mid\gamma^2 C_0^2+3$, impossible. Consequently $\gamma C_0+2p+\epsilon<q$ by $p>300$. Thus (3) is the integer equality $\gamma C_0=2p+\epsilon$. Substitution gives
$$
 2(\gamma-k_0)q=(p-1)\big(2-\epsilon-\gamma(\delta+1-2a_0)\big).
$$
The parenthesis has absolute value less than $q$ and must be zero. Hence $k_0=\gamma$, which again cannot be one, so $\gamma=3$, $\epsilon=-1$, $\delta=2$ and $a_0=1$.

## 4. Two short correlations

In both outstanding cases let $v=(p-2)/3$, an odd integer. We have $p=3v+2$, $q=pv+v+1$, $p^2\equiv p-1\bmod q$. Write $I_j$ for the first $j$ opposite pairs modulo $q$.

* For $D=L=v$ the sets $I_v,pI_v,p^2I_v$ are pairwise disjoint. Indeed $p$ and $p-1$ take the integers $1,\ldots,v$ strictly between $v$ and $q-v$, and the remaining comparison follows by scaling. Thus $F$ and its $p$-translate overlap in exactly $v$ classes, odd.
* For $D=v+1$, $L=v-1$ the sets $I_D$ and $pI_L$ are disjoint and neither meets the double of the other. We have $2D<p$ and $q-pL=p+v+1$. For the other comparison all $2pi$, $1\le i\le L$, are more than $D$ from $0,2q$, and also from $q=pv+v+1$ since $v$ is odd and $p-v-1>D$. Consequently the overlap with the double of $F$ has size $\lfloor D/2\rfloor+\lfloor L/2\rfloor=v$, again odd.

These contradict §1. Only $K=0$ or $(pq-1)/2$ remains. For $c\le1$ use [the final two-prime argument](mixed_rigidity.md#4-testing-a-repeated-prime) with $E=0$ and those cutoffs. For $c\ge2$ use [the transposed quarter and final inverse-slope test](sampled-quarter.md#4-returning-to-the-sampled-sequence). This proves the claim.

[Reproducible checks](audit_cubic_collision.py) illustrate the orbit restriction and the final comparisons. The argument uses the linked arithmetic drafts. It is not verified end to end in Lean and no priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
