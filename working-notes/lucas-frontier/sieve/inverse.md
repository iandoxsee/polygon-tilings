# A power saving in the necessary signature bound

**Proof draft for review.** Use the notation of [the old-prime sign equation](windows.md), with $q$ an odd prime, $m=q^j$, $j\ge2$, $M=m/q$ and $a$ squarefree, $3\le a\le\sqrt{q+1}$. As in [the preceding argument](two-routes.md#2-how-many-sign-patterns-would-have-to-be-missing), first reduce the cutoff modulo $am$ and fold by reflection. Let $B_m$ count signed positions $|z|\le K$, $(z,a)=1$, in each unit class modulo $m$, modulo two, with $0\le K<am/2$. If
$$
 \sum_{y\in G_m} B_m(y)S_r(xy)=\lambda_q(r)
$$
for every unit $x$ and every positive odd $r$ prime to $q$, then for each $0<\epsilon<1/7$ the new signature deficiency satisfies
$$
 D_j\gg_\epsilon q(q/a)^{1/7-\epsilon}\gg q^{1+1/14-\epsilon/2}.
$$
Here $D_j$ is the increase from $q^{j-1}$ to $q^j$ in the codimension of the binary span of the unit signs, defined precisely in [§4 of the prime-power test](windows.md#4-what-would-have-to-go-wrong-at-every-higher-power). The assertion is asymptotic and uniform in $j,a,K$. It strengthens the necessary lower bound in [the repeated-word argument](two-routes.md). It does not give an upper bound on the actual deficiency, which would be needed to conclude by this route.

**Idea.** Index both rows and columns of the frequency matrix by inverses. This allows short expressions for all entries, even when the fibers carry different words. The resulting determinant has a unique leading term except when the cutoff lies near a rational fraction of the period. Near such a fraction, each pair of prime labels supplies poles invisible to minors omitting those labels.

![Products of disjoint prime labels identify a unique entry in the matrix](inverse.svg)

## 1. Stay away from the two ends

For all sufficiently large $q$ some odd nonsquare $r\le q^{7/20}$ exists. To see this put $x=q^{11/20}$. The Pólya–Vinogradov inequality, applied to the Legendre symbol and then subtracting even terms, gives $(1/4+o(1))x$ odd nonsquares up to $x$. If no such $r$ exists, each odd nonsquare up to $x$ has a prime factor exceeding $q^{7/20}$. But the number of odd multiples of these primes up to $x$ is at most
$$
 \sum_{q^{7/20}<p\le x}\left(\frac x{2p}+1\right)
 =\left(\frac12\log(11/7)+o(1)\right)x
$$
by Mertens' theorem for the sum of prime reciprocals and $\pi(x)=o(x)$. The constant is less than $1/4$.

Consequently
$$
 K/M\ge q^{13/20},\qquad (am/2-K)/M\ge q^{13/20}/2. \tag{1}
$$
Otherwise the support lies, after multiplication by $1$ or $2$ respectively, among classes having representatives of absolute value less than $m/r$. For the second assertion use the complementary positions $K<z<am-K$, giving the same vector since a full period contributes $\varphi(a)$ in each class, even. All signs there vanish, contrary to the nonsquare bit.

## 2. Use inverse labels

Work over the algebraic closure of $\mathbb F_2$. Write $\omega$ for a nonidentity $q$th root of unity. For $1\le u,v\le T$ with $T^2<q$ take column $B_m(u^{-1}\cdot)+\mathbf1$ and row
$$
 f\longmapsto\sum_{t\bmod q} f\big(v^{-1}(1+tM)\big)\,\omega^t,
$$
using inverses modulo $m$. The columns belong to $C_m^\perp$ by the sign law. Multiplication by $1+M$ shifts $t$ by one, so the rows at each frequency see just that eigenspace and kill constants. The sum of the ranks over $\omega$ is at most $D_j$ by [the new-part decomposition](windows.md#4-what-would-have-to-go-wrong-at-every-higher-power). The entry depends only on $n=uv$ and is
$$
 F_n(\omega)=\sum_{\substack{|z|\le K,\ (z,a)=1\\ n z\equiv1\pmod M}}
 \omega^{(nz-1)/M}.
$$
Indeed $nz\equiv1+tM\pmod m$ singles out one value of $t$ whenever $nz\equiv1\pmod M$.

Choose $1\le d\le H<q$ and an integer $b$ by Dirichlet approximation with
$$
 L=|dK/M-bq|\le q/H,\qquad A=ad.
$$
For $H>2$ we have $0\le 2b\le A$ since $0\le dK/m<A/2$ and $|dK/m-b|<1/2$. In the formal Laurent polynomial $(1+X^{An})F_n(X^d)$, consecutive terms separated by $aM$ in $z$ cancel. The two surviving blocks have $z$ in $[-K,-K+aM)$ and $(K,K+aM]$. Indeed $2K>aM$ by (1). Let $P_n^-,P_n^+$ denote their Laurent polynomials, retaining $(z,a)=1$. Define
$$
 R_n(X)=\frac{X^{bnq}P_n^-(X)+X^{-bnq}P_n^+(X)}{1+X^{An}}.
$$
Then $R_n(\omega)=F_n(\omega^d)$, and $\omega\mapsto\omega^d$ permutes the nonidentity roots. Each shifted block has exponents within $2An$ of its center $\pm n(dK/M-bq)$, since each exponent before shifting is $d(nz-1)/M$. Each block is nonempty, as its $a$ candidate values of $z$ run through all residues modulo $a$.

For an $s$-rowed minor of $(R_{uv})$, multiplying by all $s^2$ denominators gives a Laurent polynomial of exponent width at most
$$
 W(s)=2s(L+2A)T^2+s^2 AT^2. \tag{2}
$$
This bound counts only $s$ numerators in each permutation product. If the minor is nonzero as a rational function then
$$
 D_j\ge s(q-1)-W(s). \tag{3}
$$
Indeed the rank loss of the chosen submatrix at a nonidentity root is at most the order of vanishing there of the cleared determinant. All denominators are nonzero there. By constant row operations make as many rows vanish at the root as the rank loss, and factor the corresponding linear polynomial from each such row. Now sum over the $q-1$ roots.

## 3. Find a large nonzero minor

Take a small fixed $0<\eta<1/50$ and set
$$
 s=\lfloor(q/a)^{1/7-\eta}\rfloor,\quad
 H=\lfloor\sqrt{q/a}\,s^{-3/2}\rfloor .
$$
Thus $L\le q/H\ll\sqrt{aq}\,s^{3/2}$ and $A\le aH\le\sqrt{aq}\,s^{-3/2}$. We will use two different sizes $T$ of the label set.

**Separated blocks.** Suppose $L>12As^2$. Take $T=s$ and row and column labels $1,2,\ldots,s$. The degree at infinity of $R_n$ is $nL+O(An)$ with absolute implied constant at most 3, as the two blocks are disjoint. In the determinant, correcting a single inversion increases the sum of degrees strictly. The main term gains at least $L$ and the errors cost at most $12As^2$. Thus the identity product uniquely maximizes degree, and the determinant is nonzero. Now $W(s)\ll\sqrt{aq}\,s^{9/2}=o(sq)$.

**Nearby rational cutoffs.** Suppose $L\le 12As^2$. Then $A\nmid 2b$. Indeed $b=0$ or $2b=A$ would imply that one of the quantities in (1) is at most $12a s^2\ll q^{9/14}=o(q^{13/20})$.

Take $T=\lfloor s^{3/2+\eta}\rfloor$, so $T^2<q$ and
$$
 W(s)\ll As^3T^2\ll\sqrt{aq}\,s^{9/2+2\eta}=o(sq),
$$
since $(1/7-\eta)(7/2+2\eta)<1/2$. Split the primes in $(T/2,T]$ into two disjoint sets of approximately equal size, for rows and columns respectively. For each product $n=uv$ of one row and one column label, only the $(u,v)$ entry can have a pole at a primitive root $\xi$ of order $A_{\rm odd}n$, where $A_{\rm odd}$ is the odd part of $A$. Indeed $n\mid u'v'$ is necessary there, even when the labels divide $A$. This determines the row and column uniquely.

The pole at this entry has order at least $2^{v_2(A)}/2$. To see this, the denominator vanishes to order $2^{v_2(A)}$. Modulo this denominator the two unshifted blocks coincide. Each has nonzero value at $\xi$ because the $a$ consecutive candidates form a progression of step $M$, and the corresponding monomial ratio $\xi^{dn}$ is a primitive root of order $a_{\rm odd}$. Up to a nonzero scalar, summing over allowed $z$ gives the sum over the units modulo $a_{\rm odd}$, equal to $\mu(a_{\rm odd})=1$ in characteristic two. Indeed $M$ is invertible modulo $a$, and for even squarefree $a$ each odd-part residue has exactly one odd lift. Thus the numerator modulo the denominator is a local unit times $1+X^{2bnq}$. This latter factor either is nonzero at $\xi$ or vanishes to order $2^{v_2(2b)}<2^{v_2(A)}$, since in the latter case $A_{\rm odd}\mid 2b$ and $A\nmid2b$. This proves the pole estimate.

If the rational rank were $t<s$, take a nonzero maximal minor of order $t$. For each pair $(u,v)$ whose row and column are absent, adjoin them. The enlarged determinant vanishes identically. Expanding it shows the maximal minor must cancel every pole just found for $n=uv$, with multiplicity, since all other terms are regular there. The cleared minor therefore has at least
$$
 \sum_{u,v\ \text{unused}}2^{v_2(A)-1}\varphi(A_{\rm odd}uv)
 \gg \frac{AT^4}{(\log q)^3}
$$
zeros counted with multiplicity. Here the prime number theorem gives $\gg T/\log T$ unused labels of each kind, the orders for distinct pairs are different, and $\varphi(n)\ge n/(1+\log_2 n)$ for $n=A_{\rm odd}uv<q^2$ follows by bounding the $i$th distinct prime below by $i+1$. But (2) gives $W(t)\ll As^3T^2=o(AT^4/(\log q)^3)$, a contradiction.

Both cases give a nonzero minor of order $s$. The conclusion follows from (3) by taking $\eta$ sufficiently small relative to $\epsilon$.

## 4. A prime-level consequence of inverse labels

At $m=q$ the same endpoint compression gives a simpler unconditional test. Assume the [old-prime sign equation](windows.md#1-what-a-missing-witness-would-imply) at $q$ with $q>100000$ and the same squarefree $3\le a\le\sqrt{q+1}$. Let $I$ be any nonempty set of positive integers satisfying
$$
 4\sqrt{aq}\sum_{i\in I} i<q-1.
$$
Then the indicator of the **inverses** of its elements modulo $q$, taken up to sign, cannot belong to $C_q$. In particular the deficiency $\dim C_q^\perp$ is $\gg(q/a)^{1/4}$ under failure. Neither odd cardinality nor any primality conditions on the labels are needed.

Indeed, membership in $C_q$ would give $\sum_{i\in I} B_q(y/i)=|I|\bmod2$ for every unit $y$, by translation and the sign equation. Extend $B_q$ by zero at the origin and put $F(X)=\sum_{|z|\le K,\,(z,a)=1}X^z$ for the folded cutoff $K$. This is the additive transform of the extended vector on $q$th roots of unity in characteristic two. Terms at the origin pair by negation. Thus at every nonidentity root $\omega$,
$$
 \sum_{i\in I} F(\omega^i)= |I|\bmod2.
$$
Moreover $F$ is nonconstant on those roots. Otherwise the vector would be constant away from zero by polynomial interpolation modulo $X^q-1$. The zero vector contradicts a nonsquare test. The constant one vector contradicts [the periodicity argument](windows.md#2-a-cutoff-has-few-changes-of-formula), since there is an unbroken interval of at least $a$ positions and an odd number of positions in the progression tested there.

Take $H=\lfloor\sqrt{q/a}\rfloor$ and use the circular gaps between $0,K,\ldots,HK\bmod q$ to choose $1\le d\le H$ with $dK$ within $q/(H+1)$ of a multiple of $q$. In $(1+X^{ad})F(X^d)$ the surviving positions lie within $a$ of $K$ or $-K$ before dilation, by taking the difference of two intervals translated by $a$. This remains true when the intervals are disjoint. Reducing the exponents modulo $q$ gives a Laurent polynomial $P$ with exponents of absolute value at most $q/(H+1)+ad\le2\sqrt{aq}$. Consequently
$$
 R(X)=P(X)/(1+X^{ad})
$$
is nonconstant and agrees with $F(X^d)$ on all nonidentity roots.

The rational function $\sum_{i\in I}R(X^i)$ cannot be constant. Subtract from $R$ its constant Laurent coefficient at infinity. The resulting leading exponent $k$ is nonzero, so among the distinct leading exponents $ik$ the largest occurs once. Clearing denominators in the proposed constant identity now gives a nonzero Laurent polynomial of exponent width at most $4\sqrt{aq}\sum_{i\in I}i$. It cannot vanish on all $q-1$ nonidentity roots, as required.

Taking every nonempty subset of $1,\ldots,T$ with $2\sqrt{aq}\,T(T+1)<q-1$ proves independence of the inverse-position vectors modulo $C_q$ and hence the dimension bound.

## 5. Checks and limits

**Checks.** The [audit](audit_inverse.py) builds signed-position vectors directly and verifies the frequency and compressed numerator formulas. It computes the pole multiplicities by polynomial gcd, including examples where some factors cancel and some labels divide $A$. See [output](audit_inverse.txt). These checks do not verify the asymptotic argument.

~~~sh
python3 -B audit_inverse.py | diff - audit_inverse.txt
~~~

**Scope.** This is a proposed asymptotic consequence of the old-prime sign equation. A proof that actual new deficiencies are smaller remains open here. No priority claim or Lean verification is intended. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and writing.
