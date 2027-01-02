# A forbidden angular interval for one Lucas pair

[Verified separation inequalities](Geometry29.lean) · [Exact layer](Audit28.lean) · [Square criterion](audit27.md)

The result below uses the even valuations of the actual cyclotomic layer. It applies to individual coefficients and indices with no search limit or hypothesis on the number of distinct index primes. It is a paper argument. The separation inequalities and adjacent-count contradiction are proved in Lean under explicit hypotheses.

## Statement

Take an admissible pair at $n>30$ with $\Delta=P^2-4Q<0$ and $Q\not\equiv2\pmod4$. Define $x\in(0,1/2)$ by $4\cos^2(\pi x)=P^2/Q$. Select the following rational center.

| Coefficients | $j/h$ | Reference factor $B_0$ |
|---|---|---|
| $4\mid Q$ | $0/1$ | $1$ |
| $P$ even, $Q$ odd | $1/2$ | $-\epsilon s$ |
| $P$ odd, $Q\equiv1\pmod4$ | $1/3$ | $1-s$ |
| $P$ odd, $Q\equiv3\pmod4$ | $1/6$ | $s-3$ |

Here $s=2+\zeta+\zeta^{-1}$ at $\zeta=\exp(2\pi i/n)$, and, in the second row, $\epsilon\in\{1,-1\}$ is congruent to $Q$ modulo four.

Use the primitive labels $0<a<n/2$, $(a,n)=1$. Form the set $S$ of positive integers $|ha-jn|$ for labels with $a/n$ strictly between $x$ and $j/h$. Suppose $S\ne\varnothing$, and put
$$
 m=\max S,\qquad C=\begin{cases}
 (h-j)n & x>j/h,\\
 jn & x<j/h.
 \end{cases}
$$
Write $A=N_{K/\mathbb Q}(P^2-Qs)$ for $K=\mathbb Q(s)$ and $t=\gcd(|A|,n)$. **Assume $t$ odd.** Set
$$
 M=\operatorname{lcm}_{\ell\mid t,\ \ell\ \rm prime} n/\ell^{v_\ell(n)},\qquad B_*=4hM.
$$
The empty lcm is one. Let $J$ be any positive integer such that every interval of $J$ consecutive positive integers contains an $r\equiv1\pmod{B_*}$ coprime to $n$. One valid choice is $J=B_*(4^{\omega(n)}+1)$ by inclusion-exclusion. In fact removing multiples of the prime divisors of $n$ outside $B_*$ gives the main term $(J/B_*)\prod_{p\mid n,\ p\nmid B_*}(1-1/p)$ with absolute error at most $2^{\omega(n)}$.

**A failure of the odd-multiplicity rule forces**
$$
  C\le16J^2m^3.
$$
**If $\Phi_n(1)=1$, it forces the stronger bound**
$$
 C\le Jm^2.
$$
The stronger bound holds also if $4\mid Q$ and $t=1$, without checking $\Phi_n(1)$. Violating the applicable inequality gives a witness.

For ordinary squares $t=1$, the explicit $J$ is $n^{o(1)}$ since $n\ge \omega(n)!$. Since $m<hn|x-j/h|$, any nonempty crossing then requires separation at least $n^{-2/3-o(1)}$, improved to $n^{-1/2-o(1)}$ in the stronger case. The hypothesis of a crossing is important. A nearest primitive label on either available side lies within $n^{-1+o(1)}$ of the center by the same inclusion-exclusion bound. Thus whole intervals between these scales are excluded as $n$ grows. When $t$ has one odd prime divisor $\ell$, the residue of $\zeta$ at that prime has order $M$ and its trace is rational modulo $\ell$. Hence $M\mid\ell\pm1$ and $M\le\sqrt n+1$. In the stronger case this still gives angular separation $n^{-3/4-o(1)}$ after a crossing.

## From the exact square to a parity condition

Let $B=P^2-Qs$. Multiplying conjugates gives the homogeneous cyclotomic factor $A=\Phi_n(\alpha,\beta)$ for the characteristic roots, by pairing inverse labels. Its absolute value is the quotient of $|U_n|$ by the lcm of the previous maximal divisor terms. By the [exact criterion](audit27.md), failure implies $|A|=t y^2$ with $(y,n)=1$, and all primes of $y$ primitive. In particular $y$ is odd, since the first rank of two is at most three when it occurs. Thus $B$ is a dyadic unit. The table gives $B\equiv B_0\pmod4$ in the ring of integers. The extension given by the square root of $B/B_0$ is unramified or trivial at two, by the polynomial $Z^2+Z+(1-B/B_0)/4$ with unit discriminant there.

For each positive odd integer $r$ coprime to $n$, take the real cyclotomic unit
$$
 U(r)=\zeta^{(1-r)/2}(1-\zeta^r)/(1-\zeta).
$$
It is an algebraic integer of absolute norm one, since numerator and denominator are conjugate. At label $a$ its value is $\sin(\pi r a/n)/\sin(\pi a/n)$. We pair $B/B_0$ with this unit by quadratic Hilbert reciprocity. Throughout take $r\equiv1\pmod{B_*}$, and for the first inequality take $r$ itself to be a square.

* The dyadic terms vanish by unramifiedness and the unit norm criterion.
* At an odd prime $p\nmid n$ dividing $A$, one has $p\nmid Q$ and $s\equiv P^2/Q$ at every prime above $p$ dividing $B$. The real cyclotomic integer ring is $\mathbb Z[s]$. Thus there is only one such prime ideal and its residue degree is one. Its valuation on $B$ equals $v_p(A)$, even by the square condition.
* At an odd prime $\ell\mid n$ dividing $A$, the reduction of $\zeta$ has order dividing $M$. If it is nontrivial, $r\equiv1\pmod{2M}$ gives $U(r)\equiv1$. At any odd prime where $B_0$ vanishes, the reduction of $\zeta$ has order dividing $h$ by the table. The same computation applies there because $r\equiv1\pmod{2h}$. These reductions can be computed upstairs in the full cyclotomic field. The value one descends to the real residue field.
* If $\zeta$ reduces to one, the geometric sum defining $U(r)$ reduces to $r$, a nonzero square for the square multipliers. This reduction cannot occur when $\Phi_n(1)=1$, by taking the norm of $1-\zeta$. In the special stronger case $4\mid Q$, $t=1$ there is no index prime to handle and $B_0=1$.

All odd-place symbols are therefore trivial, by the even-valuation or square-unit criterion. The product of signs of $U(r)$ over the embeddings at which $B/B_0$ is negative is positive.

The negative set is the interval of labels used in $S$ or its complement, by the monotonicity of $4\cos^2(\pi x)$ on $(0,1/2)$. In the complement case the norm of $U(r)$ is positive. Indeed for $r=b^2$ the identity $U(b^2)=U(b)\sigma_b U(b)$ proves this. If $\Phi_n(1)=1$, put $w=\exp(\pi i/n)$ and $T=\prod_a(w^a-w^{-a})$ over the primitive labels above. Then
$$
 T^2=(-1)^{\varphi(n)/2}\Phi_n(1),\qquad N_{K/\mathbb Q}(U(r))=\sigma_r(T)/T
$$
where $\sigma_r(w)=w^r$. Thus $r\equiv1\pmod4$ fixes $T$. In the special stronger case $4\mid Q$ the negative set is exactly the interval, so no norm condition is needed.

Consequently an even number of the labels in the interval must have negative sine. At the center $rj/h$ differs from $j/h$ by an even integer. Moving from the center toward $x$, the first sine zero strictly in that direction occurs at scaled offset $C/r$, and the second at $(C+hn)/r$. The center zero when $j=0$ is excluded. No label is on a sine zero by coprimality. Whenever $ri<C+hn$ for all $i\in S$ this proves
$$
 \#\{i\in S:ri>C\}\equiv0\pmod2.
$$

## Separating the outermost label

The Lean file proves the following argument for an arbitrary finite set, parity test and family meeting every window of length $J$. Use $L=hn\ge C$ in that file.

In the stronger case suppose $Jm^2<C$. Put $k=\lfloor C/m\rfloor$ and choose an allowed $k<r\le k+J$. Then $C<rm<2C$ and $r(m-1)<C$, using $Jm\le k$. The displayed count is one.

For squares suppose $16J^2m^3<C$. Put $k=\lfloor\sqrt{C/m}\rfloor$ and choose $k<b\le k+J$ meeting the same congruence and coprimality, so $r=b^2$ is allowed. Now $4Jm\le k$, $C<b^2m<2C$, and $b^2m\le C+2bJm<C+b^2$. This again separates exactly one label. The contradiction proves both bounds.

These arguments leave the empty interval, large crossings, and the coefficient or correction cases outside the assumptions open. The Hilbert symbol and cyclotomic arguments are external to the Lean proof.

## A stronger bound from two nearby rational thresholds

This step uses the full sign condition, including multipliers crossing many sine zeros. In either of the stronger cases above ($\Phi_n(1)=1$, or $4\mid Q$ and $t=1$), let
$$
 J'=4h^2M(4^{\omega(n)}+1),\qquad c=C/n.
$$
In addition to $C\le Jm^2$, failure requires
$$
 \boxed{\quad n<4096(J')^7\quad\text{or}\quad n^2\le64(J'm)^3.\quad}
$$
For $t=1$ this improves the lower bound on the angular separation to **$n^{-1/3-o(1)}$** after any crossing. In particular the forbidden interval now reaches out to this scale. This new bound is proved on paper.

Write $H=J'$. Every window of $H$ consecutive positive integers contains a member of each of the following three sets, by the same inclusion-exclusion argument with the displayed progression modulus. The residue classes in the second and third rows are adapted to our center.
1. Permitted multipliers $r\equiv1\bmod 4hM$, $(r,n)=1$.
2. Integers $k\equiv c\bmod h$ with $(k,n)=1$. Here $(c,h)=1$.
3. Integers $D\equiv n+h\bmod h^2$ avoiding all prime factors of $n$ outside $h$.

Fix a $D$ of the third kind with $HmD<n$. Pick permitted multipliers on opposite sides of $r_0=n/D$, both at distance at most $H$. There is room below $r_0$ because $r_0>Hm$. For each offset $i\in S$, the sign of the corresponding sine at a permitted multiplier is the sign of
$$
 \sin\big(\pi(j/h\ \pm\ r i/(hn))\big)
$$
with plus for the right side of the center and minus for the left. Use this expression to interpolate between the two integers. At $r_0$, the scaled value $ri/n=i/D$ has distance at least $1/D$ from the zero set $c+h\mathbb Z$ unless it lies exactly there. The perturbation on either side is at most $Hm/n<1/D$. Hence the labels that switch sign are **exactly** those with $i=kD$ for a positive $k\equiv c\bmod h$. A single zero is crossed by each. Since sign parity is even for both multipliers, the number of switches is even.

These switches are in bijection with
$$
 1\le k\le\lfloor m/D\rfloor,\quad k\equiv c\pmod h,\quad (k,n)=1.
$$
Indeed $a=(jn\pm kD)/h$ is integral by the progression for $D$ and the definition of $c$. For $p\mid n$, $p\nmid h$, this $a$ is divisible by $p$ exactly when $k$ is. For $p\mid(n,h)$, the stronger prescription $D\equiv n+h\bmod h^2$ gives $a\equiv\pm k\not\equiv0\bmod p$, since $h\mid j\pm k$. Every such primitive label is in the interval because the offset lies between one and $m$, on the same side as the outermost label.

Now if $m<64H^3$ the linear bound gives $n\le C\le Hm^2<4096H^7$. Otherwise $R=\sqrt{m/H}\ge8H$. Pick an integer $k$ of the second kind in $(R/4,R/2]$. Each interval
$$
 (m/(k+1),m/k],\qquad(m/k,m/(k-1)]
$$
has length at least $H$ by the bound on $k$. Choose a $D$ of the third kind in each. Both are at most $8\sqrt{mH}$ since $k-1\ge R/8$. If $n>8(Hm)^{3/2}$, both $D$ satisfy $HmD<n$. The counts above, one up to $k$ and the other up to $k-1$, must then both be even. They differ by exactly one because of the choice of $k$. This proves the boxed alternative.

[GeometryPair29.lean](GeometryPair29.lean) checks the final adjacent-count contradiction given the switch parity and two bounded denominators with those floors. [Threshold29.lean](Threshold29.lean) proves the choice of both denominators and the full boxed alternative from the two density assumptions, the linear bound and the switch condition. The derivation of the switch condition is on paper. Run `python3 geometry29.py` to compare the switches from direct sine signs, evaluated as integer floors, with the proposed counts. Over $31\le n\le500$ this checked 106,208 interval counts containing 38,441 individual switches, with all sides of the four centers represented. It tests the switch identity, not the reciprocity step or a census of coefficient pairs.

For completeness, squared multipliers give an analogous improvement even without the stronger-case hypotheses. Keep $H=J'$. If $m<64H^3$ the square separation bound already gives $n<16\cdot64^3 H^{11}$. Otherwise use exactly the same $k,D$ choices and suppose $n>72(Hm)^{5/2}$. For each chosen $D$ this implies $n>9H^2m^2D$. Pick integers $b$ of the first kind on opposite sides of $z=\sqrt{n/D}$ at distances at most $H$. Since $z>3Hm$, we have $|b^2-z^2|\le H(2z+H)<3Hz<z^2/m$. Thus the two square multipliers $b^2$ give the same exact switch identity and the same incompatible counts. We conclude $n\le72(Hm)^{5/2}$ in this case. When $t=1$ this improves the general angular separation after a crossing to $n^{-3/5-o(1)}$.

## One exponent for every ordinary square in the table

For $t=1$ the stronger angular conclusion $|x-j/h|\ge n^{-1/3-o(1)}$ after a crossing holds **throughout the table**, even in the presence of a nontrivial sign of the norm. This extension uses the classical Burgess bound on paper. The explicit bounds above remain available without it.

Restrict to $r\equiv1\bmod 8h$ coprime to $n$. When $\Phi_n(1)=1$ the earlier proof already applies. Otherwise $n=\ell^a$ for a prime $\ell$ and $\Phi_n(1)=\ell$, by the usual factorization of $X^n-1$ at 1. If $\ell=2$, the norm formula above gives $T^2=2$ for the auxiliary product in that formula. Every such $r$ fixes $\sqrt2$ since it fixes the eighth roots of unity. There are no odd index primes. Hence the two-denominator argument works with $H=8h^2(4^{\omega(n)}+1)$.

For odd $\ell$, the only additional odd-place sign can come from a zero of $B_0$ above $\ell$, since $t=1$. At $\zeta=1$ its four possible values reduce from $1,-4\epsilon,-3,1$. In the sole possible vanishing case $\ell=3$ and $h=3$, so $U(r)\equiv r\equiv1$ at that place. Thus the product of sine signs over the crossed interval equals either 1 or the norm sign, depending on whether the negative set is the interval or its complement. The norm sign is a character of the unit group modulo $\ell^a$ by the formula $\sigma_r(T)/T$ and $\mathbb Q(\zeta_{2n})=\mathbb Q(\zeta_n)$. Its square is trivial. The only nontrivial possibility is the Legendre symbol $(r/\ell)$, since that unit group is cyclic. If the sign on the allowed progression is trivial, use the same two-denominator argument as above.

In the remaining case $\ell\nmid 8h$, and there is a positive $r\equiv1\bmod 8h$ with $(r/\ell)=-1$ and $r\ll\ell^{7/24}$, uniformly in the table. Indeed let $\chi$ be the Legendre character. As $k$ runs over consecutive integers, $\chi(1+8hk)=\chi(8h)\chi(k+(8h)^{-1})$, using the inverse modulo $\ell$. The Burgess character sum bound for prime modulus on any interval of length $N$ is
$$
 \left|\sum_{u=M+1}^{M+N}\chi(u)\right|
 \ll_{b,\eta} N^{1-1/b}\ell^{(b+1)/(4b^2)+\eta}.
$$
See D. A. Burgess, *On character sums and L-series. II*, Proc. London Math. Soc. (3) **13** (1963), 524–536. With $b=12$, $\eta=1/2000$ and $N=\lceil\ell^{7/24}\rceil$ this is $o(N)$, so the progression contains a nonresidue for sufficiently large $\ell$. For bounded $\ell$ use a complete residue system and enlarge the constant.

For this $r$ the sign product is negative. At least one sine has crossed its first zero, so $rm>C\ge n$. Therefore $m\gg n^{17/24}$, even stronger than needed. This completes the uniform exponent argument. It still requires a nonempty crossing, negative discriminant, $Q\not\equiv2\bmod4$, and $t=1$.

## A coefficient range with no empty-interval loophole

Here is one direct consequence for the ordinary square problem. Fix $0<\delta<2/3$. For **all sufficiently large $n$**, uniformly for all admissible pairs with even $P$, $t=1$ and
$$
 n^{2/3+\delta}P^2\ \le Q\ \le n^{2-\delta}P^2,
$$
there is a primitive prime of odd multiplicity. In particular there is no bound on $|P|$ in this assertion. The cutoff depends on $\delta$.

Indeed $Q$ is odd by coprimality, $\Delta<0$, and for the center $1/2$ we have
$$
 1/2-x=\pi^{-1}\arcsin(|P|/(2\sqrt Q)).
$$
It lies between $(2\pi)^{-1} n^{-1+\delta/2}$ and $\tfrac14 n^{-1/3-\delta/2}$ by the elementary bounds $u\le\arcsin u\le\pi u/2$. The lower bound forces a crossing by inclusion-exclusion. The upper bound contradicts the uniform separation after a crossing. For example, taking $\delta=1/3$ gives the full interval $nP^2\le Q\le n^{5/3}P^2$ under the stated conditions. This conclusion is on paper. The arithmetic correction $t$ must still be checked, and this gives no claim of positive density among all coefficient pairs.
