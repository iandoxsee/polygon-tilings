---
title: "Primitive prime factors of odd multiplicity"
subtitle: "All Fibonacci indices and Lucas sequences with two odd coefficients"
author: "Ian Doxsee · Proposed proof for independent review"
geometry: margin=0.82in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Statement and strategy

Let $P,C$ be coprime odd integers with $P>0$ and $\Delta=P^2+4C>0$. Throughout,
$$
 U_0=0,\qquad U_1=1,\qquad U_{j+2}=PU_{j+1}+CU_j.
$$
The standard second Lucas parameter is $Q=-C$. A prime is **new** at $N$ if it divides $U_N$ and no earlier positive term. Call it **primitive** if in addition it does not divide $\Delta$.

**Theorem (proposed).** For every $N\ge13$ there is a primitive prime whose exponent in $U_N$ is odd. There is no restriction on the prime factorization of $N$. The prime may depend on $P,C,N$. An odd exponent means an exact valuation $2k+1$, including valuations above one.

**Equivalent test.** Put $X=|U_N|$ and $B=|\Delta|\prod_{1\le j<N}|U_j|$. The assertion at $N$ is equivalent to
$$
 X/\gcd(X,B^X)\quad\text{being a nonsquare}.
$$
Indeed every valuation of $X>0$ is less than $X$, so the gcd removes the full powers of precisely the forbidden primes. The same test works using only $j=N/r$ for primes $r\mid N$. For a prime dividing $U_N$ away from $\Delta$, the first positive occurrence divides every occurrence by the recurrence, as proved in the [target audit](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/fibonacci/target-audit). Any proper divisor of $N$ divides some $N/r$. Also $U_j(-P,C)=(-1)^{j+1}U_j(P,C)$ by induction, so $P>0$ is a normalization. We continue to require odd coefficients and positive discriminant.

**Fibonacci corollary.** For $P=C=1$ the only indices above 2 lacking such a prime are $5,6,12$. If we allow the discriminant prime the only exceptions are $6,12$. Indeed at indices $3,4,7,8,9,10,11$ take $2,3,13,7,17,11,89$, respectively. At 5 the new prime is 5 itself. At 6 and 12 the terms are 8 and 144.

Consequently the finite sets of positive indices giving square Fibonacci products are precisely the sixteen unions of the four disjoint blocks
$$
 \{1\},\qquad\{2\},\qquad\{3,6\},\qquad\{12\}.
$$
Take the largest selected index outside these blocks if one exists. Its new prime of odd multiplicity is different from 2, and later terms inside the blocks can contribute only an even exponent of that prime. For the converse and the necessity of pairing 3 with 6, use $F_3=2,F_6=8,F_{12}=12^2$.

**Route.** We address Granville's question [1, §7] for the indicated coefficients. Granville proves a threshold of 7 under $C\equiv2\bmod4$ and $\Delta>0$, and singles out the case of two odd coefficients including Fibonacci. Our proposed threshold 13 is sharp for a uniform result here because of $F_{12}$. The classical primitive-divisor theorem [2] does not control the parity of the exponent. The odd coefficient hypotheses matter. In the Pell sequence, $P=2,C=1$, the thirtieth term has just one new prime, 31, with exponent two.

* §§2–3 use Hilbert reciprocity to turn a possible failure into a pattern of parities of floor sums. The pattern allows for one old prime.
* §§4–5 turn the pattern into a statement about pairs of residues. When 3 is absent we **adjoin** it to the modulus. When 9 divides the modulus we compare two adjacent powers of 3. This gives the same local cancellation in both cases.
* §§6–7 sum along one path and its half. A comparison of the resulting Dedekind sums forces a binary correlation identity at every power of an auxiliary prime. Projection to a group of odd order and finite differences give the contradiction. Appendix A retains a separate modular proof.

The proof uses standard results listed below. It requires no numerical bound, search certificate or conjecture from an earlier project note. Its correctness remains open to independent review.

# 2. From an old prime to a sign condition

Write $N=2^a m$ with $m$ odd. Let $\alpha,\beta$ solve $X^2-PX-C=0$, let $V_j=\alpha^j+\beta^j$, and set $A_N=\Phi_N(\alpha,\beta)$ with $\Phi_N$ homogeneous cyclotomic. For $N>2$ this is a rational integer by symmetry, and $U_N=\prod_{d\mid N,d>1} A_d$ with $A_2=P$.

**Order test.** A prime $\ell\mid A_N$ cannot divide $C$ by coprimality. Modulo a prime over $\ell$, both roots are units and their ratio has order $N/\ell^{v_\ell(N)}$. This follows by reducing $\Phi_N$ to a power of the cyclotomic polynomial of the prime-to-$\ell$ part. The order divides $\ell-1$ or $\ell+1$ by Frobenius, including order one at coincident roots. If $\ell\nmid N$, the order is $N$, the prime is primitive and its exponent in $U_N$ is exactly its exponent in $A_N$.

For $m=1$ and $N\ge13$, $A_N=V_{2^{a-1}}\equiv3\bmod4$ by doubling from $V_2=P^2+2C$. For $m=3$ and $N\ge13$, $a\ge3$ and, with $r=2^{a-1}$,
$$
 A_N=V_r^2-3C^r\equiv6\pmod8.
$$
Both factors are positive, using $V_r^2-4C^r=\Delta U_r^2$ for even $r$. In the second case 3 is excluded by $2^a>4$ and the order test. Thus each factor has an odd prime of odd exponent away from $N$.

Suppose henceforth $m>3$. Put $q=\max\{p:p\mid m,\ p\text{ prime}\}$ and $d=m/q^{v_q(m)}$. Let $\chi_q$ be the additive Legendre bit, zero on squares and one on nonsquares of the residue field. Define, for odd $h$ with $m\nmid h$,
$$
 J_m(h)=\sum_{\substack{m/6<j<m/2\\(j,m)=1}}\left\lfloor jh/m\right\rfloor\pmod2 .
$$
Use the odd lift of any nonzero residue modulo $m$, unique modulo $2m$.

**Sign lemma.** Failure of the theorem forces, with one fixed $\epsilon\in\{0,1\}$,
$$
 J_m(hu)+J_m(h)=\epsilon[d\mid h]\chi_q(u)
 \qquad (m\nmid h,\ u\text{ an odd unit modulo }m).                 \tag{1}
$$
Moreover $\epsilon=1$ requires $A_N=q y^2$ and $2^a d\mid q\pm1$ for one sign.

**Proof.** Let $\zeta$ be a primitive $m$th root of unity, $\xi=\zeta+\zeta^{-1}$, $K=\mathbb Q(\xi)$. Pairing opposite exponents gives $A_N=\operatorname{Norm}_{K/\mathbb Q}B$, where
$$
 B=\begin{cases}
 P^2+C(2+\xi)&a=0,\\
 P^2+C(2-\xi)&a=1,\\
 V_r^2-C^r(2-\xi),\quad r=2^{a-1}&a\ge2.
 \end{cases}
$$
For $a\ge1$ use $\Phi_m(\alpha^{2^{a-1}},-\beta^{2^{a-1}})$. All conjugates are positive by $\Delta>0$ and the doubling identity. In the last row $V_r$ is odd by repeated doubling. In every row $B$ is a unit at two since $\xi=1$ in characteristic two would give order 3 for the reduction of $\zeta$, whose order remains $m$.

Each $\ell\mid A_N$ fixes a unique residue for $\xi$ at which $B$ vanishes. Its coefficient is invertible and $\mathcal O_K=\mathbb Z[\xi]$ [3]. Thus precisely one prime ideal over $\ell$ divides $B$, with residue degree one, even if ramified. Among odd primes of $N$ only $q$ can divide $A_N$, since a larger odd prime cannot divide $\ell\pm1$. Failure therefore gives $(B)=\mathfrak a^2$ or $\mathfrak q\mathfrak a^2$, where $\mathfrak q$ is over $q$. The latter implies the extra conditions by norms and the order test. Conversely a primitive divisor of $U_N$ must occur in $A_N$, since each earlier factor divides an earlier term. Its rank is $N$, hence $N\mid\ell\pm1$ by the same Frobenius bound and $\ell\nmid N$. Thus in this range failure is equivalent to $A_N$ being a square or $q$ times a square.

Put $L=\xi-1$, $M=-1-\xi$, and let $\sigma$ be induced by $\zeta\mapsto\zeta^2$. The identity $L=\zeta^{-1}(1+\zeta^3)/(1+\zeta)$ makes $L$ a global unit, since both roots in the fraction have odd order greater than one. Also $M$ is a unit at two and $\sigma M=LM$. Modulo four $B$ equals $L$ or $M$, using oddness of $P,C,V_r$. Take $W=B$ in the first case and $W=B\sigma B$ in the second. Then $W$ is totally positive and $W/L$ is a square times a unit congruent to 1 modulo four at every dyadic place.

For any global unit $E$, compare the Hilbert symbols of $(W,E)$ and $(L,E)$ [4]. They agree at two since a unit $1+4x$ defines a split or unramified extension by $T^2-T-x$, and units are norms in such an extension. At odd finite places unit pairs contribute 1, and an odd valuation against a unit gives its residue symbol. The product formula thus gives
$$
 \prod_{\tau(L)<0}\operatorname{sign}(\tau E)
$$
equal to 1 in the square-ideal case. With the extra ideal it equals the residue symbol at $\mathfrak q$ of $E$ in the first case, or of $E\,\sigma^{-1}E$ in the second.

There is a useful way to test this comparison without assuming failure. Write $B=b+v\xi$, and let $\overline E$ denote evaluation in $\mathcal O_K/(B)\cong\mathbb Z/A_N\mathbb Z$, where $\xi$ maps to $-b/v$. Indeed $v$ is invertible modulo $A_N$ as above, so the integer map onto the quotient is surjective and the orders agree. For general $A_N$ the product of the odd local symbols from $B$ is the ordinary Jacobi symbol $(\overline E/A_N)$, since the prime above each divisor has residue degree one and its valuation is the norm valuation. The second case multiplies this by $(\overline{\sigma^{-1}E}/A_N)$. This also explains why omitting the conjugate can change the answer.

Take $E=\zeta^{h(1-u)/2}(1-\zeta^{hu})/(1-\zeta^h)$. This is a real unit by geometric sums in both directions. Its conjugate at $j$ is $\sin(\pi jhu/m)/\sin(\pi jh/m)$. The negative places of $L$ are exactly the interval in $J_m$. This gives the left bit of (1), since the sign of $\sin(\pi x)$ for nonintegral $x$ is $(-1)^{\lfloor x\rfloor}$. At a place over $\mathfrak q$, $\zeta$ reduces to order $d$. When $d\mid h$, $E$ and $\sigma^{-1}E$ each reduce to $u$ by geometric summation. This gives $\epsilon=1$ only for the extra ideal in the first case.

In the extra-ideal case only, if $d\nmid h$, replace $h$ by $q^{v_q(m)}h$. This raises both reductions by a power of Frobenius and leaves their residue symbols unchanged. The sign bit at that multiplier is zero by the next paragraph. Since the only possible odd valuations of $W$ are at $\mathfrak q$ and possibly $\sigma\mathfrak q$, the product formula now shows the requisite residue product is trivial. The square-ideal case gave zero directly.

**Interval cancellation.** In a difference of floors with arguments $jgu/k$ and $jg/k$, the parity of the difference is periodic in $j$ modulo $k$ and invariant under negation when $k\nmid jg$, since $u$ is odd and a unit. For a positive integer $s$ coprime to six, summing this difference on $(ks/6,ks/2)$ over $(j,k)=1$ gives the same parity as on $(k/6,k/2)$, for odd $k>1$ and $k\nmid g$. Indeed a full period cancels in opposite pairs. For $s=6v+1$ translate the endpoints by whole periods. For $s=6v-1$ the two residual parts reflect to $(0,k/6)$ and $(0,k/2)$.

Apply this at $k=d$, $s=q^{v_q(m)}$, $g=h$. Here $d>1$ implies $q>3$. Removing multiples of $q$ by the same rule with $s/q$ subtracts the difference at $qh$ from that at $h$. The two agree by $q\equiv\pm1\bmod d$ and the same periodicity and reflection in $h$. This proves the required vanishing.

# 3. Reductions and prime cases

If $m=sM$ with the same prime divisors as $M$ and $(s,6)=1$, take $h=sg$ in (1). Interval cancellation gives (1) at level $M$ with the corresponding $d$ and the same bit. The divisibility indicator descends prime by prime. If $m=3M$ with $3\nmid M$, $M>3$, take $h=3g$. Before excluding multiples of three the interval $(M/2,3M/2)$ cancels as one full period. The removed terms give exactly the difference at $3g$ at level $M$. This again gives (1), since 3 permutes residues modulo $M$ and every odd unit at $M$ lifts to one at $3M$.

**Prime test.** For a prime $p>5$, $J_p$ is neither zero nor $\chi_p$. This excludes (1) at $h=1$. Here are explicit witnesses. Write $p=3Dh+r$, where $r=\pm1$, $D\ge2$ is a power of two and $h$ is odd. If $D=2$ then $J_p(3)=h\bmod2$. Otherwise take $u=p+D$. The $Dh$ consecutive indices have even sum. For $X=2,6$ count integral heights to get
$$
 S_X=\sum_{j=1}^{\lfloor p/X\rfloor}\lfloor Dj/p\rfloor
 =\sum_{1\le i<D/X}\big(\lfloor p/X\rfloor-\lfloor ip/D\rfloor\big).
$$
The first floor in parentheses has parity $[r=-1]$, the second equals $3hi-[r=-1]$. For $D=4$, $S_2$ is odd and $S_6=0$. For $D\ge8$, $D/2-1\equiv3\bmod4$ and $\lfloor D/6\rfloor\equiv1,2\bmod4$ since $D\equiv8,16\bmod24$. Thus $S_2$ is even and $S_6$ odd. This gives $J_p(u)=1$.

By Eisenstein's form of Gauss's lemma the full sum of $\lfloor ju/p\rfloor$ through $(p-1)/2$ gives $\chi_p(u)$ for odd $u$. To distinguish $J_p$ it suffices to make the short sum through $t=\lfloor p/6\rfloor$ odd. Use $u=-1$ if $t$ is odd, or $p+2$ if $t\equiv2\bmod4$. Otherwise $p\equiv1,5\bmod24$. Write $p=3Dh+r$ now with $r=1,5$ respectively, $D\ge8$ a power of two and $h$ odd. At $u=p+D$ the short sum has parity $S_6$, again odd since $ri<D$ for $i<D/6$.

**Small odd supports.** For $m=3^b$, $b\ge2$, $J_m(-1)=0$ by the even number of terms, whereas $\chi_3(-1)=1$. Also $J_m(5)=1$ by counting indices prime to 3 between $m/5$ and $2m/5$. The count is
$\lfloor2m/5\rfloor-\lfloor m/5\rfloor-\lfloor2m/15\rfloor+\lfloor m/15\rfloor$,
odd for $m\equiv3,9,21,27\bmod30$.

For $m=5^i$ or $3\cdot5^i$, $i\ge2$, reduce only to 25. Directly $J_{25}(3)=1$ and $J_{25}(7)=0\ne\chi_5(7)$. At $m=15$ use (1) directly with $h=1,u=11$. Only $j=4,7$ occur. The floors at 11 are 2 and 5, whereas both floors at 1 are zero. The right side vanishes for either bit because $d=3\nmid 1$.

At $m=5$, $J_5(3)=1$ forces $\epsilon=1$. Here $N\ge13$ implies $a\ge2$ and $r=2^{a-1}$ is even. Expanding $\Phi_5(\alpha^r,-\beta^r)$ gives $A_N=V_r^4-5C^rV_r^2+5C^{2r}\equiv1\bmod8$, since $V_r$ is odd and $C^r\equiv1\bmod8$. This excludes five times a square.

Thus after reduction we have either a squarefree $n$ with at least two primes above three and no others, or $m=3^b n$, $b\ge2$, with $n>1$ squarefree and $(n,6)=1$. No restriction on the number or sizes of these primes has been imposed.

# 4. A finite calculation on pairs

In this section $k$ is odd with at least two distinct prime factors and $(c,d,k)=1$. This last notation denotes a three-way gcd. Put $A(x)=\{x\}-1/2$ off the integers and zero on the integers. Let $z_v(x)$ be the representative of $x\bmod v$ in $(-v/2,v/2)$. Write
$$
 \begin{aligned}
 D_v(c,d)&=v\sum_{x\bmod v} A(cx/v)A(dx/v),\\
 T_k(c,d)&=\sum_{v\mid k}\mu(k/v) D_v(c,d),\\
 U_v^*(c,d)&=(D_v(c,d)-D_v(c,2d))/2,\\
 B_k(c,d)&=\sum_{v\mid k}\mu(k/v)(k/v) U_v^*(c,d).
 \end{aligned}
$$
Here $D_v$ sums over **all** residues. Use congruences in $\mathbb Z_{(2)}$, the rationals of odd denominator. For use with the local identities one can extend the bit by zero off primitive pairs. This preserves (3) since its four pairs have the same three-way gcd. The swap rule also survives since $k$ is odd. On primitive pairs put
$$
 j_k(c,d)=(T_k(c,d)-T_k(c,2d))/2\bmod2.
$$

**Integrality and comparison.** Pairing opposite residues and using $A(x)-A(2x)$ gives
$$
 U_v^*(c,d)=-\sum_{0<i<v/2} A(ci/v)z_v(di).
$$
Set $e(v)=[v\equiv\pm3\bmod8]$, additive under multiplication of odd integers. Then
$$
 2U_v^*(c,d)\equiv e(v/(cd,v))\pmod2.
$$
Indeed one counts odd centered remainders $z_v(di)$, omitting $v\mid ci$. With $g=(d,v)$, the nonzero sign pairs at level $v/g$ occur with multiplicity and scale $g$, odd. The count of odd integers up to $(v/g-1)/2$ has parity $e(v/g)$. The omitted indices $i=(v/h)j$, $h=(c,v)$, contribute $e(h)$ since $(h,d)=1$ and $(g,h)=1$.

On the support of $\mu(k/v)$, write $v=k/\prod_{p\mid k}p^{x_p}$ with bits $x_p$. The displayed parity is affine in these bits. Its coefficient at $x_p$ is $e(p)[p^{v_p(k)}\nmid cd]$. Summing it gives zero modulo two. Thus both $B_k$ and the half difference defining $j_k$ are integral at two. Their difference modulo two is the sum of that affine function times $(k/v-1)/2\equiv\sum_{p\equiv3\bmod4}x_p$ over all choices. This vanishes for three or more primes. For two primes $p,r$ it equals
$$
 [r\equiv3\bmod4]e(p)[p^{v_p(k)}\nmid cd]
 +[p\equiv3\bmod4]e(r)[r^{v_r(k)}\nmid cd].                       \tag{2}
$$

**Interval identity.** By inclusion and exclusion $B_k$ is the centered sum above with $v=k$ and $i$ restricted to units. Hence for $k\nmid c$ odd and $(c,3,k)=1$,
$$
 B_k(c,3)-3B_k(c,1)
 = k\sum_{\substack{k/6<i<k/2\\(i,k)=1}} A(ci/k)
 \equiv J_k(c)+K_k\pmod2 ,
$$
where $K_k$ sums $i-k/2$ on the same interval. This uses $z_k(3i)-3i=-k[i>k/6]$. For $k=n$ or $3^b n$ in the remaining cases, $K_k$ is even. Indeed the unrestricted constant for $v=6h\pm1$ is $-2h^2$, and for $3\mid v$ it is $-v^2/18$, by arithmetic progression. Apply inclusion and exclusion with weights $\mu(k/v)k/v$. When $9\mid k$, pair $v=3^b t$ with $v/3$ for $t\mid n$. Each pair contributes $-\mu(n/t)kv/27$, an odd integer, and the number of pairs is even.

**Four-term identity.** Simultaneous unit scaling preserves $j_k$, negating either entry preserves it, and $j_k(d,c)=j_k(2c,d)$ by symmetry and scaling. It is zero on the axes and at $(1,1)$, since $U_v^*(1,1)=(v^2-1)/48$ and $\sum_{v\mid k}\mu(k/v)v^2=\prod_{p^a\parallel k}p^{2a-2}(p^2-1)$ is divisible by 64. We have
$$
 j_k(c,d)+j_k(d,c)+j_k(c-d,d)+j_k(c-d,c)=0.                      \tag{3}
$$
To verify it, write $C_0(x)=\cot(\pi x)$ with value zero at integers. The Fourier transform of $A(x/v)$ with positive exponential at frequency $t$ is $-i C_0(t/v)/2$ by geometric summation. In the transform for $D_v$ the relation $cr+ds=0\bmod v$ selects exactly $(r,s)=(dt,-ct)$ by primitivity. Thus $T_k$ is one quarter of the sum over units $i\bmod k$ of $C_0(ci/k)C_0(di/k)$, by inclusion and exclusion.

If $c,d,c-d$ are nonzero modulo $k$, put $a=C_0(ci/k), b=C_0(di/k)$, $w=(ab+1)/(b-a)$, $s=(a^2-1)/(2a), t=(b^2-1)/(2b)$. The last three are the cotangents for $c-d,2c,2d$. Direct expansion gives
$$
 2ab+w(b-a)-at-bs-w(t-s)=2(ab-st).
$$
The right side sums to zero by doubling. The left side groups as $a(b-t)+b(a-s)+w(b-t)-w(a-s)$. After summing and dividing by eight these are the four half differences defining (3), with a minus on the last. All are integral at two, so the sign disappears modulo two. The zero cases follow from the axis and diagonal values.

**Moving factors.** For $k=pL$, $(p,L)=1$, $p\mid d$, write $d=pD$ with $p\nmid D$ by choosing the representative. Take $c'=0\bmod p$, $c'=c\bmod L$. Then
$$
 j_k(c,pD)=j_k(c',D).                                             \tag{4}
$$
Indeed form $S_k(c,d)=k\sum_{i\bmod k}^* A(ci/k)A(di/k)$, with star denoting units. Its half difference is $B_k$. Summing all lifts of units at $L$ and deleting the one divisible by $p$ gives
$$
 S_k(c,pD)=p(S_L(c,D)-S_L(c/p,D)),
$$
with division modulo $L$. Interchanging entries similarly gives
$S_k(c',D)=p(S_L(c/p,D)-S_L(c/p,D/p))$. The last term equals $S_L(c,D)$ by scaling. The calculation also holds with $D$ doubled. Thus the two $B_k$ values are negatives, and (2) is unchanged, proving (4).

When $k=3^b n$ with $n$ squarefree and $3\nmid d$, move all primes of $(d,n)$ this way. Scaling the second entry to 1 gives a pair $(t,1)$ with $(t,k)=(cd,k)$ when $3\nmid c$ as well. The moves can be made simultaneously at levels $k,k/3$ if $b\ge2$ by reducing the chosen representatives. At a squarefree level one can move all primes of the second entry without restriction.

# 5. One auxiliary factor of three

We construct a bit $H$ at an odd level $L$ divisible by three. In both cases it satisfies (3), the sign and swap identities, and the key conclusion
$$
 H(c,d)=0\quad\text{if } (c,d,L)=1,\quad 3\nmid cd.                \tag{5}
$$

**No factor of three after reduction.** Here (1) holds at $n$, squarefree with at least two prime factors, $(n,6)=1$. Set $L=3n$ and $H=j_L$. For $3\nmid x$ we have
$$
 H(x,3)=J_n(x),                                                   \tag{6}
$$
where $J_n(0)=0$. Indeed for $v\mid n$, summing the three lifts gives $U_{3v}^*(x,3)=3U_v^*(x,1)$ by sawtooth distribution, since multiplication by $x$ permutes the three fractional shifts. Thus $j_{3n}(x,3)=j_n(x,1)+j_n(x,3)$. In passing to $B_n$ the corrections (2) coincide, proving (6) by the interval identity. At $n\mid x$ both terms vanish. More generally if $3\mid z$, $(z,n)=1$, then
$$
 H(x,z)=J_n(3x/z)
$$
by choosing a lift of $z$ modulo $3n$ for which $z/3$ is prime to 3, then scaling both entries by its inverse. The argument on the right uses division modulo $n$.

From this point through (7) we assume (1), which gives $J_n=0$ on units by taking $h=1$. All arguments of $J_n$ use odd lifts, including when written with an even numerator. Take $y\equiv-1\bmod3$ so that $u=y+1$ and $v=y-2$ are both units modulo $n$. Apply (3) at $(u,1)$ and $(v,y)$, which are primitive since $L$ is odd. The first gives $H(y,1)=H(y,u)$ since $H(1,u)=H(2,u)=0$. In the second use $H(-2,y)=H(y,1)$ and $H(-2,v)=0$. Hence
$$
 J_n(3y/u)=H(y,u)=H(2y,v)+H(y,v)=J_n(6y/v)+J_n(3y/v).           \tag{7}
$$

If $\epsilon=1$, put $d=n/q$. Take $y=0\bmod d$ and vary $y\bmod q$ outside $0,-1,2$, maintaining the condition at 3. The right side of (7) is always $\chi_q(2)$ by (1), with an odd lift of 2. On the gcd class $d$, identify an argument with its nonzero residue $x$ modulo $q$. The left side thus gives the same value at every $x$ outside $0,2,3$, by taking $y=x/(3-x)$ modulo $q$. Choose a nonsquare $a$ modulo $q$. Since $q\ge7$ there is an $x$ outside $0,2,3,2/a,3/a$. The values at $x,ax$ agree. Yet (1) makes them differ by one, using a unit congruent to $a$ modulo $q$ and 1 modulo $d$. This is impossible.

Thus $\epsilon=0$ and $J_n$ is constant on every gcd class. For each proper divisor $g\mid n$ take $y=0\bmod g$, $y=1\bmod n/g$ and $y=-1\bmod3$. Both $u,v$ are units modulo $n$ and (7) gives zero on the class of $g$. We conclude $J_n=0$ everywhere.

Now $H(c,d)=0$ whenever $3\mid d$, by moving all primes of $(d,n)$ using (4) and then applying (6) with scaling. Swapping gives the same if $3\mid c$. For $3\nmid cd$ choose signs so $3\mid c-d$. Equation (3) now forces $H(c,d)=H(d,c)$. Consequently $H$ is symmetric everywhere. By (3), $H(x,y)=H(x,x+y)$ on primitive pairs. After changing signs to obtain nonnegative representatives, use symmetry and this shear to subtract the smaller coordinate from the larger until an axis is reached. The three-way gcd is unchanged, and the bit vanishes on the axes. This proves (5).

**At least two factors of three.** Here $L=3^b n$, $b\ge2$, $n>1$. Write $l=L/3$ and put $H=j_L+j_l$. For $3\nmid x$, grouping the divisors of $L$ with nonzero Möbius weights, all divisible by 3, gives
$$
 j_L(x,3)=j_l(x,1).
$$
Indeed each term at $3v$ contributes $3U_v^*(x,1)$ with weight $\mu(l/v)$. Thus $H(x,1)=J_L(x)$ by the interval identity, since the corrections for $B_L(x,1)$ and $B_L(x,3)$ agree by (2). The divisor $d$ in (1) contains 3 because $q>3$. Consequently $H(x,1)$ is constant on each gcd class with $3\nmid x$. The simultaneous moves in (4) show that $H(c,d)$ for $3\nmid cd$ depends only on $(cd,L)$. In particular it is symmetric there.

For each $g\mid n$ choose $t=0\bmod g$, $t=1\bmod n/g$ and $t=1\bmod3$. Applying (3) at $(t+1,t)$ gives $H(1,t)=H(1,t+1)=0$, since $(t+1,L)=1$ and $H(1,1)=0$. This proves (5) for all such classes.

**Interior vertices.** In either case, if $3\mid c$ then (3) at $(c+d,d)$ and (5) give
$$
 H(c,d)=H(c,d+c).
$$
The reverse orientation $H(d,c)=H(2c,d)$ is invariant under $d\mapsto d+2c$ and thus also $d\mapsto d+c$ by iteration modulo odd $L$. In both orientations negating $d$ is harmless.

# 6. The weighted path identity

Take $G=\left(\begin{smallmatrix}a&b\\ C&d\end{smallmatrix}\right)$ in $\mathrm{SL}_2(\mathbb Z)$ with $C>0$, $L\mid C$, $a$ odd and $b$ even. Every coprime pair $(a,C)$ with the indicated parity and divisibility is available. Complete the first column by Bézout and add it to the second column if needed to make $b$ even. Only the first column enters the path calculation. The local variable $C$ now denotes the lower left entry. Take a path of columns $u_i=(a_i,c_i)$ from $(1,0)$ to $(a,C)$ with each consecutive determinant one and $c_i>0$ after the start. The fractions decrease. For existence take the previous denominator $0<C'<C$ with $aC'\equiv-1\bmod C$ and numerator $(aC'+1)/C$, recursing until denominator one. Insert the vector sum on each edge whose two numerators are odd. Hence consecutive numerators have opposite parity. Denote the final number of edges by $h$. Dividing the fractions by two in lowest terms doubles exactly the denominator at the odd numerator on each edge, preserving determinants and length.

For $k=L$ and also $k=l$ in the paired case set
$$
 Y_k=\sum_{i=1}^h T_k(c_{i-1},c_i),
$$
and use a prime for the halved path. Each $(Y_k-Y'_k)/2$ is integral at two, with parity the sum of $j_k$ on edges, putting the doubled denominator second. In the sum for $H$, edges avoiding multiples of three give zero by (5). The others have exactly one denominator divisible by three. Outer vertices contribute zero since their denominators vanish modulo $L$. At such an interior vertex $c_i$, the two adjacent edges use the same orientation relative to $c_i$ by alternating parity. The neighbors satisfy $u_{i-1}+u_{i+1}=b_i u_i$ for an integer $b_i$ by the determinants. Thus the two contributions agree by the interior-vertex rule. Writing $\delta=0$ for the adjoined case and 1 for the paired case, we obtain
$$
 (Y_L-Y'_L)-\delta(Y_l-Y'_l)\equiv0\pmod4.                       \tag{8}
$$
Here and below omit the $l$ term when $\delta=0$.

Write $s(a,c)=\sum_{j\bmod c} A(j/c)A(aj/c)$ and $J_2(k)=\sum_{v\mid k}\mu(k/v)v^2$ for the Jordan totient (distinct from the interval notation). Set
$$
 R_k(G)=-12\left(\sum_{v\mid k}\mu(k/v)v s(a,C/v)-J_2(k)s(a,C)\right).
$$
We claim
$$
 R_k(G)-R_k(G')\equiv-12(Y_k-Y'_k)\pmod{16},\qquad
 G'=\begin{pmatrix}a&b/2\\2C&d\end{pmatrix}.                     \tag{9}
$$

**Exact calculation.** For each $v\mid k$ the unweighted identity is
$$
\begin{aligned}
12\sum_{i=1}^h D_v(c_{i-1},c_i)
={}&12v\big(s(a,C/v)-v s(a,C)\big)+3v(v-1)(h-1)\\
 &+\sum_{i=1}^{h-1} b_i\big((c_i,v)^2-v^2\big).
\end{aligned}\tag{10}
$$
Here $(c_i,v)$ means gcd. To see this, use a linear form $\lambda(A,B)=A+TB$ positive on all columns. On each cone $su+tw$ with $s>0,t\ge0$, sum $\exp(-z\lambda(su+tw))$ for $z>0$ over the lattice shifted by $(x/v,0)$. Sum over all $x\bmod v$ and subtract $v$ unshifted copies. The half-open cones partition the cone from first to last column.

In parallelogram coordinates $0<s\le1$, $0\le t<1$ the Laurent constant per point, from the two geometric series, is
$$
 (s-1/2)(t-1/2)+\frac{\lambda(u)}{2\lambda(w)}B_2(s)
 +\frac{\lambda(w)}{2\lambda(u)}B_2(t),\quad B_2(X)=X^2-X+1/6.
$$
On edge $i$, $s,t$ are $c_i x/v,-c_{i-1}x/v$ modulo one. A single integral coordinate cancels in opposite pairs, and both are integral exactly at $x=0$, contributing $-1/4$. The weighted product term is $-D_v(c_{i-1},c_i)/v+(v-1)/4$. The Bernoulli terms at the outer vertices vanish since $v\mid C$. At an interior vertex they sum to
$$
 \frac{b_i}2\left(\sum_{x\bmod v}B_2(\{c_ix/v\})-v/6\right)
 =\frac{b_i}{12v}\big((c_i,v)^2-v^2\big)
$$
by the column relation and Bernoulli distribution.

For the entire cone use $t=j/C$, $s\equiv x/v-aj/C\bmod1$, $0\le j<C$. The Bernoulli terms cancel since $v\mid C$ and $a$ is a unit modulo $C$. Again only $(x,j)=(0,0)$ has both coordinates integral. Distribution gives $\sum_x A(aj/C-x/v)=A(vaj/C)$, and grouping $j$ modulo $C/v$ gives the total product term $-s(a,C/v)+v s(a,C)+(v-1)/4$. Equating constants proves (10).

Weight (10) by $\mu(k/v)$ and sum. The interior terms vanish modulo 16 since
$$
 \sum_{v\mid k}\mu(k/v)(c_i,v)^2=[k\mid c_i]J_2(k)
$$
by factoring prime by prime, and $64\mid J_2(k)$. The length term cancels between the two paths. This proves (9). In particular (8) implies
$$
 R_L(G)-R_L(G')-\delta(R_l(G)-R_l(G'))\equiv0\pmod{16}.            \tag{11}
$$

Here the congruence gives ordinary integral divisibility. To see this without a modular transformation, write $M_t=12t\,s(a,t)$. For $(a,t)=1$ one has $M_t\in\mathbb Z$ and $M_t\equiv a+a^{-1}\pmod t$ by Dedekind reciprocity [5]. Indeed reduce $a$ modulo $t$ to $0<b<t$ for $t>1$ and induct from $M_1=0$. The reciprocity formula gives $bM_t=b^2+t^2+1-3bt-t\,12b\,s(t,b)$. The right side is divisible by $b$ by induction (immediate if $b=1$), and reduction modulo $t$ gives the congruence. For $v\mid C$, the weighted summand $12v(s(a,C/v)-v s(a,C))$ is $v(M_{C/v}-M_C)/(C/v)$, an integer. The same argument applies to $2C$.

# 7. A finite contradiction

We may vary the numerator and denominator independently subject to the conditions in §6. Use $n$ locally for the positive odd numerator $a$ and write
$$
 P_k(n,C)=R_k(G)-R_k(G')=R_k(n,C)-R_k(n,2C).
$$
Thus (11) asserts $P_L(n,C)-\delta P_l(n,C)\in 16\mathbb Z$ whenever $(n,C)=1$ and $L\mid C$. We shall contradict this even with $n$ restricted to powers of one odd prime $p\nmid L$ for which $2^b\equiv-1\bmod p$ for some positive $b$. Such a prime always exists. Take a prime divisor of $2^b+1$ with $b$ a common multiple of $r-1$ for all prime divisors $r$ of $L$. Fermat's theorem excludes each such $r$.

## 7.1. Comparing two denominators

For odd $n>1$, put $r_n(x)=2nA(x/n)$ and $h_n(x)=(r_n(2x)-r_n(x))/2$. The latter is integral. With $[x]_n$ the least nonnegative residue and $b_n(x)=[x]_n\bmod 2$,
$$
 h_n(x)\equiv b_n(2x)+b_n(x)\pmod2,\qquad h_n(-x)=-h_n(x).
$$
For a unit $u$ define $B_n(u)=\sum_{1\le x\le(n-1)/2}h_n(x)h_n(ux)$. Both factors are odd functions, so the full sum is $2B_n(u)$. Set $Q_n(u)=12n^2s(u,n)=3\sum_{x\bmod n}r_n(x)r_n(ux)$. Since doubling permutes the residues, expansion gives
$$
 Q_n(m)-2Q_n(2m)+Q_n(4m)=-24 B_n(2m).
$$
Ordinary Dedekind reciprocity [5] now gives, for $m>0$ coprime to $n$,
$$
 12n^2\big(s(n,m)-2s(n,2m)+s(n,4m)\big)
 =\frac{n(n^2+1)}{4m}+nm+24 B_n(2m).
$$
For $k$ with at least two distinct prime factors, substitute $m=C/v$ in the definition of $P_k$. The reciprocal terms cancel, and $\sum_{v\mid k}\mu(k/v)=0$. This leaves the exact identity
$$
\begin{aligned}
 n^2(P_k(n,C)-P_k(n,2C))
 ={}& J_2(k)\big(nC+24 B_n(2C)\big)\\
 &-24\sum_{z\mid k}\mu(z)(k/z)B_n(2zC/k).                    \end{aligned}\tag{12}
$$
Here $64\mid J_2(k)$ because each distinct odd prime supplies a factor divisible by eight.

Equation (11) holds for every $n=p^e$, $e\ge1$, and every allowed denominator. Set $C=Lu$ and compare the two denominators in (12). Divide by eight, then work in $\mathbb F_2$. Since all $k/z$ are odd, the weights disappear. Write $T_d f(x)=f(dx)$. Since $2u$ ranges over all units and $L,L/3$ have the same prime support in the paired case, we have
$$
 \mathcal D B_n=0,\qquad
 \mathcal D=(1+T_3)^\delta\prod_{r\mid L,\ r\ {\rm prime}}(1+T_r). \tag{13}
$$
The extra factor comes from $C/(L/3)=3u$. In particular the paired branch contains **two** factors at three. No squarefree assumption on $L$ entered.



## 7.2. Turning a correlation into a linear relation

All coefficients below are in $\mathbb F_2$. Let $G_n=(\mathbb Z/n)^\times/\{\pm1\}$, and let $H_n$ be $h_n\bmod2$ on this group. The nonunits in $B_{p^e}$ contribute $B_{p^{e-1}}$ modulo two, since $h_{p^e}(px)=p h_{p^{e-1}}(x)$. Use $B_1=0$. Thus (13) also holds for
$$
 C_n(u)=\sum_{x\in G_n}H_n(x)H_n(ux).
$$

Let $K_e$ be the kernel on $G_n$ of raising to $p-1$. Before quotienting by signs, the equation $t^{p-1}=1$ has one root above each nonzero residue modulo $p$, by the simple-root lifting lemma. Explicitly the root above $i$ is $i^{p^{e-1}}$ by Euler and Fermat. Two congruent inputs modulo $p$ give the same lift since raising to $p$ increases the precision by at least one power. Every root is fixed by this exponent. There are no extra solutions with $t^{p-1}=-1$, by reduction modulo $p$. Thus $|K_e|=(p-1)/2$, and reduction to any smaller positive power identifies the kernels bijectively. The quotient $D_e=G_n/K_e$ has order $p^{e-1}$.

For a function on $G_n$ denote by a bar its sum along each fiber of $G_n\to D_e$. This operation commutes with translations, now taken on the quotient. In the group algebra $\mathbb F_2[D_e]$ write $F=\sum_y\overline H_n(y)[y]$ and let $*$ send $[y]$ to $[y^{-1}]$. Then $\overline C_n$ corresponds to $F^*F$, by counting pairs with a fixed quotient. Here we sum values along fibers, with **no division** by $|K_e|$.

Write $A$ for the group algebra operator inducing $\mathcal D$ on coefficients, with $T_r$ represented by $[r^{-1}]$. Equation (13) gives $AF^*F=0$. Multiplying by $A^*$ gives $(AF)^*(AF)=0$. Now $2^b\equiv-1\bmod p$ for some $b$, and raising to $p$ lifts this congruence one power at a time by the binomial theorem. For a suitable $j$, $2^j\equiv-1\bmod p^e$. Hence $Y^*=Y^{2^j}$ in this algebra. Squaring is injective since it permutes the basis of this odd order group. There are no nonzero nilpotents, so $AF=0$.

Pulling back to $G_n$ gives $\sum_{t\in K_e}(\mathcal D H_n)(tx)=0$. Choose one lift of each $t$ to a unit modulo $n$. Replacing $H_n$ by $(1+T_2)b_n$ gives
$$
 \sum_{t\in K_e}\sum_{d\in S} b_n(dtx)=0,\qquad x\in\mathbb Z/n,       \tag{14}
$$
where $S$ consists of the distinct subset products of $2$ and the primes of $L$, with the factor 3 **replaced by 9** for $\delta=1$, since $(1+T_3)^2=1+T_9$. The formula extends to nonunits by kernel compatibility and $b_{p^e}(px)=b_{p^{e-1}}(x)$. Changing a lift's sign does not affect the paired expression. At zero every term vanishes.



## 7.3. The parity relation cannot persist

Put $m=|S|(p-1)/2$, the number of terms in (14), independent of $e$. In particular $m\ge2$. Write $a_i=dt$ for the multipliers and $u_i=a_i^{-1}\bmod n$. Set $B=m^m$. Choose $e$ so large that
$$
 n=p^e>B\max_{d\in S} d^{p-1}.
$$
For any divisor $g\mid n$ with $1\le g\le B$, the multipliers remain distinct up to sign modulo $n/g$. Indeed equality up to sign implies $d^{p-1}\equiv d'^{p-1}\bmod n/g$. The bound forces equality of the positive integers $d,d'$. Kernel compatibility then identifies the same $t$ modulo signs.

Consider the $B+1$ points $([ju_i]_n/n)_{i=1}^m$ for $0\le j\le B$ in the unit cube. Split each axis into $m$ equal half-open intervals. A repeated box gives $1\le T\le B$ and signed integers $v_i\equiv Tu_i\bmod n$ with $|v_i|<n/m$. We **allow** $p\mid T$. Put $g=\gcd(T,n)$, $N=n/g$, $T'=T/g$. Then $T'$ is a unit modulo $N$ and $v_i/g\equiv T'u_i\bmod N$. Their absolute values $w_i=|v_i|/g$ are distinct, positive, and sum to less than $N$.

In (14) use $x=g(T')^{-1}y$ with the inverse taken modulo $N$. Because $g$ is odd, the relation reduces to modulus $N$. The new multipliers have inverses $\pm w_i$. Replace negative inverses by positive ones. Since $b_N(-x)=b_N(x)+[x\ne0]$, we have, for some $c\in\mathbb F_2$,
$$
 \sum_i b_N(w_i^{-1} y)=c[y\ne0]\quad(y\bmod N).
$$
Write $D_w f(y)=f(y+w)+f(y)$. Adding one toggles parity except at the wrap, so $D_w b_N(w^{-1}y)=1+[y=-w]$. Apply all $m$ commuting differences to the relation. Each constant is killed by a remaining difference. With $\delta_z(y)=[y=z]$, we obtain
$$
 \sum_i\left(\prod_{j\ne i}D_{w_j}\right)\delta_{-w_i}
   =c\left(\prod_jD_{w_j}\right)\delta_0.
$$
At zero the left side vanishes and the right side equals $c$, since no positive subset sum reaches $N$. At $-\min_i w_i$ the left side is one, because only the singleton containing the unique smallest weight can contribute. This contradicts $c=0$, finishing the proof.


In particular the reduced sign laws of §5 cannot hold. Together with §§2–3 this completes the proposed proof.

**Two examples for checking signs.** For the odd part 35, adjoin 3 and take $L=105$. For the odd part 45 take $L=45$ and $l=15$. Using the matrices below, the last column gives the left side of (11), evaluated by the defining Dedekind sums without assuming failure.
$$
\begin{array}{c|rrrr|r}
L&a&b&C&d&\text{period}\\ \hline
105&211&16590&1680&132091&58632\\
45&271&20790&630&48331&-648
\end{array}
$$
Each period is 8 modulo 16. The matrices belong to $\Gamma(2L)$. Thus in each of these two examples a single path already contradicts (11). Section 7 supplies the general contradiction without a search.

# Appendix A. A second contradiction at infinity

For this independent ending restrict (11) to the principal congruence subgroup $\Gamma(2L)$, starting with $C>0$. The finite argument in §7 does not require the analytic inputs in this appendix.

Put
$$
 V_k(z)=\left(\frac{\eta(z/2)}{\eta(z)}\right)^{J_2(k)}
 \prod_{v\mid k}\left(\frac{\eta(vz)}{\eta(vz/2)}\right)^{v\mu(k/v)},
 \qquad Z=V_L/V_l^\delta.
$$
Use the canonical logarithm of Dedekind's eta function,
$\log\eta(z)=\pi iz/12+\sum_{r\ge1}\log(1-\exp(2\pi irz))$,
and add logarithms with the indicated weights. Recall the logarithmic eta transformation law [5,6] for positive lower left entry:
$$
 \log\eta(Gz)-\log\eta(z)
 =\tfrac12\log((Cz+d)/i)+\tfrac{\pi i}{12}\Phi(G),\qquad
 \Phi(G)=(a+d)/C-12s(a,C)\in\mathbb Z .
$$
The logarithm on the right uses the right half-plane. In the usual version $s(d,C)=s(a,C)$ by inversion. For $G_v=\left(\begin{smallmatrix}a&vb\\ C/v&d\end{smallmatrix}\right)$ we have
$$
 R_k(G)=\sum_{v\mid k}\mu(k/v)v\Phi(G_v)-J_2(k)\Phi(G).
$$
Thus these periods are integers. The matrix $G_v$ acts on $vz$ as $vGz$, and $(G')_v$ acts on $vz/2$ as $vGz/2$. The half-logarithms cancel and the change in $\log Z$ is $\pi i/12$ times the left side of (11). Consequently
$$
 W=\exp\left(\tfrac32\log Z\right)
$$
is invariant on $\Gamma(2L)$. For $C<0$ use inversion. For $C=0$ the action is translation by a multiple of $2L$ and the leading eta exponents cancel by the definition of $J_2(k)$.

The function is holomorphic on the upper half-plane and meromorphic at the cusps. Indeed $W^{16}=Z^{24}$ is a weight-zero quotient of products of the modular discriminant at rational dilations. At any cusp $\gamma\infty$, for each such dilation $t$ take $\rho\in\mathrm{SL}_2(\mathbb Z)$ with $\rho\infty=t\gamma\infty$. Then $\rho^{-1}\operatorname{diag}(t,1)\gamma$ is upper triangular. The weight-12 transform of the dilated discriminant is therefore a constant times the discriminant at $uz+v$ for rational $u>0,v$. This gives a Laurent expansion with finite principal part in fractional powers of the local parameter. Thus $W$ is single-valued in a punctured cusp disk by invariance and grows at most as a fixed power of the reciprocal local parameter by the bound on its sixteenth power. This gives meromorphy.

By the integral basis theorem for congruence cusp forms [7, Thm. 3.52], as applied in [6, Lemma 6.1], the rational Fourier expansion of $W$ at infinity must have bounded denominators. More explicitly multiply by a sufficiently large power of the discriminant to get a cusp form on $\Gamma(2L)$. A basis with algebraic integer coefficients bounds the denominators of its expansion by solving a nonsingular finite coefficient minor over a number field and clearing the finitely many resulting denominators. Rational algebraic integers are integers. The discriminant has an integral Laurent inverse, so division preserves this bound. This use of a modular root obstruction follows the method discussed in [6].

Take $x=\exp(2\pi iz/(2L))$, $X=x^L$ and $P_+(X)=\prod_{r\ge1}(1+X^r)$. At infinity
$$
 V_k=P_+(X)^{-J_2(k)}\prod_{v\mid k} P_+(X^v)^{v\mu(k/v)} .
$$
In particular $W$ has rational coefficients and constant one, and $W^2=Z^3$ has integral coefficients. A bounded denominator for $W$ implies all coefficients are integral at two: otherwise scale by a minimal positive power of two clearing their dyadic denominators. Its square reduces to zero modulo two and the series itself does not, impossible in $\mathbb F_2[[x]]$.

A square modulo two has no odd-degree coefficients. But $Z^3$ does. Work in $\mathbb F_2[[X]]$ and extract all factors with exponents from the $J_2(k)$ terms of $Z^3$. Together they are a series in $X^2$ with constant term one, since those exponents are even. Multiplying by such a series preserves the first nonzero **odd** degree. Every positive even shift at that degree uses a smaller odd coefficient, hence contributes zero.

In the remaining product, when $L=3n$ is squarefree the $v=1$ factor gives coefficient one at $X$. In the paired case $L=3^b n$, the smallest divisor with nonzero weight at the denominator level is $v_0=3^{b-2}$, with odd weight $v_0\mu(3n)$. The smallest such divisor at the numerator level is $3v_0$. Taking the reciprocal and cubing preserve the first coefficient after one modulo two. Thus the first odd degree is $v_0$. Earlier even terms in the full series are harmless. For example at $L=3645$ the factor $V_L$ has a term of degree 64, while the first odd term of $Z^3$ has degree 81. Since $X=x^L$ with $L$ odd, either branch gives an odd degree in $x$. This contradicts (11) and proves the proposed theorem.

# Review and references

The [adversarial checks and revision notes](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/fibonacci/adversarial) document two corrections and the scope of the partial Lean verification. The main review priorities are the treatment of the possible extra ideal in §2 and the reduction of levels in §3. The [statement audit](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/fibonacci/target-audit) describes exact equivalences and tests of the reciprocity comparison. The accompanying exact-arithmetic checks test examples only. The [Lean development](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/lean) proves the impossibility of the reduced sign laws under explicit level conditions, including the finite argument of §7. The general derivation of these inputs from a hypothetical failure in §§2–3 remains to be formalized. The formal proof works directly with the stronger endpoint statement in §6. It uses a finite reciprocity calculation for (10) in place of the cone calculation. There is no end-to-end formal proof or claim of priority.

1. A. Granville, *Primitive prime factors in second-order linear recurrence sequences*, Acta Arith. 155 (2012), §7. [DOI](https://doi.org/10.4064/aa155-4-7).
2. Y. Bilu, G. Hanrot and P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer numbers*, J. reine angew. Math. 539 (2001), 75–122.
3. L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997.
4. J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapters V and VI. We use quadratic Hilbert reciprocity and the local norm criterion.
5. H. Rademacher and E. Grosswald, *Dedekind Sums*, Carus Mathematical Monographs 16, 1972.
6. A. Lägeler, *The values of Dedekind sums: a proof of Girstmair's conjecture*, [arXiv:2612.03767v1](https://arxiv.org/abs/2612.03767v1), §1.3, equation (1.1) and Lemmas 6.1–6.2.
7. G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton University Press, 1971.

**Provenance.** This draft consolidates the Fibonacci and Lucas arguments in the [polygon-tilings working notes](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematical arguments, checks, formalization and writing.
