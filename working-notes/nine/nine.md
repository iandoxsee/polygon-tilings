---
title: "Odd multiplicity in nine families of Lucas cyclotomic factors"
author: "Ian Doxsee"
subtitle: "Working proof for independent review"
geometry: margin=0.88in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. What to check

Let $P,H$ be coprime positive integers. Set $U_0=0,U_1=1$ and
$$
 U_{n+2}=P U_{n+1}+H^2 U_n .
$$
Thus the standard Lucas parameters are $(P,Q)=(P,-H^2)$. A primitive divisor at $n$ is a prime dividing $U_n$ which divides neither $D=P^2+4H^2$ nor any earlier positive-index term. We want one whose exponent in $U_n$ is odd. An exponent of three is just as useful as an exponent of one for ruling out square products.

**Proposed theorem.** For each index in the table a primitive divisor of odd multiplicity exists, with exactly the exceptions shown. The exponents $i,j$ can be any nonnegative integers.

| Index | Exceptional $(P,H,n)$ |
|---|---|
| $7\cdot7^i$ | $(2,1,7)$ |
| $9\cdot3^i$ | none |
| $14\cdot7^i$ | none |
| $15\cdot3^i5^j$ | none |
| $16\cdot2^i$ | none |
| $18\cdot3^i$ | $(1,2,18)$ |
| $20\cdot5^i$ | none |
| $24\cdot3^i$ | none |
| $30\cdot3^i5^j$ | $(2,1,30)$ |

The nine starting indices are precisely those with $\varphi(n)=6$ or $8$. For example, the last row includes 90 and 150, but makes no assertion about 60. The proof below uses no sign conjecture or unpublished input from the Pell and Fibonacci investigations. Its small finite calculations are detailed below and in the accompanying files. The claim awaits independent verification.

**Why isolate these factors?** At index 30 the usual Pell sequence has
$U_{30}=107578520350$. The contribution from index 30 itself is $31^2$.
All other prime factors occurred earlier. A theorem guaranteeing existence of a primitive divisor allows this, whereas a theorem guaranteeing odd multiplicity must record an exception. Granville [1, §7] conjectures eventual existence for every nonperiodic Lucas sequence. Restricting the indices and varying the sequence gives a tractable piece of that problem.

**Proof route.** First extract the part of a term that could contribute new primes. The old primes that can still occur give three extra square tests. Those tests and one other are handled over $\mathbb Q$ in §§3 and 7. For most remaining tests a factorization over a small number field gives an elliptic curve. The key simplification is that its rank is at most one. At a suitable prime a single known point then determines the direction of every possible local displacement. A displacement in that direction cannot preserve the rational coordinate we need. This is a form of elliptic Chabauty [2]. We give the local argument explicitly.

# 2. From the recurrence to rational points

Write $\alpha,\beta$ for the roots of $T^2-PT-H^2$, $V_k=\alpha^k+\beta^k$ and $\Phi_n$ for the homogeneous cyclotomic polynomial. Put
$$
 A_n=\Phi_n(\alpha,\beta),\qquad U_n=\prod_{d\mid n,\ d>1} A_d.
$$
All factors are positive integers. No prime dividing $H$ divides $U_n$. At any other prime $\ell$, if $\ell\mid A_n$ then the ratio of the roots modulo $\ell$ has order $n/\ell^{v_\ell(n)}$. Indeed in characteristic $\ell$ the corresponding cyclotomic polynomial at one variable is a power of the polynomial for that prime-to-$\ell$ part. If $\ell\nmid n$ this gives a primitive divisor with $v_\ell(U_n)=v_\ell(A_n)$. For $\ell\mid n$ and distinct roots that order divides $\ell-1$ or $\ell+1$ by Frobenius. For coincident roots it is one.

For the eight rows other than powers of two the order at 2 would have to be larger than three or equal to three. The latter occurs only in the row starting at 24 and only at 24 itself. We discuss this case below. At an odd $\ell\mid n$ the order test leaves only the following possibilities.

* At powers of 7 or 3 the discriminant would have to vanish at 7 or 3, respectively. This is impossible since $-1$ is a nonsquare.
* At $14\cdot 7^i$ and $18\cdot 3^i$ one can have order two at 7 and 3 respectively. We allow the corresponding prime times a square.
* At $15\cdot3^i5^j$ the only possibility is 5. At $30\cdot3^i5^j$ order six at 5 would require $P^2+3H^2=0$ modulo 5, impossible. At $20\cdot5^i$ order four at 5 would require $P^2+2H^2=0$ modulo 5, also impossible. At $24\cdot3^i$ order eight at 3 is impossible.

For $n=Lw$ in these eight rows, $\Phi_{Lw}(A,B)=\Phi_L(A^w,B^w)$ because every prime of $w$ divides $L$. Since $w$ is odd, put $z=V_w/H^w$. Its denominator in lowest terms is $H^w$ by the trace recurrence. Write $u=z^2$. Expanding $\Phi_L$ with sum $z$ and product $-1$ gives $A_{Lw}=H^{\varphi(Lw)} F_L(u)$ with

| $L$ | $F_L(u)$ |
|---:|---|
| 7 | $u^3+5u^2+6u+1$ |
| 9 | $u^3+6u^2+9u+1$ |
| 14 | $u^3+7u^2+14u+7$ |
| 15 | $u^4+9u^3+26u^2+24u+1$ |
| 18 | $u^3+6u^2+9u+3$ |
| 20 | $u^4+8u^3+19u^2+12u+1$ |
| 24 | $u^4+8u^3+20u^2+16u+1$ |
| 30 | $u^4+7u^3+14u^2+8u+1$ |

The homogenized expression for 15 is 1 modulo 3 for coprime numerator and denominator, so cannot be five times a square. The expression for 24 needs care at 2. When numerator and denominator are odd it equals $6\bmod8$ for every such pair. Hence it has valuation one and dividing by two gives $3\bmod4$, a nonsquare. With opposite parities the expression is odd.

We must therefore solve $y^2=F_L(z^2)$ in rational $z>0$, together with $y^2=7F_{14}(z^2)$ and $y^2=3F_{18}(z^2)$. The power-of-two calculation is separate (§7).

# 3. Three cubic descents over the rationals

We use $K_7=\mathbb Q(h)$ with $h^3+h^2-2h-1=0$, and $K_9=\mathbb Q(h)$ with $h^3-3h+1=0$. Both are cyclic real cubic fields with conjugation generated by $h\mapsto h^2-2$. They have integer basis $1,h,h^2$, discriminants $49,81$ and class number one. Indeed these are the maximal real subfields of the seventh and ninth cyclotomic fields, with $h=2\cos(2\pi/m)$ for $m=7,9$. The Minkowski bounds are $14/9,2$, and 2 is inert in both. The unit signs of $-1,h,h^2-2$ generate all eight patterns, by locating the three real roots. Thus units are determined up to squares by their signs, by Dirichlet's unit theorem. In particular a totally positive unit is a square.

The following substitutions give elliptic curves $Y^2=f(X)$.

| Equation for $y^2$ | $(X,Y)$ | $f(X)$ |
|---|---|---|
| $F_9$ | $(1/z^2,y/z^3)$ | $X^3+9X^2+6X+1$ |
| $7F_{14}$ | $(7z^2,7y)$ | $X^3+49X^2+686X+2401$ |
| $3F_{18}$ | $(9/z^2,9y/z^3)$ | $X^3+27X^2+162X+243$ |

Here and below the argument of $F_L$ is $z^2$. For clarity we supply a descent instead of relying on numerical rank estimates. A root $\theta$ of $f$ and a unit $e$ positive only at the smallest conjugate of $\theta$ are given in the same order by

| Field | $\theta$ | $e$ |
|---|---|---|
| $K_9$ | $-(1-h)^2$ | $-h$ |
| $K_7$ | $7h-14$ | $h^2-2$ |
| $K_9$ | $-3(h^2-h+1)$ | $-h$ |

Write $X=a/b^2$ in lowest terms. The ideal of $a-b^2\theta$ is square. Its norm is square and outside the polynomial discriminant a prime divisor lies above a rational prime with only one possible root equal to $a/b^2$ and with residue degree one. The three polynomial discriminants are $3^4,7^8,3^{12}$, respectively. At the one ramified prime the residue degree is also one and the prime is unique. Therefore $a-b^2\theta$ is a square or $e$ times a square, by its real signs and the preceding field facts.

The second possibility fails modulo four. To reproduce this tiny test take $b^2=0,1$ modulo four, $a=0,1,2,3$ with $a$ odd if $b^2=0$, and compare $a-b^2\theta$ to $e(i+jh+kh^2)^2$ for $i,j,k=0,1$. There are zero matches in each row. Thus $X-\theta$ is square. The usual halving criterion gives divisibility by two in $E(\mathbb Q)$ [3]. Indeed the three conjugate square roots can be chosen with product $-Y$, and their symmetric functions give a rational half. Mordell–Weil now gives rank zero. The numbers of points after good reduction at 5 and 19 are $(3,24),(3,21),(3,16)$. Torsion injects at these odd unramified primes. In the first two rows the two points above $X=0$ and infinity exhaust the possibilities. In the last row only infinity survives. All three substitutions require $X>0$.

# 4. A common elliptic curve construction

In addition to the cubic fields we need $\mathbb Q(\sqrt5)$ and $\mathbb Q(\sqrt2)$. Put $\phi=(1+\sqrt5)/2$ and $d=\sqrt2$. The fields have integral bases $(1,\phi)$ and $(1,d)$, class number one by Minkowski and all unit signatures by the units $-1$ and $\phi$ or $1+d$.

In each remaining row a solution forces
$$
 v^2=z^4+bz^2+c^2\qquad(v\in K).
$$
Here are the data. In the cubic rows write $k=h^2-2$ and $A=4-h^2$.

| $L$ | $K$ | $b$ | $c$ |
|---:|---|---|---|
| 7 | $K_7$ | $h^2+k^2$ | $hk$ |
| 14 | $K_7$ | $A(1+h^2)$ | $Ah$ |
| 18 | $K_9$ | $A(1+h^2)$ | $Ah$ |
| 15 | $\mathbb Q(\sqrt5)$ | $(9+\sqrt5)/2$ | $\phi^2$ |
| 20 | $\mathbb Q(\sqrt5)$ | $4$ | $\phi$ |
| 24 | $\mathbb Q(\sqrt2)$ | $4+d$ | $1+d$ |
| 30 | $\mathbb Q(\sqrt5)$ | $(7+\sqrt5)/2$ | $\phi$ |

**Justification.** Over the cubic fields $F_L$ is the norm of $z^2+h^2$ at 7 and $z^2+A$ at 14 and 18. In the latter two rows the next conjugate of $A$ is $Ah^2$. Multiply two conjugate factors to get the displayed quartic. Over the quadratic fields $F_L$ is already the norm of that quartic. All factors are totally positive. After clearing denominators by even powers, no prime over the denominator occurs. Outside the ramified prime the cubic linear factors are disjoint by their discriminants. The quadratic-field quartics and their conjugates have differences, up to sign,
$$
 \sqrt5(z^2+3),\quad \sqrt5,\quad 2d(z^2+2),\quad \sqrt5(z^2+1)
$$
in the displayed order. At the possible common roots in $z^2$ the corresponding $F_L$ is 1. This proves disjointness outside the ramified prime. Consequently the square norm forces even valuations everywhere, including at the totally ramified prime by residue degree one. Class number one and unit signatures finish the justification.

Put $r=b+2c$, $t=b-2c$. Define
$$
 E:\ Y^2=X(X-r)(X-t),\qquad
 X=b+2z^2+2v,\quad Y=2zX .
$$
The two choices for $X$ have product $rt\ne0$. The inverse coordinate $\psi=Y/(2X)$ recovers $z$. The following identity for the invariant differential $\omega=dX/(2Y)$ will be useful:
$$
 d\psi/\omega=(X-rt/X)/2=2v.
$$

# 5. Rank bounds from two square classes

We use the standard full two-descent map [3,4]
$$
 E(K)/2E(K)\ \longrightarrow\ (K^\times/K^{\times2})^2,\qquad
 (X,Y)\longmapsto ([X],[X-r]).
$$
This map is injective. One may exchange $r,t$. At a zero coordinate replace the zero factor by the product of the other two and at infinity use $(1,1)$. These conventions follow from the chord law and the criterion that a point is twice a point over $K$ precisely when all three differences are squares. Since the curve has full rational two-torsion, an image of size at most eight gives rank at most one, and size at most four gives rank zero.

All $r,t$ are totally positive. Thus $X$ is totally positive away from its zeros. The first class is supported only at primes of $rt$, and the second only at primes of $r(r-t)$. Indeed negative valuations of $X$ are even and away from those primes a vanishing factor is isolated. We give the counts below. The formulas also cover two-torsion using the displayed convention.

## The cubic fields

**Index 7.** Here $r=(h+k)^2,t=(h-k)^2$ have norms 1 and 49 and $r-t=4hk$. At the prime above 7 a positive odd valuation of $X$ would have to be one since $v(t)=2$. In that case $(X-t)/X$ reduces to one, while $X-r$ reduces to a negative square, a nonsquare in $\mathbb F_7$. This contradicts the curve equation. Thus $X$ is square. At 2, if $X-r$ has positive valuation then it has valuation at least two since both entries are squares and 2 is inert. The same holds for $X-t$. As their difference has valuation two, both valuations are even by the equation. So $[X-r]$ is a unit class, giving at most eight choices.

**Indices 14 and 18.** Here $r=A(1+h)^2$ and $t=A(1-h)^2$. Their norms are $(7,7)$ and $(27,3)$ respectively. The element $A$ generates the prime above 7 or 3. Hence $[X]$ is 1 or $[A]$. Adding $(r,0)$ if necessary normalizes it to 1. In this kernel write $X=a^2$. Let $B=X-r$, $C_0=X-t$. Then $B,C_0$ must have equal square classes, and $B$ is supported up to squares at 2 and $A$.

Here is a finite dyadic check. In the integral case run through $a$ modulo 8. Each of $r,t$ is the negative of a unit square modulo four, so neither difference can have valuation greater than one. For instance if the residues of the two squares agree modulo two, the squares agree modulo four and their sum has valuation one. Thus $a^2$ modulo 16 suffices. In the pole case divide both differences by $X$, using $1/a=2u$ with $u$ integral. Run through $u$ modulo 8. In either case compare the valuation parities and compare the two unit parts up to a unit square modulo eight. These are necessary tests for a square quotient. Compare $B$ in the same way against the 32 candidates
$$
 (-1)^i h^j k^l A^m 2^e,\qquad i,j,l,m,e\in\{0,1\}.
$$
The surviving classes are represented by

| $L$ | Candidates |
|---|---|
| 14 | $1,-A,hk,-Ahk$ |
| 18 | $1,-A,-k,Ak$ |

The identity and $(0,0)$ give $1,-A$ directly. The kernel has size at most four and the full image at most eight. The accompanying checker implements this enumeration using coefficient arithmetic only.

## The quadratic fields

For the following calculations use these roots. We choose the second coordinate individually.

| $L$ | $r$ | $t$ | second coordinate $B$ |
|---|---|---|---|
| 15 | $3(2+\phi)$ | $\phi^{-2}$ | $X-t$ |
| 20 | $2(2+\phi)$ | $2\phi^{-2}$ | $X-t$ |
| 24 | $3(2+d)$ | $2-d$ | $X-t$ |
| 30 | $3\phi^2$ | $3-\phi$ | $X-r$ |

In all rows $r-t=4c$ with $c$ a unit. The first class is generated by $[r],[t]$ except possibly at 15. This follows from total positivity and the support of $rt$, using that $2+\phi$ generates the prime at 5, $2-d$ generates the prime at 2 in $\mathbb Q(d)$, and 3 is inert in both fields. These generators come from two-torsion. In the kernel we have $X=a^2$.

* At 20 and 24, $r,t$ both have valuation one at the unique prime above two. If $X$ has positive valuation, both differences have valuation one. Their quotient differs from one by an element of valuation one at 20 or three at 24. This is impossible for a square. In the latter field, if $u\equiv1$ modulo $d$ then $v_d(u^2-1)$ is two or at least four, by factoring. Consequently $B$ has even valuation at two. It is a unit up to squares. At 20 use the prime at 5, and at 24 use the prime at 3. Here $r$ has valuation one and $t$ is a unit. Positive valuation of the square $X$ is impossible since $X-r$ would have valuation one. Otherwise $(X-r)/X$ is a local square, so $B$ is a local square. This excludes the fundamental unit factor. Indeed $\phi\equiv3$ in $\mathbb F_5$, and $1+d$ has nonsquare norm in $\mathbb F_3$. Only $\pm1$ remain.
* At 30, $B$ can have odd valuation only at 2 and 3. At 2 the valuation is even. If one difference has valuation one, both do, and their quotient differs from one by an element of valuation one. If both have valuation at least two, their minimum is two and their parities agree. At 3 the same reasoning as at 20 with its prime above 5 excludes positive valuation of $X$ and shows that $B$ is locally square. Since $\phi$ has norm $-1$ modulo 3, only $\pm1$ remain.
* At 15, $[X]$ is generated by $[3]$ and $[2+\phi]$. Modulo the class of $r$ we need only exclude $X=3a^2$. For integral $a$ at 2 the differences have valuation at most one, since $t$ is a unit square and $r\equiv t\bmod4$. For each of the 64 values of $a$ modulo 8, $3(X-r)(X-t)$ fails the test of having even valuation and square unit part modulo 8. For a pole put $1/a=2u$. The same test fails on $3(1-12ru^2)(1-12tu^2)$ for every $u$ modulo 8. This suffices since multiplying the normalized differences by squares does not affect the test. With $X$ now normalized to a square, $B$ has even valuation at 2 as at 30, and no other prime is in its support up to squares. It is locally square at 3. For $v_3(X)\le0$ use $(X-r)/X$, and otherwise use $B\equiv-t$ modulo 3. Again only $\pm1$ remain.


Thus the image sizes at 15, 20, 24 and 30 are at most $4,8,8,8$. At 15 the curve has rank zero. Good reductions at the inert primes 7 and 13 have 48 and 160 points. Hence torsion has order dividing 16. No nonzero point of order two is divisible by two. The points at $X=0,r$ have nontrivial first class and the point at $X=t$ has second class $[t(t-r)]=[-1]$. Thus only two-torsion and infinity occur, excluding $z>0$.

# 6. One local direction

Here is the local argument for the remaining curves. Let $p$ be an odd inert prime of good reduction. Write $Z=-X/Y$ at infinity. For a point $G$ and a positive integer $m$ suppose that $mG$ reduces to infinity and
$$
 Z(mG)/p\equiv \lambda\ne0\pmod p.
$$
The formal logarithm on the kernel of reduction is an injective homomorphism into $p\mathcal O_{K_p}$, and agrees with $Z$ to first order [4, Chapter IV]. Hence $G$ has infinite order. Since the rank is at most one, any nonzero point $S$ in that kernel has logarithm a rational multiple of $\log(mG)$. Indeed integer multiples agree up to torsion, which disappears on multiplying by its order. Consequently the leading residue of $Z(S)$ after removing the power of $p$ is a nonzero $\mathbb F_p$-multiple of $\lambda$. This needs no generator or saturation computation.

For finite $z$ integral at $p$, $v$ is integral there. In our tests the two choices of $v$ are distinct modulo $p$, and $rt$ is a unit. Let $R$ be a known point above the same residue, choosing the matching sign. For another lift $R+S$ the linear coefficient of $\psi(R+S)-\psi(R)$ in $Z(S)$ is $2v(R)$ by §4. The expansion is integral by good reduction and the unit denominator. If $\lambda v(R)$ lies outside $\mathbb F_p$, this difference cannot be rational for $S\ne0$. Thus the known lift is unique among points with rational $\psi$ in that residue disk.

If $z$ has a pole, choose the sign of $v$ giving a pole of $X$. This is possible by $X=b+2z^2\pm2v$ and the product $rt$. The point reduces to infinity with $Z=-1/(2z)$ rational. This fails when $\lambda\notin\mathbb F_p$. We will use one more digit when necessary.

## The finite data

Use the following points on the models of §4, with $s=\sqrt5$. The entries $(p,m)$ specify a good inert prime and a multiple reducing to infinity. Values of $\lambda$ are shown modulo $p$ unless indicated.

| $L$ | $G=(X,Y)$ | $(p,m)$ | $Z(mG)/p$ |
|---|---|---|---|
| 7 | $X=6h^2-5h-3,\ Y=4X$ | $(3,8)$ | $2h^2+h+2$ |
| 14 | $(16-4h-7h^2,20h^2+11h-45)$ | $(3,3)$ | $2h^2+h+2$ |
| 18 | $X=3h^2+3h,\ Y=X$ | $(7,30)$ | $2h^2+5h+2$ |
| 20 | $((3-s)/2,1)$ | $(3,3)$ | $5+3s\bmod9$ |
| 24 | $(1/2,1-d/4)$ | $(5,7)$ | $12+20d\bmod25$ |
| 30 | $X=(25+11s)/2,\ Y=4X$ | $(7,10)$ | $13+35s\bmod49$ |

These are short exact multiplication checks. The next table gives every finite possible residue of $z$ from the rational square test, and known lifts $(z,v)$ up to independent signs. The extra residue in row 24 is treated below.

| $L$ | residues of $z$ | Known lifts |
|---|---|---|
| 7 | $0,\pm1$ | $(0,c),(2,3h^2-2h-7)$ |
| 14 | $0$ | $(0,c)$ |
| 18 | $\pm3$ | $(1/2,3h^2/2+h-9/4)$ |
| 20 | $0$ | $(0,c)$ |
| 24 | $0,\pm1$ | $(0,c)$ |
| 30 | $0,\pm2$ | $(0,c),(2,(1+5s)/2)$ |

For each listed lift $\lambda v$ has a nonconstant coefficient modulo $p$. For example, at 7 and $z=2$ it is $2h$ modulo 3. The first three rows also exclude poles immediately. For the last three use the formal logarithm for $E:Y^2=X^3+a_2 X^2+a_4 X$,
$$
 \log(Z)=Z+(a_2/3)Z^3+O(Z^5).
$$
Indeed $\omega=(1+a_2Z^2+\cdots)dZ$ has even integral expansion. At valuation at least one the terms of degree $j\ge5$ after dividing by $Z$ have valuation at least $j-1-v_p(j)\ge2$. Thus at 5 and 7 the normalized logarithm agrees with normalized $Z$ modulo $p^2$. At 3 in row 20, $a_2=-8$ is rational and both a rational $Z$ and the tabulated $Z(mG)$ have rational leading coefficient. The cubic term after normalization changes only the rational coefficient modulo nine. In all three rows the normalized logarithm of $mG$ has a nonzero irrational coefficient modulo $p^2$, whereas a rational parameter in $p\mathbb Z_p$ cannot. Multiplication by a rational $p$-adic unit preserves this distinction. This excludes every pole.

## The remaining residue at 24

We use a small Mordell–Weil sieve [5]. Suppose $z\equiv\pm1\bmod5$. Put $u=z^2+2$, so $y^2=u^4-4u^2+1$. The same construction as §4 gives a rational point
$$
 X=-4+2u^2+2y,\quad Y=2uX,\qquad
 E_0:\ Y^2=X(X+2)(X+6).
$$
The rank is at most one. To detail the descent used here and in §7, for $Y^2=X(X^2+aX+b)$ the two-isogenous model has coefficients $-2a,a^2-4b$. On each curve take the image of the $X$-coordinate in square classes, with $b$ at $(0,0)$ and 1 at infinity. The product of the image sizes is $2^{2+\mathrm{rank}}$ by two-isogeny descent [3]. Classes are supported at $b$ and a representative $e$ must allow
$$
 N^2=e A^4+a A^2 B^2+(b/e)B^4
$$
by substituting $X=e(A/B)^2$. The first image has size at most eight, being supported on $-1,2,3$. The dual has coefficients $-16,16$ and requires positive classes. The only other possibility 2 gives $2A^4-16A^2B^2+8B^4$ of valuation one or three for coprime $A,B$, impossible.

Use $G=(2,8)$, and let $T$ range over infinity and the points with $X=0,-2,-6$. These exhaust torsion by reduction at 5 and 7, with orders 8 and 12. The class 2 of $G$ differs from all four torsion classes $1,3,-2,-6$. Thus $G$ has odd index modulo torsion in the rank-one group. For simultaneous reduction at 5, 11 and 19 every point can therefore be represented by the same $jG+T$ with $j$ modulo eight. Indeed all three groups have exponent dividing eight, so one can invert the odd index modulo eight.

At 5 require $Y/(2X)-2=1$. At 11 and 19 require this quantity to be a square, allowing zero. For the latter two tests allow infinity and $(0,0)$ as well, to include poles. The table lists the surviving $j$ modulo eight after each successive test.

| through | $O$ | $(0,0)$ | $(-2,0)$ | $(-6,0)$ |
|---|---|---|---|---|
| 5 | 3,7 | 1,5 | 3,7 | 1,5 |
| 11 | 3 | 5 | 7 | 1 |
| 19 | none | none | none | none |

This proves the required exclusion. Combining the tables, the positive rational solutions for the eight rows occur just for $z=2$ at 7 and 30 and $z=1/2$ at 18.

# 7. Powers of two

This section also proves a slightly broader claim. Use any coprime $P>0,C\ne0$ with $P^2+4C>0$ in $U_{n+2}=P U_{n+1}+C U_n$. At every $n=2^a$ with $a\ge5$ a primitive divisor of odd multiplicity exists. At 16 the same holds if $P$ is odd or if $C$ is a positive square.

Put $j=n/8$ and $u=V_j/C^{j/2}$. Then $|u|>2$ by the distinct absolute values of the real roots, and
$$
 A_n=V_{4j}=C^{2j}(u^4-4u^2+2).
$$
Every odd divisor prime is primitive. For $P$ odd the trace at these powers of two is odd by doubling. For $P$ even its valuation is one, also by doubling since then $C$ is odd.

**Odd trace.** A square gives $y^2=u^4-4u^2+2$, hence $(u^2,uy)$ on $Y^2=X(X^2-4X+2)$. The first image in two-isogeny descent is contained in $\{1,2\}$ by positivity. The dual has coefficients $8,8$ and contains the class 2. Class $-1$ would require a square $-A^4+8A^2 B^2-8B^4$, impossible modulo eight for odd $A$ and by valuation three for even $A$ with $B$ odd. This also eliminates $-2$. The rank is zero and reduction at 3 gives order two, an impossibility for $X=u^2$.

**Even trace.** For $n=16$ with $C=H^2$ use $\epsilon=1$ and $z=P/H$. For $n\ge32$ use $\epsilon=-1$ and $z=V_{j/2}/C^{j/4}$, so $|z|>2$. In both cases $u=z^2+2\epsilon$. Failure would give
$$
 y^2=2(u^4-4u^2+2)=2\,\mathrm{Norm}_{\mathbb Q(d)/\mathbb Q}(z^4+4\epsilon z^2+\eta),
 \qquad d=\sqrt2,\quad \eta=2+d.
$$
The two conjugates are positive since $(z^2+2\epsilon)^2>4$, and outside the prime at 2 the conjugates have disjoint supports after denominators are cleared. As $\eta$ has norm two and generates that prime, the same unit argument as §4 gives
$$
 v^2=(z^4+4\epsilon z^2+\eta)/\eta.
$$
Use the point
$$
 (X,Y)=(\eta z^2,\eta^2 z v),\qquad
 E_\epsilon:\ Y^2=X(X^2+4\epsilon\eta X+\eta^3).
$$

**Rank bound.** Use the two-isogeny formula of §6 over $\mathbb Q(d)$. For completeness, the coordinate class map has kernel the image of the dual isogeny. This follows by solving for an inverse image using the isogeny with first coordinate $X+a+b/X$ and the scaling by four on returning to the original model. The two compositions are doubling. Multiplying the two cokernel sizes and accounting for the order-two kernel of the dual gives $2^{2+\mathrm{rank}}$, whether or not there is additional rational two-torsion. Here the dual coefficients are $-8\epsilon\eta,4\eta^2(4-\eta)$. Both sets of classes are supported only at $d$. One of the two curves has negative coefficient $a$ and positive real roots of $X^2+aX+b$ at both embeddings. Its first coordinate is totally positive, giving at most the two classes $1,\eta$.

For the other curve, multiply the class by the torsion class $b$ if needed so that $v_d(X)$ is even. The valuation pairs $(v_d(a),v_d(b))$ are $(5,3)$ or $(7,7)$. In the first case $v_d(X)\ge2$ and in the second $v_d(X)\ge4$ would give odd valuation of the right side. Therefore $1+a/X+b/X^2$ is one modulo $d^3$. Its class is $[X]$. A dyadic unit square is 1 modulo $d^2$, so among the unit classes $\pm1,\pm(1+d)$ only $\pm1$ are possible. Before normalization there are at most four possibilities. The rank is at most one.

**A preliminary restriction for $\epsilon=1$.** Modulo 3 we must have $z=0$. First a pole is impossible since 2 is nonsquare modulo 3, and likewise at 5. If $z\equiv\pm1\bmod3$, then $u\equiv0$ there. At 5 a direct test gives $z=0,\pm1$, so $u\equiv\pm2$. Consider the rational point
$$
 (2u^2,2uy)\ \text{ on }\ Y^2=X(X^2-8X+8).
$$
The rank is at most one by two-isogeny descent. The first image is positive and supported at 2, and the dual has coefficients $16,32$. At both 3 and 5 the group has order six and $(8,8)$ has order six. The torsion has no factor three, by reduction at 7 of order eight. The maps from the rational group to the two cyclic quotients of order three are thus both surjective and have the same kernel, since the rational group modulo three has dimension at most one. But our point reduces at 3 to $(0,0)$ and at 5 to $\pm(8,8)$, a contradiction.

**Lifting at 3.** For $\epsilon=-1$ all three residues are covered by $z=0,\pm2$, each with $v=\pm1$. For $\epsilon=1$ only $z=0$ with $v=\pm1$ is needed. In either case there are no poles modulo 3. At nonzero residues use $z$ as local coordinate on the indicated branch. Its derivative relative to $\omega$ is $\eta v$. At the zero residue both signs reduce to the point $(0,0)$, so a little care is necessary. On the branch with $v\equiv1$ the coordinate $Y=\eta^2 zv$ has unit derivative at zero and gives an invertible integral local expansion. The same holds for the negative branch. Thus the argument of §6 applies at zero as well.

| $\epsilon$ | $G$ | $m$ | $Z(mG)/3\bmod3$ |
|---|---|---|---|
| $+1$ | $(-(1+d)^2,(1+d)^2)$ | 7 | $2+d$ |
| $-1$ | $(4\eta,2\eta^2)$ | 14 | $d$ |

In both cases multiplying the last column by $\eta$ gives an element outside $\mathbb F_3$. Therefore the listed lifts are the only possible rational $z$. None is in the required range. This finishes the powers of two.

# 8. Returning to the indices

If $z=2$, the reduced denominator forces $H=1$. For odd $w\ge3$, $V_w\ge V_3=P^3+3P\ge4$ by the positive recurrence. Thus $w=1,P=2$. If $z=1/2$, $H^w=2$ forces $w=1,H=2$ and $P=1$. In the three exceptional triples of §1, $A_7=13^2$, $A_{18}=19^2$ and $A_{30}=31^2$ respectively. A primitive divisor occurs only in $A_n$, so these really are exceptions.

**Consequence conditional on the older Pell comparison.** For positive coprime $t,H$ with $t^2+H^2=2s^2$, put $P=2t$. The earlier comparison in *Even Lucas parameters on the Pell conic*, assertion A, leaves only powers of two from 16, index 7 and $30\cdot3^i5^j$. The result here handles those rows without any comparison. If the rest of assertion A holds, the only failures above two on the entire conic are 7 and 30 in the classical Pell sequence. This last inference retains the older manuscript's review obligations.

# References and scope

1. A. Granville, *Primitive prime factors in second-order linear recurrence sequences*, §7, [arXiv:1212.6306](https://arxiv.org/abs/1212.6306).
2. N. Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. **562** (2003), 27–49.
3. J. H. Silverman and J. Tate, *Rational Points on Elliptic Curves*, 2nd ed., Springer, 2015, chapter on finitely generated groups and descent.
4. J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, Chapters IV, VII and VIII.
5. N. Bruin and M. Stoll, *The Mordell–Weil sieve: proving non-existence of rational points on curves*, LMS J. Comput. Math. **13** (2010), 272–306.
6. A. Bremner and N. Tzanakis, *On squares in Lucas sequences*, [doi:10.1016/j.jnt.2006.10.007](https://doi.org/10.1016/j.jnt.2006.10.007). Their work on entire terms uses related elliptic Chabauty methods. In particular they show there are infinitely many coprime parameter pairs with $U_7$ square when $Q$ is unrestricted. Here $Q=-H^2$ is essential.

These are standard methods. The proposed contribution is the classification and its explicit certificates. We have not established priority for the individual curves or for the combined statement. The project used Astra 6.3 extensively. ChatGPT and Codex assisted with the additional mathematical derivations, checks and writing. The accompanying programs verify specified finite calculations. This is a human-readable research draft, with no claim of peer review or of a complete Lean proof.
