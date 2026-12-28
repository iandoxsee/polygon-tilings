---
title: "One cyclotomic sign test for odd Lucas coefficients"
author: "Ian Doxsee"
subtitle: "A proposed simplification and a finite certificate"
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. The calculation a reviewer can isolate

Let $P>0$ and $C$ be odd coprime integers with $P^2+4C>0$. Write $U_0=0,U_1=1$, $U_{j+2}=P U_{j+1}+C U_j$. Thus $Q=-C$ in standard Lucas notation. Let $N=2^a m$ with $m>3$ odd. A primitive divisor is a prime of $U_N$ absent from earlier positive terms and not dividing $P^2+4C$. We ask for one with odd valuation.

For $m\nmid h$, put
$$
 J_m(h)=\sum_{\substack{m/6<j<m/2\\(j,m)=1}}
             \left\lfloor\frac{jh}{m}\right\rfloor \pmod2 .
$$
This letter denotes only this floor sum here. Let $q$ be the largest prime of $m$, $d=m/q^{v_q(m)}$, and write $\chi_q(u)=0,1$ according as $u$ is a square or a nonsquare modulo $q$, for $q\nmid u$.

**Proposed necessary condition.** If there is no primitive divisor of odd multiplicity then for some fixed $\epsilon\in\{0,1\}$,
$$
 J_m(hu)-J_m(h)=\epsilon [d\mid h]\,\chi_q(u)
 \qquad(m\nmid h,\ u\text{ odd},\ (u,m)=1).                    \tag{1}
$$
Here brackets denote indicators. The value $\epsilon=1$ requires $2^a d\mid q-1$ or $2^a d\mid q+1$, an odd valuation of $q$ in the cyclotomic factor, and one of the following cases:
$$
 (a=0,\ C\equiv1\bmod4),\quad(a=1,\ C\equiv3\bmod4),\quad a\ge2.
$$

**Why useful?** Put $h=1$. If $m$ has two different prime divisors, a single odd $u$ coprime to $m$ with $J_m(u)=1$ suffices for every pair $P,C$ and every $a$. At prime powers also rule out the possibility that $J_m$ is the Legendre character in additive notation. The proof of (1) uses no principal ideal hypothesis and no modular function. In §5 we separate the dependencies needed for the proposed unbounded result.

**Example.** At $m=25$ the terms come from $j=6,7,8,9,11,12$. The sum at 3 is odd. At 7 it is even, although 7 is a nonsquare modulo 5. Thus (1) fails for either value of $\epsilon$. This covers indices 25 and 50 together, as well as all their doublings. We will see how this also covers higher powers of five. This argument is specifically for odd coefficients.

# 2. Locating the possible prime ideal

Write $\alpha,\beta$ for the roots of $X^2-PX-C$, $V_j=\alpha^j+\beta^j$ and $A_N=\Phi_N(\alpha,\beta)$ for the homogeneous cyclotomic factor. Let $\zeta=e^{2\pi i/m},\ \xi=\zeta+\zeta^{-1}$ and $K=\mathbb Q(\xi)$. Its integers are $\mathbb Z[\xi]$. Define $B\in K$ by

| index | $B$ |
|---|---|
| $a=0$ | $P^2+C(2+\xi)$ |
| $a=1$ | $P^2+C(2-\xi)$ |
| $a\ge2$, $r=2^{a-1}$ | $V_r^2-C^r(2-\xi)$ |

Pairing opposite exponents in the cyclotomic product gives $\mathrm{Norm}_{K/\mathbb Q} B=A_N$. For $a\ge2$ use $\Phi_m(\alpha^r,-\beta^r)$. All real conjugates of $B$ are positive. In the last row $V_r^2-4C^r=(P^2+4C)U_r^2>0$.

Each $B$ is a unit above two. In the last row $V_r$ is odd by doubling. In every row a zero modulo two would force $\xi=1$, impossible since $\zeta$ still has order $m>3$. No prime above a divisor of $C$ occurs, by coprimality. At every rational prime $\ell$ dividing $A_N$, $B\equiv0$ fixes $\xi$ in $\mathbb F_\ell$ because its coefficient is invertible. Therefore there is exactly one prime ideal over $\ell$ dividing $B$, and its residue degree is one. Its valuation equals $v_\ell(A_N)$, even at ramified primes.

For $\ell\nmid N$ the reduction of $\alpha/\beta$ at a prime above $\ell$ has order $N$ if $\ell\mid A_N$. Thus $\ell$ is primitive and its valuation in $U_N$ equals that in $A_N$. For $\ell\mid N$ the order is $N/\ell^{v_\ell(N)}$ by reduction of cyclotomic polynomials. This order is one at coincident roots, and otherwise divides $\ell-1$ or $\ell+1$ by Frobenius. No smaller odd prime of $N$ can work, since a larger odd prime would have to divide one of these two integers. Consequently failure means
$$
 (B)=\mathfrak a^2\quad\text{or}\quad (B)=\mathfrak q\mathfrak a^2 ,
$$
where $\mathfrak q$ is above $q$ and has residue field $\mathbb F_q$. In the second case $2^a d\mid q\pm1$. The distinction between ideals and elements matters here.

# 3. A single real sign pattern

Set $L=\xi-1$ and $M=-1-\xi$. The element $L$ is a global unit since
$$
 L=\zeta^{-1}\frac{1+\zeta^3}{1+\zeta}
$$
and both roots of unity appearing after the plus signs have odd order greater than one. The element $M$ is a unit at two. Reducing the table modulo four gives $B\equiv L$ exactly in the three cases listed for $\epsilon=1$ and $B\equiv M$ otherwise. If $\sigma$ sends $\zeta$ to $\zeta^2$, then
$$
 \sigma(M)=1-\xi^2=LM .
$$
Use $W=B$ in the first case and $W=B\sigma(B)$ in the second. Thus $W$ is totally positive and congruent modulo four at two to $L$ times a unit square.

For any global unit $e$ the dyadic Hilbert symbols of $(W,e)$ and $(L,e)$ agree. Indeed a unit $1+4x$ gives a split or unramified quadratic extension locally, using $T^2-T-x$ with unit derivative modulo two, and all units are norms in that extension. At odd finite places the pairing of units is trivial. Apply Hilbert reciprocity to both pairs. At infinity only the places where $L$ and $e$ are both negative contribute. At odd places only the extra prime ideal in §2 and possibly its conjugate contribute. Hence the sign
$$
 \prod_{\tau:\ \tau(L)<0}\mathrm{sign}(\tau(e))
$$
is 1 for a square ideal. For the extra ideal it is the quadratic residue symbol of $e$ at $\mathfrak q$ when $B\equiv L$, and of $e\,\sigma^{-1}(e)$ there when $B\equiv M$. This also counts a repeated ideal twice if $\sigma$ fixes it.

Now choose the real cyclotomic unit
$$
 e_{h,u}=\zeta^{h(1-u)/2}\frac{1-\zeta^{hu}}{1-\zeta^h}.
$$
It is integral and invertible by geometric sums in both directions, since $u$ is a unit modulo $m$. At embedding $j$ its value is $\sin(\pi jhu/m)/\sin(\pi jh/m)$. Precisely the places with $m/6<j<m/2$ have negative $L$, using representatives $0<j<m/2$. Thus the sign on the left is the parity in (1).

If the extra prime occurs and $d\mid h$, reduction of the geometric sum gives $u$ for both $e_{h,u}$ and $\sigma^{-1}(e_{h,u})$ at $\mathfrak q$. Indeed $\zeta$ now has order $d$ in a residue field above $\mathfrak q$. Therefore only the $L$ case contributes $\chi_q(u)$.

If $d\nmid h$, put $h'=q^{v_q(m)}h$. Replacing $h$ by $h'$ acts by Frobenius on the reductions of both units, so the residue signs are unchanged. On the other hand $e_{h',u}$ belongs to the real subfield of conductor $d$ and the norm of $L$ down to that subfield is 1. To verify the norm, note $d>1$, $q>3$ and $q\equiv\pm1\bmod d$. For the degree-$s$ trace polynomial $D_s(x+x^{-1})=x^s+x^{-s}$ one has $D_s(1)=1$ for $s=q^i$. Over all $s$ lifts of a primitive $d$th root $\rho$, the product of $x+x^{-1}-1$ with $x^s=\rho$ is $\rho+\rho^{-1}-1$, by evaluating $D_s(T)-(\rho+\rho^{-1})$ at 1. The lifts that lack full $q$-part are obtained using $s/q$ and $\rho^{q^{-1}\bmod d}$ in place of $s,\rho$. Their product is the same because $q\equiv\pm1\bmod d$. Dividing gives the asserted norm, with the same embeddings in the real fields since $d$ is odd and greater than one. Thus the real sign product is 1 for $h'$ and hence for $h$. This proves (1).

# 4. A bounded test with no projective input

The companion program checks the necessary condition using $h=1$. It tries odd units $u$ until a contradiction is found or a specified search limit is reached. It reports every unresolved modulus, including any modulus where that limit is insufficient. The result of the extended run is recorded in the accompanying readme. Here is the complete arithmetic underlying the test.

For $u>0$ odd let $R_k(u)=\sum_{k/6<i<k/2}\lfloor iu/k\rfloor$. Inclusion and exclusion give
$$
 J_m(u)\equiv\sum_{s\mid\operatorname{rad}(m)}R_{m/s}(u)\pmod2,\qquad
 R_k(u)=\sum_{1\le j<u/2}\left(\lfloor k/2\rfloor-
 \max\{\lfloor k/6\rfloor,\lfloor(jk-1)/u\rfloor\}\right).
$$
The second formula counts the integer heights under each summand. Increasing $k$ by $12u$ preserves every term modulo two, allowing a small lookup table. For a prime power compare also to $\chi_q(u)$ by Euler's criterion. There is no enumeration of sequence parameters or of the exponent $a$.

**A useful extension of any finite range.** If $M\mid m$ has the same prime factors and $s=m/M$ is coprime to six, then $\mathrm{Norm}_{K_m/K_M} L_m=L_M$ where subscripts indicate the level. Indeed all $s$ lifts in the preceding product are now primitive. Take $h=sg$ in (1). The unit comes from $M$, and the norm gives exactly the same sign equation at $M$, with $d$ replaced by $M/q^{v_q(M)}$. Thus extra powers of primes above three can be arbitrary. When reducing a power of five of exponent at least two retain level 25.

In particular the explicit example in §1 proves (without any range check) the primitive odd-multiplicity assertion at every $2^a5^e$, $e\ge2$. At $m=5$ the value $J_5(3)=1$ forces the extra prime and the $L$ case. For $a\ge2$ the factor $V_r^4-5C^rV_r^2+5C^{2r}$ is 1 modulo 8, excluding five times a square. At $a=0$ the prime 5, if present, is new at 5 but can divide the discriminant. At $a=1$ the only possible failure is for $C\equiv3\bmod4$, and the test is whether $P^4+5P^2C+5C^2$ is square after removing all powers of 5.

# 5. How to use the older unbounded arguments

This section identifies exactly where unreviewed inputs from the companion manuscripts enter. Write F for *New prime divisors of odd multiplicity in the Fibonacci sequence* in the Fibonacci folder, and L for the first two-parameter Lucas draft. Section numbers below refer to those files. The independent calculations in §§1–4 stand without the results invoked here.

Write $m=3^b m_0$ with $3\nmid m_0$ and $n=\operatorname{rad}(m_0)$. Use §4 to reduce to $M=3^b n$. We may assume $n>1$ for the moment.

**One factor of three.** When $b=1$ the norm of $L_{3n}$ down to $K_n$ is
$$
 \frac{2+\xi_n}{\sigma_{3^{-1}}(L_n)}.
$$
Indeed $D_3(1)=-2$ and the missing lift has exponent $3^{-1}$ modulo $n$. The numerator is totally positive. On using $h=3g$ in the equation at $3n$, the real sign calculation therefore gives $J_n(3gu)-J_n(3g)$, by changing the embedding index. The right side is $\epsilon[n/q\mid g]\chi_q(u)$. Since multiplication by three permutes residues modulo $2n$, this is the same set of conditions as at level $n$. Odd unit classes modulo $2n$ have lifts prime to three.

**Comparison with the older floor sums.** For $b=0$ or $b\ge2$, put $M=3^b n$. Use any odd $x$ with $M\nmid x$, requiring $3\nmid x$ for $b\ge2$. Define
$$
 f_k(v)=\sum_{k/6<i\le k/3}
 \big(\lfloor vi/k\rfloor+\lfloor 2vi/k\rfloor\big)\pmod2.
$$
For odd $v$ coprime to $k$ this is $R_k(v)+[3\mid k]\lfloor v/3\rfloor$ modulo two by the elementary pairing of $i$ and $k-i$ in F II §1.

The following cancellation accounts for nonunit $x$. If $h=(x,k)$, $(h,6)=1$, $l=k/h$, $v=x/h$ and $u$ is an odd unit modulo $k$, then
$$
 R_k(xu)-R_k(x)\equiv R_l(vu)-R_l(v)\pmod2 .
$$
Indeed the difference of the two floor summands is even under reflection modulo two, periodic in $i$ with period $l$, and zero modulo two at multiples of $l$. For $h=6c+1$ shift the interval by $-cl$ and discard $2c$ whole periods. For $h=6c-1$ reflect about $3cl/2$ to get the complementary interval $(l/2,2cl+l/6)$, which gives the same answer. This also works for $l=1$.

For each $e\mid n$ put $h_e=(x,e)$ and $k_e=3^b e/h_e$. Inclusion and exclusion, followed by this cancellation, give
$$
 J_M(xu)-J_M(x)=H(xu)-H(x)
$$
where $H(x)$ is the sum over $e\mid n$ of $f_{k_e}(x/h_e)$ for $b=0$, or of $f_{k_e}(x/h_e)+f_{k_e/3}(x/h_e)$ for $b\ge2$. In the latter case the two endpoint corrections cancel. Only differences are needed. These are the affine values in F II §3 and F VI (6) for the composite and paired levels, respectively. At a single prime above three take $H=f_n$ when $b=0$.

**Inputs still required for the unbounded assertion.** The following list is deliberately separate from the reciprocity argument.

1. When $b\ge2$ and $n>1$, the reduced $d$ is divisible by three. Thus (1) gives $H(2x)=H(x)$ on positions prime to three, using odd lifts of twice the residue. F VII §§2–3 excludes this symmetry.
2. When $b=0$ (including the reduced $b=1$ case) and $n$ has at least two prime factors, the zero right side makes $H$ constant on each gcd class. F II §4 and F I exclude this. With $\epsilon=1$ the function is zero on units, since $H(1)=0$, and balanced with prescribed Legendre character on the class of gcd $n/q$. The four-equation argument of F V §3, as applied in L §5, excludes this. It uses $q\ge11$ since $n/q>1$ has a prime at least 5 dividing $q\pm1$.
3. When the reduced level is one prime $p>3$, $f_p$ is nonconstant and agrees with the Legendre character only at 5, by F II §5 and the four-term and Hasse argument in L §5. Thus only $m=5^e$ or $3\cdot5^e$ needs further attention. Section 4 deals with the former. For the latter, $2^a3\mid 5\pm1$ requires $a=0,1$. With $X=V_{5^{e-1}}$ and $Y=C^{5^{e-1}}$ the two factors are
$$
 X^8+9X^6Y+26X^4Y^2+24X^2Y^3+Y^4,\quad
 X^8+7X^6Y+14X^4Y^2+8X^2Y^3+Y^4.
$$
Both are 1 modulo 3 for coprime $X,Y$, excluding five times a square.

**Remaining small supports.** For $m=3^b,\ b\ge2$, $J_m(5)=1$ and $J_m(-1)=0$. Indeed count integers prime to three in $(m/5,2m/5)$ for the first assertion. The count is $\lfloor2m/5\rfloor-\lfloor m/5\rfloor-\lfloor2m/15\rfloor+\lfloor m/15\rfloor$, odd by $m\bmod30\in\{3,9,27,21\}$. For the second, the number of units in $(m/6,m/2)$ is $2\cdot3^{b-2}$. This contradicts both options in (1).

The excluded small levels $m=1,3$ have elementary tests. At powers of two from four onwards the factor $V_{2^{a-1}}$ is 3 modulo 4. At $3\cdot2^a$ with $a\ge2$ the factor $V_{2^{a-1}}^2-3C^{2^{a-1}}$ is 6 modulo 8. After removing 2 only an old 3 could obstruct the conclusion and only when $a=2$. For $C\equiv3\bmod4$ the elementary conic calculation in the second Lucas draft §7 excludes $A_{12}=6y^2$. At 3 and 6 test the factors directly.

With the stated inputs this recovers the proposed classifications for **first appearances** (allowing discriminant primes), leaving possible failures at 6 and 12 for $C\equiv1\bmod4$, and 3, 6 and 10 for $C\equiv3\bmod4$. For the stricter primitive convention check index 5 separately as in §4 and also exclude discriminant primes at 3. The long-range projective arguments and the bridge above merit independent review.

# Sources and status

The standard background is the ring of integers and Galois action for maximal real cyclotomic fields (L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed.), and the local norm criterion and global product formula for quadratic Hilbert symbols (J. Neukirch, *Algebraic Number Theory*, Chapters V and VI). For the question see A. Granville, *Primitive prime factors in second-order linear recurrence sequences*, §7, [arXiv:1212.6306](https://arxiv.org/abs/1212.6306).

The project used Astra 6.3 extensively, with additional ChatGPT and Codex assistance for exploration, derivation, checks and writing. This is a proposed proof simplification for external review. Computations verify only their stated ranges and the existing Lean files do not formalize this reciprocity argument.
