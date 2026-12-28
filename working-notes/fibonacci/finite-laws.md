---
title: "From interval signs to path cancellation"
subtitle: "An elementary four-term identity and a guide to the Lean proof"
author: "Ian Doxsee · Research supplement for review"
geometry: margin=0.88in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. A four-term identity without Fourier analysis

The [manuscript](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/fibonacci/unrestricted.pdf) turns a possible failure of the primitive-divisor assertion into a restriction on signs. This note explains how the finite argument carries that restriction to equation (8). A useful part stands on its own. It holds for every positive odd $v$ and every pair of integers $c,d$, even when they have a common factor with $v$.

Write $A(x)=\{x\}-1/2$ except that $A(x)=0$ at integers. Put
$$
 D_v(c,d)=v\sum_{i\bmod v} A(ci/v) A(di/v),\qquad
 \Delta_v(c,d)=D_v(c,d)-D_v(c,2d).
$$
The four sums below are related because doubling permutes the residues and taking a difference leaves only three quadratic moments. We use $\Delta_v$ for twice the manuscript's $U_v^*$. Put $w=c-d$ and
$$
 E_v=\Delta_v(c,d)+\Delta_v(d,c)+\Delta_v(w,d)-\Delta_v(w,c).
$$
Then
$$
 \boxed{24 E_v=2\gcd(v,w)^2-\gcd(v,c)^2-\gcd(v,d)^2.}
$$

**Why a gcd appears.** Write $P(x)=\{x\}(1-\{x\})$ and $u(x)=A(2x)-A(x)$. At odd denominators, $u(x)$ is the unique representative of $x$ modulo one strictly between $-1/2$ and $1/2$. Checking the two halves of a period and the integer case gives $2u(x)^2=2P(x)-P(2x)$. For $t=u(x)-u(y)$ we have $-1<t<1$ and $t\equiv x-y\bmod1$. Splitting at zero gives
$$
 2tA(x-y)=t^2-P(x-y).
$$
Take $x=ci/v$ and $y=di/v$. The summand in $E_v/v$ is
$-A(x)u(y)-A(y)u(x)+t A(x-y)$. Multiplying by four and using the two identities gives
$$
 \begin{aligned}
  &2P(x)+2P(y)-P(2x)-P(2y)-2P(x-y)\\
  &\qquad +4\big(A(x)A(y)-A(2x)A(2y)\big).
 \end{aligned}
$$
Doubling permutes the residues, so the last line disappears on summation. With $g=\gcd(v,c)$, the fractions $\{ci/v\}$ run through the grid of denominator $v/g$ exactly $g$ times. Summing the quadratic gives
$6v\sum_i P(ci/v)=v^2-g^2$. Substituting the three grid sums proves the formula, including cases where one argument vanishes.

\newpage

# 2. How the correction disappears

Let $k$ be odd with at least two distinct prime factors. Define
$$
 F_k(c,d)=k\sum_{v\mid k}\mu(k/v)\Delta_v(c,d).
$$
For $\gcd(c,d,k)=1$ this is an even integer by the single-level parity and inclusion–exclusion argument in Section 4, formalized in `LeafParity` and `TransferBits`. The bit $j_k(c,d)$ is the parity of $F_k(c,d)/2$ because $k$ is odd. Extend the bit by zero on all other pairs.

**A stronger divisibility.** Each alternating sum
$\sum_{v\mid k}\mu(k/v)\gcd(v,n)^2$ is divisible by 64. To see why, choose two distinct primes $p,q$ of $k$ and fix all other prime choices. Write $v$ for the smallest of the four levels and $g=\gcd(v,n)$. Changing $v$ to $pv$ multiplies $g$ by $r_p$, either $1$ or $p$. The choice depends only on the $p$-part, so adjoining $q$ leaves it unchanged. The four terms give, up to sign,
$$
 g^2(r_p^2-1)(r_q^2-1).
$$
Each parenthesis contributes a factor of eight. This works even when $p$ or $q$ already divides $v$. The exact identity on page one therefore implies
$$
 8\mid F_k(c,d)+F_k(d,c)+F_k(w,d)-F_k(w,c)
$$
for primitive pairs, since $24$ contains precisely three factors of two. Halving and reducing modulo two gives (3). All four pairs have the same three-way gcd, so extension by zero preserves the law.

**A small check.** Take $k=21$, $c=3$ and $d=1$. The numbers in the middle row are $21(\Delta_{21}-\Delta_7-\Delta_3+\Delta_1)$ for each pair.
$$
\begin{array}{c|rrrr}
 & (3,1)&(1,3)&(2,1)&(2,3)\\ \hline
 F_{21}&126&84&-336&-126\\
 F_{21}/2&63&42&-168&-63\\
 j_{21}&1&0&0&1
\end{array}
$$
The last row has an even number of ones. The signed integer sum in this example is zero. To see that sixteen need not divide the sum, take $k=15$, $c=0$, $d=1$. The signed sum is $-120$ by the exact identity.

**Moving a factor.** The [companion note](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/fibonacci/factor-move.pdf) proves the move for one prime. Write the second coordinate as $rb$ with $r=1$ or $3$ and $3\nmid b$. If $p\mid\gcd(b,L)$ is simple in $L=pM$, choose $y$ with $py\equiv b\bmod L$ and $p\nmid y$, adding $M$ if necessary. The move replaces $b$ by $y$. Since $\gcd(b,L)=p\gcd(y,L)$, iteration terminates. A final scaling makes the second coordinate $r$.

\newpage

# 3. What the endpoint theorems say

Let $J_k(s)$ be the parity of the sum of $\lfloor si/k\rfloor$ over $k/6<i<k/2$ with $\gcd(i,k)=1$. In the following tests $s$ is odd, $3\nmid s$, $k\nmid s$, and $u$ ranges over positive integers coprime to $6k$. These are the tests of (1) needed in this proof.

* **Adjoined level.** Take $k=dq$ odd and squarefree with $3\nmid k$, $d>1$, $q\ge7$ prime. Put $L=3k$. Assume $J_k(su)=J_k(s)$ for all tests, or assume the difference is $[d\mid s]\chi_q(u)$ throughout, with $\chi_q$ the additive quadratic-character bit. The latter alternative is ruled out in Lean. The proof lifts residues by the Chinese remainder theorem, derives (7) from the four-term law and obtains the contradiction over the field of $q$ elements.
* **Paired levels.** Put $L=3k$ with $3\mid k$. Require $L$ odd with a prime besides three and all primes other than three simple. Assume the invariance test at $L$. The exceptional term of (1) vanishes on the required arguments when its divisor contains three.

**From the interval to a pair.** For $0<i<v/2$, $3u(i/v)-u(3i/v)$ is the indicator of $6i>v$. Pairing opposite indices gives
$$
 \Delta_v(s,3)-3\Delta_v(s,1)=2v\sum_{v/6<i<v/2}A(si/v).
$$
Weight by $\mu(k/v)k/v$ and sum. Inclusion–exclusion leaves exactly the units. Subtract the value at $s=1$. The constant cancels, and $s-1$ even leaves just $J_k(s)$ after clearing odd denominators and taking the half difference modulo two. In the paired branch the base bit at 1 vanishes by the diagonal law. In the adjoined branch the unrestricted sum of $i-v/2$ on the interval is $-2h^2$ for $v=6h\pm1$, hence even after sieving.

**From pairs to paths.** For any reduced endpoint $a/C$ with $C>0$ and $L\mid C$, Lean constructs a determinant-one path from $(1,0)$ with alternating numerator parity. Write $Y_j$ for the sum over edges of $T_j(c,d)=\sum_{v\mid j}\mu(j/v)D_v(c,d)$ on consecutive denominators, and $Y'_j$ for the halved fractions in lowest terms. With $X_j=Y_j-Y'_j$, the two conclusions are respectively
$$
 LX_L\in4\mathbb Z,\qquad L(X_L-X_k)\in4\mathbb Z.
$$
The cancellation is local. Edges away from multiples of three have zero combined bit. At an interior multiple of three, the neighboring denominators sum to a multiple of the middle denominator by the two determinant equations. The shear rule and sign symmetry then make the two incident bits equal. Alternation of numerator parity puts the common vertex in the same argument of both bits. The endpoints give zero.

This is (8) with an odd denominator cleared. See `BuildPath.adjoined` and `BuildPath.paired`. The sign input from reciprocity, passage to these levels, and subsequent modular argument still require separate proofs. The unrestricted Lucas theorem remains a research proposal.

\newpage

# 4. From the path identity to (11)

Lean proves (10) on both the original and halved paths for all divisors of $L$. For a path of $h$ edges to $a/C$, the single-level formula in question is
$$
\begin{aligned}
12\sum_i D_v(c_{i-1},c_i)={}&
 12\big[v s(a,C/v)-v^2s(a,C)\big]+3v(v-1)(h-1)\\
 &+\sum_{i=1}^{h-1} b_i\big[\gcd(v,c_i)^2-v^2\big],
\end{aligned}
$$
where $s(a,n)=D_n(a,1)/n$ and $b_i$ is the determinant of the two columns flanking column $i$, taken in order. This determinant gives $c_{i-1}+c_{i+1}=b_i c_i$. The [finite proof](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/fibonacci/finite-path.pdf) evaluates a cubic difference in two ways to prove a reciprocity formula. The determinant condition converts it to an edge identity. Intermediate terms cancel on summation. Only at the final denominator do we need $v\mid C$.

Write $R_k(a,C)$ for $-12$ times the sum of the first bracket over $v\mid k$ with weights $\mu(k/v)$. For odd $a$, let $P_k=R_k(a,C)-R_k(a,2C)$. The two paths have the same length. Each weighted interior correction is divisible by 64 by the argument on page two, using $n=0$ for the $v^2$ term. Subtracting gives
$$
 P_k+12X_k\in64\mathbb Z.
$$
Thus (8) gives $LP_L\in16\mathbb Z$ or $L(P_L-P_k)\in16\mathbb Z$. To cancel $L$ it suffices to know integrality.

**A finite integrality check.** Let $n>0$, $a$ odd and $\gcd(a,n)=1$. Set $A_i=A(i/n)$ and $z_i=a A_i-A_{ai}$. Both $z_i$ and $2nA_i$ are integers, including at $i=0$. From the quadratic moment on page one, or a sum of squares, $12D_n(1,1)=(n-1)(n-2)$. Consequently
$$
 M_n=12D_n(a,1)=a(n-1)(n-2)-6\sum_i z_i(2nA_i)
$$
is integral. Squaring $z_i$ and summing, using the permutation $i\mapsto ai$, gives
$$
 2(aM_n-a^2-1)=n\left[(a^2+1)(n-3)-12\sum_i z_i^2\right].
$$
The bracket is even because $a$ is odd. Hence $aM_n\equiv a^2+1\bmod n$, including even $n$. For $m=C/v$, subtraction gives $m\mid M_C-M_m$ by coprimality. Each summand of $R_k$ before the Möbius weight is $v(M_C-M_m)/m$, an integer. The same holds at $2C$. Since $L$ is odd, we conclude (11).

The theorems in `SignPeriod` take the sign and level conditions on page three and a reduced endpoint with odd numerator and positive denominator divisible by $L$. They prove (11) directly.

**Check without the sign assumption.** At $(L,a,C)=(105,211,1680)$ the script constructs 42 edges and finds $P_L=58632$. At $(45,271,630)$ it constructs 20 edges and finds $P_L-P_{15}=-648$. Both give 8 modulo 16. Lean independently evaluates both periods by Euclidean division and reciprocity. It rules out the sign tests at 35 and 45. The argument at general levels still needs a uniform contradiction.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, exposition, code and Lean proofs.
