---
title: "The weighted path identity by finite differences"
subtitle: "An alternative proof of equation (10) and its consequence (9)"
author: "Ian Doxsee · Research supplement for review"
geometry: margin=0.9in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. Statement

The aim is to convert a sum along a path of fractions to a sum at its endpoint. We prove an identity on a **single edge** using finite differences of a cubic polynomial. Summing over successive edges cancels all the intermediate Dedekind sums. The proof works at even and odd levels and identifies an extra endpoint term when the level fails to divide the final denominator.

Write $A(t)=\{t\}-1/2$ off the integers and $A(t)=0$ on the integers. For $n>0$ define

$$
 S(r,s;n)=\sum_{j\bmod n} A(rj/n)A(sj/n),\qquad
 s(r,n)=S(1,r;n),\qquad D_v(c,d)=vS(c,d;v).
$$

Let $u_i=(a_i,c_i)$ be integer columns for $0\le i\le h$, with $h\ge1$,
$u_0=(1,0)$, $u_h=(a,C)$, $c_i>0$ for $i\ge1$, and
$\det(u_{i-1},u_i)=1$. Hence $c_1=1$, and $u_{i-1}+u_{i+1}=b_i u_i$ for an integer $b_i$ at each interior vertex, by expansion in the unimodular basis $u_{i-1},u_i$.

For any $v>0$, let $g_c=\gcd(c,v)$, $e_c=g_c^2-v^2$, and set

$$
 F_v(a,c)=12v\left(s\left(a\frac{v}{g_c},\frac{c}{g_c}\right)-v s(a,c)\right)
 \qquad(c>0).
$$

**Path formula.** The exact identity is

$$
\begin{aligned}
 12\sum_{i=1}^h D_v(c_{i-1},c_i)
  ={}&F_v(a,C)+3v(v-1)(h-1)\\
   &+\sum_{i=1}^{h-1} b_i e_{c_i}+\frac{c_{h-1}}{C} e_C .
\end{aligned} \tag{A}
$$

When $v\mid C$, the last term vanishes and the first becomes $12v(s(a,C/v)-v s(a,C))$. This is precisely equation (10) in the main draft. Neither alternating numerator parity nor a congruence condition on the numerator is needed for (A).

**A check on the endpoint.** Follow $(1,0),(1,1),(1,2)$ with $v=3$. The left side is $12D_3(1,2)=-2$. The four terms on the right are $0,18,-16,-4$. Omitting the last would give $2$.

\newpage

# 2. Three-term reciprocity by a finite grid

We prove the required form of Dedekind sum reciprocity, allowing common factors. For positive $r,s,t$ put $M=rst$. Then

$$
 12M\left(S(s,t;r)+S(t,r;s)+S(r,s;t)+\frac{\gcd(r,s,t)}4\right)
 = r^2\gcd(s,t)^2+s^2\gcd(t,r)^2+t^2\gcd(r,s)^2. \tag{B}
$$

For $d$ equal to $r,s$ or $t$ and $0\le j<M$ put

$$
 U_d(j)=\frac{(j\bmod (M/d))+1/2}{M/d}-\frac12 .
$$

This is the value of $A(dx)$ at the midpoint of the $j$th grid cell. The values approached from within the cell at its right and left endpoints are $U_d(j)\pm d/(2M)$ respectively.

**Pair average.** Write $g=\gcd(s,t)$, $m=rg$, $R=t/g$, $T=s/g$. The periods of $U_s,U_t$ are $mR,mT$ and $(R,T)=1$. With $j=k+mi$, $0\le k<m$, the pair $(i\bmod R,i\bmod T)$ runs through every pair $g$ times for fixed $k$. Summing $U_s$ over $i\bmod R$ gives $(k+1/2)/m-1/2$, and summing $U_t$ over $i\bmod T$ gives the same number. Thus

$$
 \sum_{j=0}^{M-1} U_s(j)U_t(j)
 =g\sum_{k=0}^{m-1}\left(\frac{k+1/2}{m}-\frac12\right)^2
 =\frac{m^2-1}{12r}.
$$

The last equality uses the sums of the first powers and squares of $0,\ldots,m-1$.

**Cubic difference.** On each cell subtract the left endpoint product of the three factors from the right endpoint product. Expansion gives

$$
 \frac{r\,U_sU_t+s\,U_tU_r+t\,U_rU_s}{M}+\frac{rst}{4M^3}.
$$

Summing over cells and multiplying by $12M$ yields the right side of (B) by the pair average. The three subtractions of one are canceled by the cubic term.

Now group the same differences by grid boundaries, identifying $1$ with $0$. Each boundary contributes the product on its left minus the product on its right. With no jump it contributes zero. When only $A(rx)$ jumps, at $x=j/r$, its contribution is $A(sj/r)A(tj/r)$, since the jumping factor drops from $1/2$ to $-1/2$. With exactly two jumps the products agree. At a triple jump the difference is $1/4$. There are $\gcd(r,s,t)$ triple jumps. Because $A$ is zero at integers, the three sums in (B) count only single jumps. This proves (B), including all coincidences.

\newpage

# 3. From an edge to a path

Consider a single edge $(a,c),(b,d)$ with $c,d>0$ and $ad-bc=1$. We have

$$
 12D_v(c,d)= F_v(b,d)-F_v(a,c)+3v(v-1)
       +\frac{d}{c}e_c+\frac{c}{d}e_d . \tag{C}
$$

To see this, substitute $(r,s,t)=(c,d,v)$ into (B) and divide by $cd$. Since $(c,d)=1$, the result is

$$
 12D_v(c,d)=-3v+\frac{v^2}{cd}+\frac{d}{c}g_c^2+\frac{c}{d}g_d^2
      -12v\big(S(d,v;c)+S(c,v;d)\big).
$$

The relation $ad\equiv1\bmod c$ gives $S(d,v;c)=s(av,c)$ by permuting residues. Likewise $bc\equiv-1\bmod d$ gives $S(c,v;d)=-s(bv,d)$. Finally,

$$
 s(av,c)=s\left(a\frac{v}{g_c},\frac{c}{g_c}\right).
$$

Indeed, group the index modulo $c/g_c$ and apply $\sum_{j=0}^{g-1} A(x+j/g)=A(gx)$ to the first factor. This distribution formula follows by summing a progression of fractional parts, using opposite pairs when $gx$ is integral.

Subtract $v^2$ times the same edge equation with level 1. Since $D_1=0$, this removes $v^2/(cd)$ and gives (C). Now sum (C) from the second edge through the last. The first edge contributes $D_v(0,1)=0$, and $F_v(a_1,1)=0$. At vertex $i$ the two fractions carrying $e_{c_i}$ sum to $(c_{i-1}+c_{i+1})e_{c_i}/c_i=b_i e_{c_i}$. At $i=1$ the missing term has numerator $c_0=0$. The last endpoint contributes $c_{h-1}e_C/C$. This proves (A), also immediate when $h=1$.

**The weighted congruence.** Take $k\mid C$ odd with at least two distinct prime divisors. Weight (A) by $\mu(k/v)$ over $v\mid k$. The weighted sum of $e_c$ is

$$
 ([k\mid c]-1)J_2(k),\qquad J_2(k)=\sum_{v\mid k}\mu(k/v)v^2,
$$

by subtracting consecutive prime powers in each local gcd sum. Each odd prime contributes a factor divisible by 8 to $J_2(k)$, so $64\mid J_2(k)$. Compare two paths of the same length ending at $(a,C)$ and $(a,2C)$. The length terms cancel and the difference of the two interior sums is an integer multiple of $J_2(k)$. In the notation of §6, the weighted first term is $-R_k(G)$, so this yields (9) even modulo 64, before using the separate parity information in (8).

**Scope.** This supplement checks the path calculation only. It makes no priority claim for three-term reciprocity. The project used Astra 6.3 extensively. ChatGPT and Codex assisted with this derivation, exposition and exact tests.
