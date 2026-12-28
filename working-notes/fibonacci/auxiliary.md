---
title: "A finite obstruction to the period congruence"
subtitle: "A guide to Section 7 of the unrestricted Lucas draft"
author: "Ian Doxsee · Research draft for independent review"
geometry: margin=0.85in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. What must fail

The [Lucas draft](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/fibonacci/unrestricted.pdf) derives a divisibility condition from a proposed counterexample. The [formal path argument](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/SignPeriod.lean) gives this condition at **every** reduced fraction with positive denominator divisible by the level and odd numerator. This freedom lets us vary the numerator over powers of one auxiliary prime. We give a finite argument that the condition must fail somewhere.

Let $A(x)=\{x\}-1/2$ at nonintegers and zero at integers. Put $s(a,c)=\sum_{i\bmod c}A(i/c)A(ai/c)$, $J_2(k)=\sum_{v\mid k}\mu(k/v)v^2$. For $k\mid C$ put
$$
 R_k(n,C)=-12\sum_{v\mid k}\mu(k/v)v\big(s(n,C/v)-v s(n,C)\big),
 \qquad P_k(n,C)=R_k(n,C)-R_k(n,2C).
$$

**Finite theorem.** Let $L$ be odd with at least two distinct prime factors. Take $\delta=0$ or, if $9\mid L$, allow $\delta=1$. Omit every lower-level term for $\delta=0$. There are $n,C>0$ with $n$ odd, $\gcd(n,C)=1$ and $L\mid C$ such that
$$
 P_L(n,C)-\delta P_{L/3}(n,C)\notin16\mathbb Z.                 \tag{1}
$$
In fact take any odd prime $p\nmid L$ for which $-1$ is a power of two modulo $p$. One can take $n$ to be a power of $p$. Such a prime exists. For example, take a prime divisor of $2^b+1$ with $b$ a common multiple of $r-1$ over primes $r\mid L$. Fermat's theorem excludes all those $r$.

**Why it matters.** With $\delta=0$ this contradicts the adjoined branch of (11), and with $\delta=1$ it contradicts the paired branch. There is no bound on the number of primes or their exponents. The conditions used to reach (11) from Lucas sequences still matter. In particular this argument starts after the sign law and the level reductions. It makes no assertion about unrestricted Lucas parameters.

The [Lean exclusions](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/NoReducedSigns.lean) use this argument for both reduced levels. The proof has three parts. Comparing $C$ and $2C$ gives a binary correlation. Summing over fibers in the unit group turns the correlation identity into a linear relation. Finally, finite differences of the parity sequence rule out such a relation.

\newpage

# 2. Comparing two denominators

For odd $n$, put $r_n(x)=2nA(x/n)$ and $h_n(x)=(r_n(2x)-r_n(x))/2$. The latter is integral. With $[x]_n$ the least nonnegative residue and $b_n(x)=[x]_n\bmod 2$,
$$
 h_n(x)\equiv b_n(2x)+b_n(x)\pmod2,\qquad h_n(-x)=-h_n(x).
$$
For a unit $u$ define $B_n(u)=\sum_{1\le x\le(n-1)/2}h_n(x)h_n(ux)$. Both factors are odd functions, so the full sum is $2B_n(u)$. Set $Q_n(u)=12n^2s(u,n)=3\sum_{x\bmod n}r_n(x)r_n(ux)$. Since doubling permutes the residues, expansion gives
$$
 Q_n(m)-2Q_n(2m)+Q_n(4m)=-24 B_n(2m).
$$
Ordinary Dedekind reciprocity now gives, for $m>0$ coprime to $n$,
$$
 12n^2\big(s(n,m)-2s(n,2m)+s(n,4m)\big)
 =\frac{n(n^2+1)}{4m}+nm+24 B_n(2m).
$$
For $k$ with at least two distinct prime factors, substitute $m=C/v$ in the definition of $P_k$. The reciprocal terms cancel, and $\sum_{v\mid k}\mu(k/v)=0$. This leaves the exact identity
$$
\begin{aligned}
 n^2(P_k(n,C)-P_k(n,2C))
 ={}& J_2(k)\big(nC+24 B_n(2C)\big)\\
 &-24\sum_{z\mid k}\mu(z)(k/z)B_n(2zC/k).                    \end{aligned}\tag{2}
$$
Here $64\mid J_2(k)$ because each distinct odd prime supplies a factor divisible by eight.

Suppose (1) fails for every $n=p^e$, $e\ge1$, and every allowed denominator. Set $C=Lu$ and compare the two denominators in (2). Divide by eight, then work in $\mathbb F_2$. Since all $k/z$ are odd, the weights disappear. Write $T_d f(x)=f(dx)$. Since $2u$ ranges over all units and $L,L/3$ have the same prime support in the paired case, we have
$$
 \mathcal D B_n=0,\qquad
 \mathcal D=(1+T_3)^\delta\prod_{r\mid L,\ r\ {\rm prime}}(1+T_r). \tag{3}
$$
The extra factor comes from $C/(L/3)=3u$. In particular the paired branch contains **two** factors at three. No squarefree assumption on $L$ entered.

\newpage

# 3. Turning a correlation into a linear relation

All coefficients below are in $\mathbb F_2$. Let $G_n=(\mathbb Z/n)^\times/\{\pm1\}$, and let $H_n$ be $h_n\bmod2$ on this group. The nonunits in $B_{p^e}$ contribute $B_{p^{e-1}}$ modulo two, since $h_{p^e}(px)=p h_{p^{e-1}}(x)$. Use $B_1=0$. Thus (3) also holds for
$$
 C_n(u)=\sum_{x\in G_n}H_n(x)H_n(ux).
$$

Let $K_e$ be the kernel on $G_n$ of raising to $p-1$. Before quotienting by signs, the equation $t^{p-1}=1$ has one root above each nonzero residue modulo $p$, by the simple-root lifting lemma. Explicitly the root above $i$ is $i^{p^{e-1}}$ by Euler and Fermat. Two congruent inputs modulo $p$ give the same lift since raising to $p$ increases the precision by at least one power. Every root is fixed by this exponent. There are no extra solutions with $t^{p-1}=-1$, by reduction modulo $p$. Thus $|K_e|=(p-1)/2$, and reduction to any smaller positive power identifies the kernels bijectively. The quotient $D_e=G_n/K_e$ has order $p^{e-1}$.

For a function on $G_n$ denote by a bar its sum along each fiber of $G_n\to D_e$. This operation commutes with translations, now taken on the quotient. In the group algebra $\mathbb F_2[D_e]$ write $F=\sum_y\overline H_n(y)[y]$ and let $*$ send $[y]$ to $[y^{-1}]$. Then $\overline C_n$ corresponds to $F^*F$, by counting pairs with a fixed quotient. Here we sum values along fibers, with **no division** by $|K_e|$.

Write $A$ for the group algebra operator inducing $\mathcal D$ on coefficients, with $T_r$ represented by $[r^{-1}]$. Equation (3) gives $AF^*F=0$. Multiplying by $A^*$ gives $(AF)^*(AF)=0$. Now $2^b\equiv-1\bmod p$ for some $b$, and raising to $p$ lifts this congruence one power at a time by the binomial theorem. For a suitable $j$, $2^j\equiv-1\bmod p^e$. Hence $Y^*=Y^{2^j}$ in this algebra. Squaring is injective since it permutes the basis of this odd order group. There are no nonzero nilpotents, so $AF=0$.

Pulling back to $G_n$ gives $\sum_{t\in K_e}(\mathcal D H_n)(tx)=0$. Choose one lift of each $t$ to a unit modulo $n$. Replacing $H_n$ by $(1+T_2)b_n$ gives
$$
 \sum_{t\in K_e}\sum_{d\in S} b_n(dtx)=0,\qquad x\in\mathbb Z/n,       \tag{4}
$$
where $S$ consists of the distinct subset products of $2$ and the primes of $L$, with the factor 3 **replaced by 9** for $\delta=1$, since $(1+T_3)^2=1+T_9$. The formula extends to nonunits by kernel compatibility and $b_{p^e}(px)=b_{p^{e-1}}(x)$. Changing a lift's sign does not affect the paired expression. At zero every term vanishes.

\newpage

# 4. The parity relation cannot persist

Put $m=|S|(p-1)/2$, the number of terms in (4), independent of $e$. In particular $m\ge2$. Write $a_i=dt$ for the multipliers and $u_i=a_i^{-1}\bmod n$. Set $B=m^m$. Choose $e$ so large that
$$
 n=p^e>B\max_{d\in S} d^{p-1}.
$$
For any divisor $g\mid n$ with $1\le g\le B$, the multipliers remain distinct up to sign modulo $n/g$. Indeed equality up to sign implies $d^{p-1}\equiv d'^{p-1}\bmod n/g$. The bound forces equality of the positive integers $d,d'$. Kernel compatibility then identifies the same $t$ modulo signs.

Consider the $B+1$ points $([ju_i]_n/n)_{i=1}^m$ for $0\le j\le B$ in the unit cube. Split each axis into $m$ equal half-open intervals. A repeated box gives $1\le T\le B$ and signed integers $v_i\equiv Tu_i\bmod n$ with $|v_i|<n/m$. We **allow** $p\mid T$. Put $g=\gcd(T,n)$, $N=n/g$, $T'=T/g$. Then $T'$ is a unit modulo $N$ and $v_i/g\equiv T'u_i\bmod N$. Their absolute values $w_i=|v_i|/g$ are distinct, positive, and sum to less than $N$.

In (4) use $x=g(T')^{-1}y$ with the inverse taken modulo $N$. Because $g$ is odd, the relation reduces to modulus $N$. The new multipliers have inverses $\pm w_i$. Replace negative inverses by positive ones. Since $b_N(-x)=b_N(x)+[x\ne0]$, we have, for some $c\in\mathbb F_2$,
$$
 \sum_i b_N(w_i^{-1} y)=c[y\ne0]\quad(y\bmod N).
$$
Write $D_w f(y)=f(y+w)+f(y)$. Adding one toggles parity except at the wrap, so $D_w b_N(w^{-1}y)=1+[y=-w]$. Apply all $m$ commuting differences to the relation. Each constant is killed by a remaining difference. With $\delta_z(y)=[y=z]$, we obtain
$$
 \sum_i\left(\prod_{j\ne i}D_{w_j}\right)\delta_{-w_i}
   =c\left(\prod_jD_{w_j}\right)\delta_0.
$$
At zero the left side vanishes and the right side equals $c$, since no positive subset sum reaches $N$. At $-\min_i w_i$ the left side is one, because only the singleton containing the unique smallest weight can contribute. This contradicts $c=0$, finishing the proof.

**Scope and provenance.** The bound is an existence argument and can be enormous. The proof draws on the earlier [finite translation argument](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes) and ordinary Dedekind reciprocity (Rademacher and Grosswald, *Dedekind Sums*, 1972). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, code, verification and exposition. The Lucas theorem remains a proposal for independent review.
