# Which position counts can really occur?

The [three-level reduction](pair_span.md) lets the position counts range over a binary space. Can the omitted primes and the Lucas recurrence really give this much freedom?

**Yes, at any one fixed divisor for the tests listed below.** A prime in the upper half of a short interval deletes exactly one position. Choose such a prime in each unit class. The delicate point is to keep those choices while imposing a returning prime, an angle, and local squares.

![Two examples with the same parity vector succeed at 15 and fail at 21.](realization.svg)

## What the sign recovers

Use the [squarefree setting](sqfree.md) with $P>0$, harmless since replacing $P$ by its absolute value preserves divisibility. Write $n=2^b hq=Hq$, $b=0,1$, $h>1$ odd squarefree, $q$ prime larger than $h$, and $N=hq$. Put $\theta=\arccos(P/(2\sqrt Q))$, and $\xi=\theta$ for $b=0$, $\xi=\pi/2-\theta$ for $b=1$. Take $k=\lfloor N\xi/\pi\rfloor$, $a=\lfloor k/q\rfloor$. For a divisor $m>1$ of $h$, define the actual vector on unit residues by

$$
 X_j=\#\{1\le i\le k:(i,hq)=1,\ qi\equiv j\bmod m\}\pmod2 .
$$

Write $A_n=\beta^{\varphi(n)}\Phi_n(\alpha/\beta)$ for the homogeneous cyclotomic factor. Then
$$
 \operatorname{sgn} A_n=(-1)^{\sum_j X_j}.
$$
Indeed [pairing inverse roots](comparison.md) gives one real factor $P^2-2Q-2Q\cos(2\pi i/N)$ per unit $0<i<N/2$ when $b=0$. For $b=1$ the cosine term has a plus sign. The negative factors form the prefix through $k$ in the first case and its complement in the second. No factor vanishes by nontorsion. The total $\varphi(N)/2$ is even.

In the absence of a witness the [squarefree argument](sqfree.md) forces $A_n=eq z_0^2$ with $e=-(-1)^{(q-1)/2}$, and $q\equiv e\bmod 2h$. Thus **even total forces $q\equiv3\bmod8$ and $h\equiv1\bmod4$**, and odd total forces $q\equiv1\bmod4$. In either case [the two quotients](triple.md) force $3\mid h$.

## Endpoints and a consequence

For $q\equiv e\bmod 2h$ put $y=k\bmod 2h$ for $e=1$ and $y=(-k-1)\bmod 2h$ for $e=-1$. Write $C_j(t)$ for the count through $t$ of positive integers prime to $h$ in class $j\bmod m$. Then
$$
 X_j=C_j(y)+C_j(a)\pmod2 .
$$
First include the multiples of $q$. Two periods of length $h$ cancel. For negative phase reflect the positions in a period of length $2h$ and take the complement. Position zero is excluded. Removing the multiples $qi$ contributes the second prefix because $q^2\equiv1\bmod m$. Projection to smaller divisors simply sums the fibers of $X$.

[Lean](PairMass.lean) verifies these count and projection identities. The earlier auxiliary count in [PairCut](PairCut.lean) includes the initial point of a last block. For positive phase this can add a bit at $a$, as at $(h,q,k)=(15,31,31)$. That column is zero in the floor equations. If either $a$ or $a+1$ is a unit modulo $m$, one can change the total parity of an abstract solution by toggling a zero column.

For $15\mid h$ and $L=h/15>1$, [direct enumeration](audit_realization.py) gives the entire list of ordinary solutions at 15.

| $a\bmod15$ | $L\bmod15$ | Positions with bit one |
|---|---|---|
| 5 | 7 or 8 | 4, 7, 8, 13 |
| 9 | 7 or 8 | 2, 7, 8, 11 |

The list uses 15 cutoffs, 8 units and 256 vectors. Both totals are even. Thus, subject to the [paired comparison](pair_span.md), **if $15\mid h$, $h>15$, and either $q\equiv1\bmod4$ or $h\equiv3\bmod4$, there is a witness** at each of $hq$ and $2hq$.

## Realization theorem for the retained data

Fix any odd squarefree $m>1$, any $0\le a<m$, any unit $L_0\bmod m$, any binary vector $X$ on the units, either $b$, and any finite bound $B\ge m$. Set $e=(-1)^{\sum X_j}$. There are arbitrarily large odd squarefree $h=mL$, primes $q>h$ and coefficients as above with all the following properties.

1. $3\mid h$, $L>1$, $L\equiv L_0\bmod m$. Every prime of $L$ other than 3 exceeds $B$.
2. The first positive index at which $q$ divides $U_i$ is $H$. We have $q=2h+e$ and $v_q(A_n)=1$.
3. The actual cutoff is $a$ and the actual position vector is $X$. All three numbered necessary conditions at the start of [the squarefree argument](sqfree.md), including its adjacent-angle test, hold.
4. $A_n/(eq)$ is positive and a square in $\mathbb Q_\ell$ for **every** prime $\ell\le B$ and every prime dividing $2nPQ\Delta$. We can even take $P$ and $-\Delta$ prime.

Thus when $X$ solves the ordinary equations at $m$, the same equations hold for these actual counts. We have **not** imposed the equations at divisors involving omitted primes, the character tests at arbitrary recurrence terms, or a global square. The coefficients and omitted primes vary with the data. No uniformity in the size of the numbers is asserted.

### 1. Set the bits independently

Start with $h_0=\operatorname{lcm}(3,m)$. Choose an integer $z>2B+100$ sufficiently large that every unit class modulo $m$ contains a prime in $(z/2,z]$. This uses the prime number theorem in fixed progressions.

Count positions in $(a,z]$ coprime to $h_0$ by residue modulo $m$. For each bit that differs from $X$, multiply $h_0$ by one of the chosen primes in that class. Each deletes itself and has no other positive multiple through $z$. Denote the resulting squarefree product by $h_1$. Further prime factors above $z$ preserve all these bits.

### 2. Choose the returning prime

Put $h=h_1 T$ and $R=4\prod_{2<\ell\le z,\ \ell\ {\rm prime}}\ell$. Choose a unit class for $T$ modulo $R$. Modulo 4 impose $h\equiv e$, and modulo $m$ impose $(h_1/m)T\equiv L_0$. For every prime $5\le\ell\le B$ outside $m$, impose $eq\equiv4\bmod\ell$. This gives a unique nonzero class since $eq=1+2eh_1T$. At 3 we automatically have $eq\equiv1$. At remaining odd primes avoid $q\equiv0$, which costs at most one nonzero class. Thus $q$ lies in a reduced progression modulo $M=2h_1R$.

Infinitely many primes in this progression have squarefree $T$. Indeed the prime number theorem gives asymptotically $Y/(\varphi(M)\log Y)$ primes $q\le Y$ with $M$ fixed. A prime square $\ell^2\mid T$ requires $\ell>z$ and places $q$ in one reduced class modulo $M\ell^2$. For $\ell\le Y^{1/5}$ the [Brun–Titchmarsh bound](sqfree.md#6-formal-check-and-scope) bounds the count by at most $4/(\ell(\ell-1))$ times the main term for all sufficiently large $Y$. These fractions sum to at most $4/z$. Larger squares cost $O(Y^{4/5})$ by counting multiples in $T\le Y+1$. This leaves arbitrarily large choices. The prime number theorem used here also follows from the Siegel–Walfisz estimate in the [analytic lemma](circle.md).

### 3. Choose the angle

Take $h$ sufficiently large after fixing $z$. Prescribe
$$
 k=\begin{cases}
 2ha+z,& e=1,\\
 h(2a+1)-z-1,& e=-1 .
 \end{cases}
$$
Then $0<k<hq/2$ and $\lfloor k/q\rfloor=a$. The endpoint $y$ is $z$ or $h+z$ respectively. A full period $h$ contributes $\varphi(L)$ positions in each unit class, an even number, so the actual vector is exactly $X$.

Choose $\lambda=\xi/\pi$ near $(k+1/2)/(hq)$, keeping the same $k$. For $e=1$ we have $q\equiv3\bmod8$. For $e=-1$ we have $q\equiv5\bmod8$ and at the center $q\lambda=2a+1-(z+1/2)/h$. Both $(q-1)\lambda$ and $(q+1)\lambda$ lie strictly between $2a$ and $2a+1$ since $z>a+1$ and $h$ is large. This gives the adjacent-angle condition on an open interval. No nontrivial odd divisor of $(q-e)/H$ occurs in either case.

### 4. Impose local squares

Let $C$ be the least common multiple of $h$ and all odd primes through $B$. Our congruences make $eq$ a square unit at each of its prime divisors. The [coefficient lemma](circle.md#application-to-the-lucas-coefficients) gives the desired angle, coefficients $P,Q$ with $Q=2Cr$ and $Q\equiv6+4b\bmod8$, and the local assertions at odd primes dividing $PQ\Delta$. The roots modulo $q$ are distinct with ratio of order $H$, giving first appearance there. At 2 the [modulo-eight formula](sqfree.md#2-the-sign-and-the-discriminant) gives $A_n\equiv3\equiv eq\bmod8$. Positivity of the quotient follows from the sign rule.

At $q$ we have
$$
 A_n/q\equiv e\pmod q .
$$
Work in the unramified extension of $\mathbb Q_q$ containing the roots. Write $x=\alpha/\beta$ and let $w$ lift its residue to an $H$-th root of unity by Hensel's lemma. Both $w,w^q$ are simple roots of $\Phi_H$ modulo $q$. Use $\Phi_{Hq}(x)=\Phi_H(x^q)/\Phi_H(x)$. Factoring out $x^q-w^q$ and $x-w$ respectively gives
$$
 A_n/q\equiv \beta^{(q-1)\varphi(H)}w^{q-1}
 \frac{\Phi'_H(w^q)}{\Phi'_H(w)}\pmod q.
$$
Indeed $(x^q-w^q)/(q(x-w))\equiv w^{q-1}$ by the binomial expansion since $q$ is odd and $q\mid x-w$. In the split case all factors give one. In the nonsplit case $\beta^{q-1}\equiv w$, $w^q=w^{-1}$, and reciprocity gives $\Phi'_H(w^{-1})=-w^{2-\varphi(H)}\Phi'_H(w)$. The product is $-1$. This proves the valuation and local square claim.

## Two tests with exact integers

Take $h=105$, $q=211$. Both examples give $k=4253$, $a=20$, $y=53$ and $X=\{4,7,8,13\}$ at 15.

| $n$ | $P$ | $Q$ | At 15 | At 21 |
|---:|---:|---:|---|---|
| 22,155 | 477 | 83,870 | passes | fails |
| 44,310 | 185 | 26,594 | passes | fails |

These are small illustrations of the loss of information, separate from the asymptotic construction. In both, $A_n/q$ is a positive nonsquare despite being a local square at every prime dividing $2nPQ\Delta$. The [audit](audit_realization.py) counts sign changes in the integer recurrence to determine the angle cutoff exactly, computes $A_n$ by Möbius inversion, and checks local residues and integer square roots. It also tests the independent deletion of all 256 possible vectors at 15.

~~~sh
python3 -B audit_realization.py
~~~

See the [formal scope and linear tests](dual.md). The analytic argument and its application are on paper. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, code and writing. Independent review is pending.
