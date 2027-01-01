# From a finite table to consecutive tails

[Proposed bound](joint-bound.md) · [Table](joint-table.txt) · [C++ enumeration](check_joint.cpp) · [Independent Python enumeration](audit_joint.py) · [Verification log](joint-checks.txt)

**Scope.** The table uses the new paper argument at every index beyond a calculated bound. Its finite part checks **orders**, independently of the sizes of $P,Q$. The two calculations agree. The field-theoretic argument and its interface with the calculations still need independent mathematical review.

## Reading a row

For coprime nonzero integers with positive discriminant take $b,T,c^2$ from the [three-row table](joint-bound.md). Write $D_0$ for the odd squarefree part of $T$. The four columns are

$$
                   D_0,\quad L_0,\quad L_1,\quad L_2.
$$

Use type 0 when $c^2\equiv1\bmod4$, type 1 when $c^2\equiv3\bmod4$, and type 2 when $v_2(c^2)=1$. Reduce rational numbers using odd denominators. $L$ is the largest order **above 30** still passing the necessary tests, or 30 if none do. The proposed conclusion is a witness at **every $n>3$ with $b>L$**. A surviving order is not a counterexample.

For instance these are the results for positive $Q$ of the form $4D_0u^2$ or $8D_0u^2$, with $u$ any odd integer and $P$ any integer coprime to $Q$ satisfying $P^2>4Q$.

| $D_0$ | All indices from, $4D_0u^2$ | All indices from, $8D_0u^2$ |
|---:|---:|---:|
| 5 | 31 | 31 |
| 7 | 31 | 33 |
| 11 | 31 | 31 |
| 13 | 31 | 31 |
| 15 | 31 | 31 |
| 17 | 31 | 37 |
| 39 | 31 | 31 |
| 307 | 309 | 617 |

These are deliberately truncated below 31. Keep stronger earlier bounds when available. For $Q=88u^2$ the [earlier numerical threshold](../sieve/cutoff-lean.md) was 121. This calculation closes the intervening range from 31 without using the universal-range draft. For negative $Q$ one must include the discriminant in $T$. For positive squares in the third row the order is $2n$, so the first index guaranteed by a row is $\lfloor L/2\rfloor+1$.

### What depends on the proposed 31–606 theorem?

There are 492 odd squarefree $D_0\le1211$. The entries below count parameter rows. For a given sign and valuation only its applicable type counts.

| Type | $L\le30$ | $L\le60$ | $L\le606$ | $L\le1212$ |
|---|---:|---:|---:|---:|
| 0 | 52 | 160 | 405 | 492 |
| 1 | 46 | 160 | 405 | 492 |
| 2 | 7 | 52 | 340 | 405 |

* **Without** the universal-range draft the first column suffices for $b=n$ and the second for $b=2n$ to obtain the complete tail $n>30$.
* **With** the [31–606 draft](../sieve/matched.md#3-extending-the-universal-positions) the third column suffices for $b=n$ and the fourth for $b=2n$. In particular for $b=n$ it covers all types at every $D_0\le305$, and both odd types through $D_0=605$. For $b=2n$ all three types work through $D_0=605$. These conclusions inherit the assumptions of the older universal-range work.

An empirical pattern in the table is $L\le D_0+1$ for types 0 and 1 and $L\le2(D_0+1)$ for type 2 when $30<D_0\le1211$. The [new linear drafts](README.md#scope-of-the-linear-cutoff) prove parts of this pattern beyond the table and also use stronger tests in some cases. At $D_0=607$ the entries are 608, 608, 1216. A prime $D_0$ congruent to $1$ or $-1$ modulo a large part of the order deserves particular attention.

## Why the enumeration ends

Write $b=2^aN$ with $N$ odd. For $N=1$ use $b<36D_0$ and the alternate test below. For $N>1$, the inherited $D=1$ case excludes all orders above 30, where $D=D_0/\gcd(N,D_0)$. Otherwise [the new bound](joint-bound.md) requires $2^a\varphi(N)\le8mD$, with $m=2^{\#\{p:p^2\mid N\}}$. Necessarily $N^2\le3(8\cdot1211)^3<1700000^2$. Indeed the ratio $N^2m^3/\varphi(N)^3$ is at most 3 at the prime 3 and at most 1 at every larger odd prime by inspecting the first two exponents, after which the local ratio decreases. C++ computes $\varphi,m$ by sieving through this cap. Python uses no odd-part cap. It recursively builds prime powers subject to the multiplicative budget $\varphi(N)/m\le8\cdot1211$.

### Evaluating the bits

For $N>1$ put $M=ND$. Use
$$
      G_E(i)=\sum_{t\ {\rm primitive}\ M} t^i/(1+t^E)
$$
in characteristic two. Test whether $G_E(k+Dj)$ is constant for all allowed $k$ and all unit $j\bmod N$ as in (2). For $N=1$, take $M=\operatorname{lcm}(3,D_0)$ and the earlier [alternate test (9)](../sieve/split-four.md) on all odd $k<E$. Require $E<6M$ and constancy of $G_E(k)+G_E(3^{-1}k\bmod E)$, using the least positive representative. No inverse modulo $M$ of 3 is needed.

The C++ calculation reduces $G_E(i)$ to $G_1(i/E)$ with inversion modulo $M$. Inversion of roots gives $G_1(0)=\varphi(M)/2\bmod2$, and
$$
    G_1(i+1)+G_1(i)=[\gcd(i,M)=M/\operatorname{rad}(M)]
$$
by Ramanujan parity. Count the prefix by inclusion-exclusion. The second implementation instead uses $(1+t)^{-1}=t+t^3+\cdots+t^{M-2}$ on nonidentity $M$th roots, counting the eligible terms of the odd progression with the same Ramanujan parity. It keeps both monomials of the type-2 coefficient, including in the alternate test, and recomputes each row.

Both implementations check 3,265,560 pairs $(D_0,b)$, with three coefficient types each. They leave 11,607 triples, counted before applying any independent index theorem. Only the largest surviving order per type is needed for the tail. Neither program computes Lucas terms to an arbitrary stopping point.

## Reproduce

Run `sh verify_joint.sh` here with Lean 4.24.0, Python 3.10 or later and a C++17 compiler supporting the undefined-behavior sanitizer. It also rebuilds the return lemmas and runs the companion checkers. The larger Python cross-check uses four processes. The C++ table is compared byte for byte, and Python verifies each last surviving order and both total counts.
