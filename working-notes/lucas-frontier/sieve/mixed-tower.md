# One Jacobi test for arbitrarily many repeated primes

**Lean-checked local results.** Use $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$ for coprime nonzero integers $P,Q$ with $U_j\ne0$ for all $j>0$. A witness at an index is a prime outside $\Delta=P^2-4Q$ dividing the term there to odd order and no earlier positive-index term. At $n>1$ let $A_n$ be the signed divisor factor defined by
$$
 U_n=\prod_{j\mid n,\ j>1}A_j .
$$
These are the homogeneous cyclotomic factors under the [usual identification](valuations.md). All the Lean files below use $C=-Q$. We only need the integer recurrence and its signed divisor factors.

The key point is that **a Jacobi symbol can repeat even when the terms grow without bound**. We look for a modulus on which multiplying subscripts by $p$ acts as an involution. Then two adjacent layers of the divisor product give exactly the same Jacobi symbol. This works independently for each repeated prime.

## 1. A checked family

Choose primes $p\equiv13\bmod168$, $q\equiv29\bmod168$ such that $p$ divides neither $q-1$ nor $q+1$ and $q$ divides neither $p-1$ nor $p+1$. The primes 13 and 29 work. For **every** pair $a,b\ge1$, the term at $p^a q^b$ has a witness in each of the following coefficient classes. Require $(P,Q)=1$ and $|Q|>1$.

| $P,Q$ modulo $M$ | $M$ | $(U_{13}/M)$ | $(U_{29}/M)$ | $(U_{41}/M)$ |
|---|---:|---:|---:|---:|
| $4,3$ | 2857 | $-1$ | $1$ | $1$ |
| $2,5$ | 3529 | $-1$ | $1$ | $1$ |
| $3,4$ | 337 | $1$ | $1$ | $-1$ |

Parentheses in the three right columns denote Jacobi symbols. The table is a demonstration of the general theorem in §2. [MixedTowerExamples.lean](MixedTowerExamples.lean) verifies the rows, the all-exponent inference and both concrete examples $(P,Q)=(4,3)$ and $(2,5)$ at $13^a29^b$. The first has real roots and the second has complex roots. The restriction $|Q|>1$ here ensures nonvanishing since every prime of $Q$ avoids every positive term.

![The four residues 1, 13, 29 and 41 modulo 168 and their Jacobi signs in the first example.](mixed-tower.svg)

**Where the numbers come from.** At $d=84$ and any $M\mid U_{84}$, multiplying indices by 13 or by 29 twice restores the residue modulo $2d$. The four residues of $1,p,q,pq$ are $1,13,29,41$. None of the last three is $\pm1\bmod d$. This distinction matters. Using just the classes $1,-1$ can give the same change of sign on both parallel edges in the diagram, and then the changes cancel. Here the product of the four signs is $-1$. Since $U_{pq}=A_{pq}U_pU_q$, the Jacobi symbol of $A_{pq}$ is $-1$ as well. For each row, $M\mid U_{84}$ and $M\equiv1\bmod4$.

In the first row $U_j=(3^j-1)/2$. At $13,29,41$ these terms reduce to $58,1953,1904$ modulo 2857. This example illustrates the value of taking **a divisor** of $U_{84}$. The [real-root symbol table](jacobi-table.md) concerns testing entire terms against the cyclotomic factor. A single divisor retains information that can cancel across the whole term.

As a paper consequence, these index pairs have relative density $1/48^2$ among ordered pairs of primes up to $X$. Indeed $\varphi(168)=48$ and the prime number theorem in fixed progressions counts the two classes separately. For each $p$, at most $2(X/p+1)$ integers $q\le X$ violate $p\nmid q\pm1$. Even summing over all integers $p\le X$ and allowing both directions costs $O(X\log X)$ pairs. This density is for the displayed classes with their exclusions, without a claim about all successful tests.

## 2. The general transfer

Take $d,n,z>0$ and odd $M>0$ with $M\mid U_d$, $(M,U_n)=1$. Require for each prime $p\mid z$ that
$$
 p\mid n,\qquad p^2\equiv1\bmod 2d.
$$
There are **no bounds** on the number of primes, on their exponents, or on the sign of the discriminant. For $n>1$ we have
$$
 \left(\frac{A_{zn}}M\right)=\left(\frac{A_n}M\right), \qquad (M,U_{zn})=1.
$$
For a witness it suffices in addition that

* $M\equiv1\bmod4$ and $(A_n/M)=-1$,
* for every prime $r\mid n$, the integer $n/r^{v_r(n)}$ divides neither $r-1$ nor $r+1$.

The second condition is only used to exclude old primes. The symbol identity remains true if that condition fails. [MixedTower.lean](MixedTower.lean) proves the identity and the sufficient criterion in the declarations *transfer* and *mixed*.

**Proof.** Write $J(x)=(x/M)$. The addition formula gives
$$
 U_{d+j}\equiv U_{d+1}U_j\bmod M,\qquad U_{d+1}^2\equiv Q^d\bmod M
$$
by Cassini’s identity. Since $M$ is prime to $Q$, $J(U_{d+1})^2=1$. Thus $J(U_j)$ has period dividing $2d$.

It suffices to treat one step $n\mapsto pn$, where $p\mid n$. Put $n=pm$ and let $S$ consist of the divisors of $pm$ that do not divide $m$. Then
$$
 U_{pm}=U_m\prod_{i\in S}A_i,\qquad
 U_{p^2m}=U_{pm}\prod_{i\in S}A_{pi}.
$$
Indeed the new divisors in the second step are exactly $p$ times the new divisors in the first. Periodicity gives $J(U_{p^2m})=J(U_m)$, so all three terms have nonzero symbols. Because every nonzero Jacobi symbol is its own inverse, the two products have equal symbol.

Use strong induction on $m$. For $i\in S$ other than $pm$, write $i=pt$ with $t\mid m$, $t<m$. The hypothesis on $U_{pm}$ passes to $U_i$ by divisibility, so induction identifies $J(A_{pi})=J(A_i)$. Cancelling the equal nonzero factors leaves precisely $J(A_{p^2m})=J(A_{pm})$. Iteration proves the transfer.

An old prime $r$ in $A_{zn}$ would divide $zn$ and require the part of $zn$ prime to $r$ to divide $r-1$ or $r+1$ by [the order test](../../lean/FirstPrimes/CycloOrder.lean). This part is a multiple of $n/r^{v_r(n)}$. The second condition excludes the possibility. By the [signed square criterion](IntegerValuation.lean), failure would therefore make $A_{zn}$ a square or its negative. Neither has symbol $-1$ modulo $M\equiv1\bmod4$.

## 3. At a single prime, one contrary sign suffices

Let $p$ be an odd prime away from $\Delta$. At every $p^{a+1}$ with $a\ge0$, failure forces
$$
 A_{p^{a+1}}=\left(\frac{\Delta}{p}\right)y^2.
$$
Indeed absence of a witness makes the quotient a square up to sign by [the prime-power criterion](NewPowers.lean). Frobenius sends the difference of the two roots to itself times $(\Delta/p)$, giving $A_{p^{a+1}}\equiv(\Delta/p)\bmod p$. Every prime dividing $y$ is $\pm1\bmod p^{a+1}$ by its order condition. Hence $y^2\equiv1\bmod p^{a+1}$. Since $p$ is odd, the two signs are distinct modulo $p$. For real roots the odd-index terms are positive, so $(\Delta/p)=-1$ alone gives a witness at every power.

For $M\mid U_d$, $M>0$ odd, $p^2\equiv1\bmod2d$, the symbols of the terms at $1,p,p^2,p^3,\ldots$ alternate between 1 and $J(U_p)$. All are units since $U_p$ divides $U_{p^2}$. A contrary answer
$$
 J(U_p)\ne J\left(\left(\frac{\Delta}{p}\right)\right)
$$
therefore suffices for witnesses at every power. [TowerFrobenius.lean](TowerFrobenius.lean) verifies these claims. [TowerSigns.lean](TowerSigns.lean) also verifies the simpler two-test rule in [the simultaneous tower note](tower-signs.md), including arbitrary odd composite test indices. These formalizations concern the local Lucas statements. The density analysis, the Lehmer extension and the distribution of usable indices remain paper arguments.

## Reproduction

From this directory, with the [Lean project](../../lean/README.md) and its dependencies available, run in Bash

~~~sh
set -o pipefail
bash verify_tower_signs.sh | diff - tower-signs-lean.txt
~~~

[Recorded axiom output](tower-signs-lean.txt). The four Lean files build on the five [valuation files](valuations.md). The finite evaluations in the examples use kernel reduction and proved arithmetic simplifications. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization and exposition. External review and priority assessment are pending.
