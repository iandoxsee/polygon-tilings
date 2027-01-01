# One signed square test for every squarefree index

[Exact theorem](OneSquare.lean) · [Above 30](SquarefreeFrontier.lean) · [Odd coefficients](TripleTower.lean) · [Many prime factors](ManyPrimes.lean) · [Lean checks](squarefree-checks.txt) · [Independent audit](audit-squarefree.txt)

For $U_0=0,\ U_1=1,\ U_{j+2}=P U_{j+1}-Q U_j$, take [admissible](RealContact.lean) integer coefficients. A witness is a prime away from $P^2-4Q$ first dividing the sequence at $n$ and occurring to odd order. The prime is automatically odd at the indices considered here.

**The general assertion above 30 remains open.** Lean now gives a single signed square test for every squarefree $n>12$, and proves witnesses in two infinite families. In particular, the new argument works with either sign of the discriminant.

## Which squarefree results were already in the repository?

* [Squarefree complete](../sieve/squarefree-complete.md) proposes **every squarefree index above 30** for $Q\equiv2\pmod4$ and negative discriminant. [MissingBlock](../sieve/MissingBlock.lean) and [ReturnBlocks](../sieve/ReturnBlocks.lean) check counting implications. The paper argument has additional arithmetic inputs.
* [A factor of four](../sieve/four-complex.md) proposes $m,2m$ for $Q\equiv4\pmod8$ and $4m$ for $Q\equiv2\pmod4$ when $m$ is odd squarefree with at least two primes. [Squarefree signs](../sieve/squarefree-signs.md) covers further real-root classes. [Squarefree linear](squarefree-linear.md) bounds failures in terms of a coefficient-dependent conductor.
* The [earlier index reduction](../sieve/index-reduction.md) already identified squarefree indices and 28 repeated bases. The [subsequent draft](../sieve/through-thirty.md) reduced the latter to eight given further arithmetic claims. Later [position calculations](twist-exclusion.md) go further still. The [unconditional Lean reduction on this branch](AboveThirty.lean) retains all 28 and adds an effective cutoff. None of the draft claims is imported as an assumption here.

## What is proved unconditionally in this build?

### Odd coefficients and a moving prime

If $P$ is odd and $Q\equiv5,7\pmod8$, then for **every** prime $p\equiv5,7\pmod{12}$ and every $e\ge1$ there are witnesses at both
$$
3p^e,\qquad 6p^e.
$$
See [triplePrime](TriplePrime.lean) and [tripleTower](TripleTower.lean). For example, $(P,Q)=(1,5)$ is included for all $3\cdot17^e$ and $6\cdot17^e$.

### Arbitrarily many primes

Suppose $2\mid Q$ and $8\nmid Q$. Take a squarefree $n>12$ with at least two odd prime factors. If there is no witness, a prime $r\mid n$ must satisfy **all** of the following.

1. $r\ge5$ and its first positive zero is exactly $d=n/r$. It misses the discriminant.
2. $d\mid r-1$ or $d\mid r+1$.
3. Choose $\epsilon=1$ if $r\equiv1\pmod3$ and $\epsilon=-1$ otherwise. Then
$$
\epsilon r\equiv\begin{cases}1-Q&n\ \mathrm{odd},\\1+Q&n\ \mathrm{even}\end{cases}\pmod8 .
$$

This is [squarefreeScreen](SquarefreeScreen.lean). In particular $r(r+1)<n$ for every prime divisor $r$ suffices for a witness. [primorialWitnesses](ManyPrimes.lean) proves both $k\#$ and $k\#/2$ work for **every $k\ge7$**, where $k\#$ is the product of primes through $k$. The first pair is 210 and 105.

Here is the elementary reason the size inequality holds. For $a=k\#/2$ write $a=rm$. Small $r\le7$ are immediate since $a\ge105$. Otherwise $5\mid m$. If $m\le r+1$, any prime dividing $m-2$ is odd, smaller than $r$ and therefore divides $a$. It must then divide $m$, which is impossible. Doubling $a$ preserves the inequality and handles the extra prime 2.

## The general reduction

Take squarefree $n>12$. Select **any** prime $p\ge5$ dividing $n$. Such a prime always exists. Put
$$
Y_p=\prod_{j\mid n/p}\frac{U_{pj}}{U_j}.
$$
Every quotient is an integer. In the code, [face](CleanFace.lean) computes it as $U_p(V_j,Q^j)$ where $V_j$ is the trace of the powered roots. This removes a known square *before* taking residues. Indeed the product of the absolute values of all divisor terms is
$$
\prod_{i\mid n}|U_i|=\left(\prod_{j\mid n/p}|U_j|\right)^2 |Y_p|.
$$
Cancelling the square after modular reduction could lose information when earlier terms vanish.

Compute $t$ independently of $p$.

* For prime $n$ dividing $P^2-4Q$, take $t=n$.
* Otherwise, if a prime $r\mid n$ first divides at $d=n/r>1$, away from the discriminant, take $t=r$. The rank can be checked using the recurrence alone.
* In all other cases take $t=1$.

At most one such prime exists. For a nonzero integer $z$ prime to 3 let $S(z)=z$ if $z\equiv1\pmod3$, and $S(z)=-z$ otherwise. The [oneSquare theorem](OneSquare.lean) gives
$$
\boxed{\text{No witness at }n\quad\Longleftrightarrow\quad S(tY_p)\text{ is a square in }\mathbb Z.}
$$
The test is an equivalence for each permitted $p$. Varying $p$ removes different square factors from the same square class. These tests do not give independent obstructions. When there are at least two odd prime divisors, $Y_p\equiv1\pmod3$ by [twoFace3](FaceEight.lean), so the sign can be fixed before evaluating $Y_p$.

## Why only one correction survives

The [previous dichotomy](single-twist.md) allowed the untwisted square or one candidate prime times a square. The new step shows **which** must be tested.

* [SquarefreeRank](SquarefreeRank.lean) pairs divisor terms along each prime direction. If $r\mid n$ has odd multiplicity in the divisor product and rank $d$, every prime dividing $n/d$ equals $r$. Squarefreeness leaves only $n=d$ or $n=dr$. In the first case $r$ has to be ramified and $n=r$. In the second case Frobenius fixes or exchanges the roots, giving $d\mid r\pm1$.
* Conversely an actual return forces odd valuation in the product, regardless of whether the sequence has a witness. Only $U_d$ and $U_{dr}$ contribute. In the sample at $d$ the discriminant is $(P^2-4Q)U_d^2$, a multiple of $r^2$. The repeated-root formula modulo $r^2$ gives exactly one factor of $r$ in $U_{dr}/U_d$. See [returnOnce and returnNotSquare](ReturnSquare.lean).
* At a ramified prime index the original discriminant may have just one factor of $r$. [RamifiedOnce](RamifiedOnce.lean) retains the first correction in the repeated-root expansion. Writing $\Delta=P^2-4Q$, it proves
$$
6P^2 2^j U_{j+1}\equiv (j+1)P^j(6P^2+j(j-1)\Delta)\pmod{\Delta^2}.
$$
At $j=r-1$ the correction disappears modulo $r^2$ because $r\mid\Delta$ and $r\mid j+1$. This proves exact multiplicity one here too.
* The return forces $t$ and all other candidates are excluded by uniqueness. Each factor $U_p(V_j,Q^j)$ is a unit modulo 3 by [axis3](FaceThree.lean), and so is $t$. The sign of an integer square prime to 3 is determined modulo 3.

## From the criterion to witnesses

For even $Q$, [FaceEight](FaceEight.lean) proves $U_p(P,Q)\equiv1-Q\pmod8$ and the analogous formula with sampled parameters. For odd $j\ge3$, $Q^j\equiv0\pmod8$, so only the initial factor survives. If 2 divides $n$, multiplication by the second block at stride two changes the result to $(1-Q)(1-Q^2)\equiv1+Q$. Combining this with the sign modulo 3 yields the congruence on the returning prime.

For the odd-coefficient result, [TripleTable](TripleTable.lean) checks the short products at $3p$ and $6p$ using the [proved recurrence period](Local24.lean). The only possible returning prime is $p$. When $Q\equiv5,7\pmod8$ and $p\equiv5,7\pmod{12}$, neither $1$ nor the signed correction for $p$ matches the residue. Sampling at stride $p^{e-1}$ preserves the oddness of $P$ because the trace is even exactly at multiples of three. It also preserves $Q\bmod8$. [Power descent](PowerDescent.lean) now applies with shared prime support.

## Audit and limitation

[Direct Python audit](audit-squarefree.py) · [Results](audit-squarefree.txt)

The audit strips every prime in the discriminant or any earlier term by repeated gcd, independently of the rank proof. It compared 32,760 sequence/index pairs and 42,300 choices of $p$, including 686 returns, 66 ramified cases and 7,718 negative products. The separate prime-power check covered 1,968 terms.

At $(P,Q,n)=(1,2,30)$, $p=5$ gives $Y_p=-4792205$ and $-5Y_p=4895^2$. Thus the twist and the negative sign both matter. At $(1,5,1001)$ with $p=13$ the product is positive and $1\bmod24$, yet nonsquare. **The local congruence alone cannot finish the argument.** The [aboveThirtyFrontier theorem](SquarefreeFrontier.lean) gives an exact remaining statement retaining the earlier effective bounds. It does not eliminate the signed squares in general.

## Reproduction

Use the pinned Lean 4.34.1 [above-30 build](effective-granville.md#verification). In that shell let **above** be the directory printed by check-above-thirty.sh and run

~~~sh
sh check-squarefree.sh "$out" "$lucas" "$effective" "$construction" "$above"
python3 audit-squarefree.py
~~~

The [script](check-squarefree.sh) lists all 16 modules in dependency order. The saved checks use the pinned workspace builds and a joint kernel replay. The endpoint axiom reports list only propositional extensionality, classical choice and quotient soundness.
