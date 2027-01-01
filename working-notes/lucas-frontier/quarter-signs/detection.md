# Deterministic prime tests and a correction on prime squares

[Guide](README.md) · [Local checks](antipodal-checks.txt) · [Other checks](detection-checks.txt) · [Small coefficient check](single-odd-checks.txt)

These are proof drafts for independent review. Assume coprime nonzero integer Lucas coefficients with nontorsion root ratio. A witness is a prime outside the discriminant which first divides the sequence at the specified index and occurs there to odd order. The eventual assertion for unrestricted indices and the universal assertion above 30 remain open.

## The starting point has changed

The previous [research priorities](general-audit.md) overlooked two existing arguments. **Every sufficiently large prime square for each fixed sequence** already follows from the repository drafts.

* For real roots, $n=p^2$ has $t=n/\operatorname{rad}(n)=p>p-1=\varphi(\operatorname{rad}(n))$. Apply [Squareful real](../sieve/squareful-real.md). Its [internal review](../sieve/squareful-audit.md) covers the supporting argument.
* For complex roots use [Linear](../sieve/linear.md) at $p^2>13Q/2$. More generally [Mixed binary](../sieve/mixed-binary.md) gives $2^b p^a>13Q$ with $p$ odd. Thus even in the mixed statement the prime **base** need not grow if the index does.

The obstruction to detecting $p^2$ by one fixed batch of split tests remains valid. It is a limitation of that method. The most useful new targets are $pq$ and mixed powers with at least two odd primes.

## Main results

* [Antipodal signs](antipodal.md) gives a **fixed-sequence** criterion for any number of odd prime factors with all positive exponents allowed. For nonreal roots choose one prime from each of any prescribed finite number of constructed progressions. Every nonempty subset works simultaneously, even with bounded extra powers of two. For real roots and discriminant neither square nor twice a square, a separate argument supplies progressions working on every prefix. At two primes one progression can be used twice, taking distinct primes. [Pair detection](pair-detect.md) also gives concrete examples at real pairs outside the general supply hypothesis.
* [Adding a prime](add-prime.md) fixes the old factors first, in the nonreal case. For any fixed exponents, a new prime can be taken in a subprogression of **any** requested reduced progression. Finite local tests cover a fraction arbitrarily close to one in the requested progression. This is a direct local construction without a large sieve.
* [One universal prime set](universal-set.md) is a consequence of the earlier moving-prime theorem. A single infinite set of odd primes can work, up to finitely many exceptional indices for each sequence, for **all** eligible sequences at once. For any preselected finite family all indices containing a chosen prime and no other odd primes outside the set work immediately. Arbitrary powers of two are allowed. The set can visit every reduced progression infinitely often but is sparse.

A worked example from [the checker](check_antipodal.py) illustrates how small the calculation can be. Take $(P,Q)=(1,2)$,
$$
             n=2\cdot3^2\cdot7^3\cdot13^4\cdot3209=565860985326.
$$
The ratio has order 178 modulo 179. The test gives $C_n\equiv11\bmod179$, a nonsquare. Independent binary powering of the 32 terms in the Möbius product gives the same residue. The largest prime 3209 cannot return since the remaining index 176335614 exceeds 3210. The positive sign at a hypothetical failure is forced by reduction at a smaller odd prime. Thus there is a witness, without factoring $U_n$.

For a real example, [the test at (56,15)](fixed-56.md) covers every choice of 2, 8, 16 or 128 distinct primes from the classes 3 and 5 modulo 8 with arbitrary positive exponents, at the resulting index and its double above 30. Its final return step uses the real-root Return draft.

## Cutoff check on a coefficient box

For **every** eligible nonreal pair with $Q\le256$, every $n>30$ with at most one distinct odd prime factor has a witness, subject to the existing bounds cited above. Use Linear for pure prime powers at $2n>13Q$ and Mixed binary for $n=2^b p^a$, $b,a\ge1$, at $n>13Q$. In particular the doubled odd prime powers in the second range need the longer window.

The [checker](check_single_odd.py) tested the entire remaining range. Take $P>0$ by alternating signs, $2\le Q\le256$ and $P^2<4Q$ with coprimality. These pairs are eligible because a torsion ratio would make $P^2/Q$ a rational algebraic integer. For 3,316 absolute coefficient pairs with nonempty windows there were **1,943,580 cases**, including **41,578** where an index prime divided $C_n$. Every primitive part was nonsquare.

In detail, remove every factor shared by $U_n$ with the discriminant or any $U_{n/p}$ for primes $p\mid n$, repeating gcd until coprime. This suffices since a prime off the discriminant dividing $U_n$ has first index equal to the ratio order and every proper divisor of $n$ divides some $n/p$. This is checked independently against removing all powers of index primes from the absolute cyclotomic quotient. This finite test has no claim to priority and imposes no general bound on the coefficients.

## Other reductions

[Exact test counts](reachable.md) finds that just two independent binary tests suffice for the actual $p,p^2,pq$ patterns modulo $3^{k+1}$ with the specified prime exclusions. All $p^e$ and $pq$ together need exactly $\lceil\log_2(2k+1)\rceil$. These counts precede the twist test and do not imply realization for every fixed sequence.

[Last-layer signatures](square-sign.md) gives a necessary rank loss for failure at $mp^e$ for a fixed cofactor and complex roots, subject to the stated dyadic qualification. It requires a deficiency of order at least $p^{e/2}$ **after discarding the lower level**. The checks found no such new deficiency through $p=211$ at squares or $p=43$ at cubes. No asymptotic upper bound for the deficiency has been proved here. [Moving Jacobi symbols](reachable-jacobi.md) gives a separate explicit criterion for exponents 2 modulo 3.

## Audit of the main reductions

* A complex cyclotomic factor can be negative. For two or more distinct odd primes in the index the Frobenius quotient at a smaller one fixes the sign after allowing the possible return of the largest prime. We used a separate argument for one odd prime. The twist test for the new prime requires an actual comparison with the discriminant character.
* The sampled companion term at $2^c m$ can change its bit under translation by $2d$. We used $4d$ for the period and the involution $2d-1$, whose sign is independent of the split type. The odd-part projection for an already fixed cofactor takes at least one difference before forgetting the lift.
* Prescribing exact two-adic rank in the inert case requires compatibility with the quadratic field. A square discriminant has no inert primes, and the class of 2 is fixed by inversion in the cyclotomic tower. These exclusions have been retained. The nonreal proof uses prime ranks and an oscillating sign instead.
* The local construction with fixed old primes uses finitely many exponent choices at each step. The unrestricted infinite-set conclusion uses the stronger uniform counting theorem, with the earlier primes held fixed before the next one is chosen.

## What would close the gap?

A prescribed mixed index can miss every test in a fixed batch. The remaining problem is to find a successful test **after all the index primes are fixed**, or derive a contradiction without it. The new arguments let us fix all but one prime and impose a successful progression for the last, or build infinite sets with strong joint guarantees. Neither supplies a last exceptional index for an unrestricted sequence.

The checks here cover finite calculations. The cited paper proofs, including the counting and height inputs, require independent mathematical review. These new arguments have not been formalized end to end.
