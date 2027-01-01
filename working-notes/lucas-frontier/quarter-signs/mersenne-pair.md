# From a local nonsquare to a new prime, end to end

[Lean proof](MersennePair.lean) · [General first-occurrence criterion](layer-primitive.md) · [Longer supports](difference-order.md) · [Checks](deterministic-checks.txt)

Write $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$. A witness at $n$ is a prime missing $P^2-4Q$, dividing none of $U_1,\ldots,U_{n-1}$ and occurring in $U_n$ to positive odd order.

**Kernel-checked theorem.** For every positive odd $s$, set $P=2^s+1$, $Q=2^s$. Let $p,q$ be distinct primes each 3 or 5 modulo 8, independently. For **all** $a,b\ge1$ there is a witness at $p^a q^b$. This includes 15. The coefficient parameter may share any primes with the index.

The point is a proof of the actual witness statement with unbounded inputs in Lean. The base sequence $2^n-1$ is classical. We make no priority claim for the arithmetic family. The Lean proof uses neither the project's Return theorem nor a general primitive-divisor theorem. See MersennePair.tower and its specialization MersennePair.main. The check log lists the axioms.

## Proof structure

Write $M_j=2^j-1$, $w=p^{a-1}q^{b-1}$ and $u=sw$.

1. The product $M_uM_{up}M_{uq}M_{upq}$ is nonsquare modulo 257. The exponent has period 16 there. For the eight odd residues of $u$ and the four allowed residues each of $p,q$ the product to power 128 is 256 modulo 257. A second kernel calculation excludes that value on every square. Thus some prime $r$ has odd multiplicity in the product.
2. Neither index prime divides any of the four terms. For $p=3,5\bmod8$ we have $2^{(p-1)/2}=-1\bmod p$, incompatible with an odd power of 2 being 1. Lean proves the sign by splitting the doubled lower half of the residues into even representatives and negatives of odd representatives, cancelling the factorial. The same applies to $q$.
3. If $r\mid M_j$ and $r\nmid k$, the geometric quotient $M_{jk}/M_j$ is $k\bmod r$ and hence a unit at $r$. If $r$ divides both middle terms then it divides the bottom term by the first-occurrence law and $\gcd(up,uq)=u$. Pair the terms along the $p$ direction to see that the total multiplicity is even. If it divides just one middle term, that term pairs with the top, and the bottom is a unit. If it divides the bottom it divides both middle terms. Thus the odd multiplicity belongs entirely to the top.
4. The recurrence gives $M_{sj}=M_s U_j(P,Q)$. The prime misses $M_s$ since it misses both middle terms. It therefore avoids the discriminant $M_s^2$ and keeps its exact multiplicity in $U_{wpq}$. Absence at $wp,wq$ excludes every earlier positive index by [maximal](LayerPrimitive.lean).

## Extension across the sign of the discriminant

**Paper corollary.** Take any eligible pair with $Q=2z^2$, $257\nmid z$, and $P\equiv\pm3z\bmod257$. The same index conclusion holds, for either root type. For instance $(1,58482)$ has $z=171$, $3z\equiv-1\bmod257$ and negative discriminant. This corollary uses the ordinary cyclotomic order argument and the supplementary law for 2.

In fact $U_j\equiv(\pm z)^{j-1}M_j\bmod257$ by homogeneity, using the sign of the displayed congruence. Each participating index is odd, so all these factors of scale are squares. The four-corner identity
$$
 C_{wpq} U_{wp} U_{wq}= U_w U_{wpq}
$$
follows from Möbius inversion for the homogeneous cyclotomic factor. All terms are units at 257. The same finite table gives a nonsquare symbol there, ruling out both signs of a square since $-1$ is a square there.

If $p\mid Q$ then $U_j\equiv P^{j-1}\bmod p$ for positive $j$. Otherwise $Q$ is nonsquare modulo $p$. A zero of $U_j$ implies $U_{j+1}^2\equiv Q^j\bmod p$ by Cassini, impossible for odd $j$. See [PairDiagonal.odd_no_return](PairDiagonal.lean) for the character implication. This excludes $q$ as well. The [order argument](local-words.md) now gives a witness for $n>30$. For smaller indices here the only possibility is 15. The off-index argument works unchanged at 15, as both index primes have already been excluded.

The nonsquare computation only needs $P\equiv 3v$, $Q\equiv 2v^2$ for a nonzero $v$ modulo 257. The global condition on $Q$ above is one way to guarantee the absence of the two index primes. The same distinction gives larger families in [Difference order](difference-order.md).
