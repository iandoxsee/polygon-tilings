# Why 25 and 50 matter

[Lean source](FirstPrimes/Conductor25.lean) · [Exact theorem statements](statements.txt) · [Axiom audit](axioms.txt) · [Lucas §7](../lucas/lucas.md) · [Second Lucas draft §6](../lucas-three/three.md)

**Status.** Lean checks the recurrence-factor exclusions below under one global assumption, `IsPrincipalIdealRing O`. Proving that assumption and extracting the new prime are outstanding. Ian Doxsee used Astra 6.3 extensively in the underlying research. ChatGPT and Codex assisted with the mathematics, formalization, tests and writing.

## Start with the sequence

Take $U_0=0$, $U_1=1$ and $U_{n+2}=P U_{n+1}+C U_n$. Take coprime odd integers $P,C$ with $P>0$ and $P^2+4C>0$. For every $i\ge0$ put $m=5^i$. The theorem `Conductor25.atoms` gives positive denominators and integral factors

$$
a=\frac{U_{25m}}{U_{5m}},\qquad
b=\frac{U_{50m}U_{5m}}{U_{25m}U_{10m}}.
$$

**Neither factor equals $z^2$ or $5z^2$ for any integer $z$**, subject to the ring assumption. Lean states these ratios as multiplication identities to avoid truncated integer division. At $m=1$ the trace formulation in `base_cases` also works for $C\equiv2\pmod4$. The higher-power theorem requires odd $C$.

For Fibonacci numbers, $P=C=1$. These are the first two examples.

| Index | Factors removed | Remaining integer | Factorization |
| --- | --- | ---: | --- |
| 25 | $F_{25}/F_5$ | 15,005 | $5\cdot3001$ |
| 50 | $F_{50}F_5/(F_{25}F_{10})$ | 15,251 | $101\cdot151$ |

The square tests matter because earlier terms can supply factors of five. The manuscript argues that other primes of odd exponent in these factors must be new. The Lean theorem above stops at the two square tests.

## How the proof fits together

~~~text
Recurrence identities                 Sign calculations
         |                                   |
         v                                   v
Two values of a polynomial             1,024 sign patterns
         |                                   |
         v                                   v
Explicit quotient sizes              Dirichlet bound of 1,024
         |                                   |
         v                                   v
Square ideal or twist                 Positive units are squares
         |                                   |
         +-------- principal ideals ---------+
                          |
                          v
                Square or twisted square
                          |
                          v
             Impossible by reduction modulo 4
~~~

All steps in the diagram use the same ring. Put $g(X)=X^5-5X^3+5X$, $F=g^2-g-1$, and $O=\mathbb Z[X]/(F)$ with $\theta$ the class of $X$. The [real-place file](FirstPrimes/RealPlace.lean) shifts $X$ by $-2$ and uses Eisenstein at 5 to prove irreducibility. It also proves that every real root lies strictly between $-2$ and $2$. This gives positivity of $2+\theta$ and both $P^2+C(2\pm\theta)$ at every real place.

### A direct ideal calculation

The [polynomial identities](FirstPrimes/Powers.lean) express both factors at the base indices using the homogenization $H(x,d)=d^{10}F(x/d)$, with $x=P^2+2C$ and $d=C$ or $-C$. The Lean definition is a polynomial, with no division.

For coprime $x,d$ put $B=x-d\theta$. The [quotient proof](FirstPrimes/Cyclic.lean) uses $H(x,d)\equiv x^{10}\pmod d$. Thus $d$ is invertible modulo $H(x,d)$. In the quotient by $B$, the class of $\theta$ is already represented by an integer. Conversely, evaluating $\theta$ at $x/d$ modulo any positive divisor $n$ of $H(x,d)$ defines a map onto $\mathbb Z/n\mathbb Z$. The two bounds give the exact index $n$ of the ideal $J(n)=(B,n)$.

In a Dedekind domain the [descent](FirstPrimes/Descent.lean) proves $J(a)J(b)=J(ab)$ when $ab$ divides $H$. Containment follows by expanding the product, and the indices agree by multiplicativity. At 5 the only possible image of $\theta$ in the residue field is $-2$. The ideal $(2+\theta)$ has index 5 and agrees with $J(5)$ whenever 5 divides $H$. We obtain

$$
H=n^2\ \Longrightarrow\ (B)=J(n)^2,
\qquad
H=5n^2\ \Longrightarrow\ (B)=(2+\theta)J(n)^2.
$$

This route avoids a separate calculation of splitting at each prime dividing the factor. The [passage to elements](FirstPrimes/NormBridge.lean) now uses a generator of $J(n)$. The remaining unit is positive at every real place.

### Why the unit disappears

The [sign certificate](FirstPrimes/Signs.lean) starts from a real root isolated by the intermediate value theorem between $1.98422940262895$ and $1.98422940262896$. Iterating $t\mapsto2-t^2$ preserves the root equation. Lean checks the signs of 19 consecutive values by rational interval arithmetic.

~~~text
Iterate     0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18
Sign        + − − − + + + + − −  +  −  −  −  +  +  +  +  −
~~~

The [signature proof](FirstPrimes/Signatures.lean) uses the first ten values as images of $\theta$ and the first ten iterates in the ring as units. Evaluating unit $j$ at place $i$ gives value $i+j$ in this table. The product of units with indices $0,1,2,3,4,6,7$ is negative only at the first place. Shifting these seven indices cyclically gives a separate sign change at each place. Lean checks the entire sign matrix and proves that products realize all $2^{10}$ sign patterns.

If $O$ is integrally closed, the [unit bound](FirstPrimes/UnitBound.lean) identifies it with the integer ring of its fraction field. Mathlib’s Dirichlet unit theorem gives at most nine free generators and one cyclic torsion generator. Reducing each exponent modulo two gives at most $2^{10}$ classes up to multiplication by a square. Squares preserve all ten signs. Since the signs already distinguish $2^{10}$ classes, every totally positive unit belongs to the class of 1.

The principal ideal hypothesis implies integral closure. The element $B$ would therefore be an actual square or $2+\theta$ times a square. The earlier [modulo-four argument](FirstPrimes/Index25.lean) excludes both. The [substitution proof](FirstPrimes/FiveFamily.lean) checks positivity of the trace, positive discriminant and coprimality at every higher power. The [final file](FirstPrimes/Conductor25.lean) puts the steps together.

### What is still assumed

The hypothesis `[IsPrincipalIdealRing FirstPrimes.Index25.O]` appears in the printed [statements](statements.txt). The [paper](../lucas/lucas.md) gives a proposed argument through an integral basis, a discriminant calculation, Minkowski's bound and explicit generators. Lean has yet to verify that argument. A theorem can have this hypothesis and still show only Lean's standard axioms in [the dependency report](axioms.txt).

The [even-C repair](../lucas/audit/audit.md) uses a different argument at higher powers and is outside this theorem. The general primitive-divisor and product classifications still require additional work.
