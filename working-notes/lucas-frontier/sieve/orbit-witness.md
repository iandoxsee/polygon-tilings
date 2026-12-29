# From character rows to a first divisor of odd valuation

**Compiled conditional theorem.** The [odd-orbit proof](odd-orbit.md) constructs tests for a Lucas sequence. Given the character rows and the other inputs below, Lean now derives the actual strict witness statement at any eligible $n>2$. Neither the parity of the coefficients nor the sign of the discriminant is restricted.

For example, with $P=22,Q=225$, look at $n=55$. A prime shared by the index and its cyclotomic factor can only be 11 by the order bound. At the two test primes 41 and 113 the factor is a nonsquare. Yet 11 is a nonsquare at just one of them. This is the point of repeating a row.

![The quotient has nonsquare residues at 41 and 113. The integer 11 gives one square and one nonsquare.](orbit-witness.svg)

A direct check finds the prime 18701 at index 55. This numerical illustration is independent of the formal proof.


```python
from math import isqrt
u = [0, 1]
for j in range(2, 56):
    u.append(22*u[-1] - 225*u[-2])
C, rem = divmod(u[55], u[5]*u[11])
assert rem == 0
assert [(C % l, pow(C,(l-1)//2,l), pow(11,(l-1)//2,l))
        for l in (41, 113)] == [(13,40,40),(78,112,1)]
p = 18701
assert all(p % i for i in range(2, isqrt(p)+1))
assert (22**2 - 4*225) % p and all(x % p for x in u[1:55])
assert u[55] % p == 0 and u[55] % (p*p) != 0
```

## The proof checked by Lean

The project uses $U_{j+2}=P U_{j+1}+D U_j$, so $D=-Q$. Write $A(n)$ for the integer factor at $n$. The input `Factors P D A` says $U_j=\prod_{d\mid j,\ d>1} A(d)$ for all $j>0$. Take a list of the distinct primes of $n$ and $s=n/\operatorname{rad}(n)$.

1. In [OrbitWitness.lean](OrbitWitness.lean), start with the ratio $R(j)=U_j/1$ and replace it by $R(pj)/R(j)$ once for each listed prime $p$. After processing primes with product $m$, the surviving factors are $A(d)$ with $1<d\mid mj$ and $\gcd(m,mj/d)=1$. Thus at the end $R(s)=A(n)$. The actual equality uses cross multiplication and needs no division.
2. [OrbitArithmetic.lean](OrbitArithmetic.lean) evaluates this recursion using Legendre symbols. A row at a prime $\ell$ specifies the character of each relevant $U_j$ by $(-1)^{f(\rho(x_j))+c+jb}$ with constant bits $b,c$. Here $x_j$ records the index class and $\rho$ is a rotation. This absorbs the difference between $j$ and $j-1$ in the constant. The first step removes $c$. Any odd step removes the linear term. If two is the only prime, $s$ is even, with the same effect. No denominator can vanish at the test prime because the symbol of the numerator times the denominator is a sign.
3. [OddOrbit.lean](OddOrbit.lean) supplies a nonzero output bit. The shifts must each have the given odd-period step as an iterate, the starting word must vary under that step, and the rotations must commute with the shifts and cover all classes at $x_s$.
4. Let $q$ be the largest odd index prime, or take $q=1$ if absent. Every test prime is $1\bmod8$. Either $q$ is a square unit at every test or two tests for the same rotation give different symbols for $q$. Factoring $|A(n)|$ then forces an odd valuation at a prime outside $\{2,q\}$.
5. The existing [order and multiplicity results](../../lean/FirstPrimes/CycloOrder.lean) imply that this prime is outside the discriminant, first divides at $n$ and has unchanged valuation in $U_n$. The final theorem `orbit_witness` concludes `∃ p, FirstPrimes.Lucas.OddAt P D p n`.

## Scope and reproduction

The theorem assumes coprimality, $U_n\ne0$, the divisor product, correct index and shift data, and the stated Legendre rows and comparison at $q$. The construction of those data for the general coefficient families, including the Chebotarev and density arguments, remains outside this formalization. The rows are hypotheses on the sequence values themselves, before taking any quotient.

With the adjacent Lean project available, run `bash verify_orbit_witness.sh | diff - orbit-witness.txt`. The [script](verify_orbit_witness.sh) rebuilds the four local modules. The [log](orbit-witness.txt) records the full theorem type and the six axiom checks from [OrbitChecks.lean](OrbitChecks.lean). The version banner can vary across systems.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization and checks.
