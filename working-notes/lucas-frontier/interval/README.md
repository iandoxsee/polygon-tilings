# Which changes of sign survive?

For odd $m\ge5$, choose the odd lift of $x\bmod m$ and put
$$
 F_m(x)=\sum_{\substack{m/4<j<m/2\\(j,m)=1}}\lfloor xj/m\rfloor\bmod2,\qquad
 T_m(x,u)=F_m(xu)+F_m(x).
$$
The lift is unique modulo $2m$, which suffices for parity. We test every nonzero residue $x$ (including nonunits) and every unit $u$. A **period** is a unit $t$ such that $T_m(tx,u)=T_m(x,u)$ for all those tests. The signs $\pm1$ are always periods by reflection.

| Question | Result | Evidence |
|---|---|---|
| Any interval, any odd modulus? | [A divisor-by-divisor criterion](general.md) handles noncyclic groups, nonunit inputs and repeated differences. | [Checks](general.txt) |
| Several missing primes? | A common nontrivial action of odd order modulo periods suffices. | [Joint differences](joint.md) |
| Which multipliers preserve the changes? | Only $\pm1$ through ten million, except $\pm4$ at 15. | Exhaustive finite calculation below |
| What happens for an arbitrary interval at a prime? | A polynomial gcd gives the exact criterion, including products of differences. | [Derivation and worked example](binary.md) |
| What if many coefficient primes impose the same condition? | One quotient of units can handle them simultaneously. | [Ten levels](../descent.md) and [an infinite family](tower.md) |
| What about many prime divisors of the index? | Each additional prime costs a known amount in the sign calculation. | [Composite extension](composite.md) |
| What if the endpoint is irrational? | An analogous binary calculation can be averaged over test primes. | [Density draft](../sieve/density-one.md) |

## Beyond the finite search

The [tower proof](vertical.md) proposes that for each **fixed finite set of odd primes**, all sufficiently large levels built from that set have only the expected periods. Its [internal review](vertical-review.md) includes a second derivation of the interval argument. The [small-deficiency test](horizontal.md) also applies to prime and squarefree levels, where the tower argument gives no general threshold.

![The prime 17 fails at 9 but passes at 27.](lifts.svg)

For the real-root arithmetic, read the [worked family at 3](odd.md), [variant at 5](five.md) and [general argument](vertical.md). The [single-layer certificate](layer.md) tests a particular prime power without needing a general cutoff. A separate [audit](cross.md) checks the earlier composite and joint-difference arguments. The [density note](coverage.md) counts the extra primes admitted by the earlier sufficient condition.

**Lean coverage.** [BinaryIntervals](../../lean/FirstPrimes/BinaryIntervals.lean) formalizes the general gcd and divisor tests, the order criterion for repetition, joint survival and the doubling application. [BinaryCyclic](../../lean/FirstPrimes/BinaryCyclic.lean) checks convolution and the cyclic polynomial divisibility criterion. The number field arguments, sign ranks and density statements are research drafts.

## The exception is real

At $m=15$ use $j=4,7$. The table shows half the residues. Reflection supplies the other half.

| $x$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $F_{15}(x)$ | 0 | 1 | 1 | 1 | 1 | 0 | 0 |
| $F_{15}(4x)+F_{15}(x)$ | 1 | 1 | 0 | 1 | 0 | 0 | 1 |

The second row is constant on each gcd class. This is equivalent to being a period, since multiplication by units acts transitively on a gcd class by the Chinese remainder theorem. This refutes unrestricted absence of extra periods. It is **no counterexample to the Lucas conjecture**. Nor does it contradict the [Lean theorem](../../lean/FirstPrimes/QuarterObstruction.lean) guaranteeing at least one multiplier that changes a gcd class nonuniformly.

## How the finite bound was checked

The [search](periods.cpp) counts **4,999,998 odd levels**, including nonsquarefree ones, and **45,076,460 subgroups of prime order** in the respective groups of units modulo sign. The [log](ten-million.txt) has one survivor. There every multiplier was tested explicitly. The largest first disagreement in the chosen enumeration occurred at $x=52$. That observation played no role in the stopping rule.

1. Periods form a subgroup. Any extra period gives a nontrivial subgroup modulo sign, hence one of prime order. One generator of each such subgroup suffices.
2. Factor $m$ into prime powers. At odd prime order $r$ there is a unique sign lift with $r$th power 1. On each prime power the unit group is cyclic. The roots form a product of $a$ cyclic groups of order $r$ where $a$ counts the local orders divisible by $r$. Generate each local subgroup by raising units to the local order divided by $r$ until a nonidentity value appears. Normalize the first nonzero exponent to 1, giving exactly $(r^a-1)/(r-1)$ lines. Reassemble by CRT.
3. For involutions test roots of $t^2=1$ and $t^2=-1$, taking $1<t<m/2$. The second equation has two solutions on each prime power if every local order is divisible by four, and otherwise no global solution. The program asserts the expected total at each level.
4. Test $F_m(tx)+F_m(x)$ against its value at $\gcd(x,m)$ until the first mismatch or exhaustion. Inclusion-exclusion for coprimality becomes XOR over squarefree divisors $e$ of $m$. Substituting $j=e i$ gives unrestricted sums at $m/e$ with the same odd lift. The Euclidean floor-sum recursion removes whole parts of the slope and offset and exchanges the axes for the remaining lattice count. All products fit signed 64-bit integers for the stated cutoff.

The [second implementation](direct.cpp) computes the floors directly and checks every multiplier modulo sign through 6,001. It agrees on the [overlap](direct.txt).

**Application.** Under the hypotheses of [adjoining one missing prime](../missing.md), replace the requirement that powers of $\ell$ reach $\pm2$ or $\pm3$ by
$$
 5\le m\le10^7,\quad \ell\not\equiv\pm1\bmod m,\quad
 (m,\ell\bmod m)\notin\{(15,4),(15,11)\}.
$$
Indeed §§1–3 of that draft force $\ell$ to be a period under failure, before any power of it is taken. Section 5 gives the same implication at primes or rules out failure directly. The bound is on the radical $m$, so the exponents remain arbitrary. The arithmetic reduction is written mathematics. The [Lean result for doubling](../../lean/FirstPrimes/QuarterTwoThree.lean) and [the one for tripling](../../lean/FirstPrimes/QuarterTransport.lean) have no numerical cutoff for the composite cases they cover.

## Reproduce

Use C++17 with assertions enabled and Python 3.10+ with SymPy. Run in this directory.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra periods.cpp -o /tmp/periods
/tmp/periods 10000000 | diff - ten-million.txt
g++ -O3 -std=c++17 -Wall -Wextra direct.cpp -o /tmp/direct
/tmp/direct | diff - direct.txt
python3 -B general.py | diff - general.txt
python3 -B binary.py | diff - binary.txt
python3 -B independent.py | diff - independent.txt
python3 -B composite.py | diff - composite.txt
for check in cross coverage five odd layer vertical-check
do
  python3 -B "$check.py" | diff - "$check.txt"
done
~~~

The [binary checks](binary.txt) compare direct floors and polynomial correlations on every prefix at primes through 251, then test the projection and sample Lucas terms. The [independent checks](independent.txt) recompute the 73 ideal certificates with determinants and the 200 sign tests through prime level 10,000 with sine residues. The [composite checks](composite.txt) use the original level to compute projected signs directly and include all three possibilities for the location of the quadratic field. These checks do not certify infinite arithmetic arguments.
