# Two new primes from the signs of two factors

**Research draft.** Ian Doxsee used Astra 6.3 extensively for this argument, its tests and the accompanying Lean development. Independent review is pending. The argument uses a classical prime equidistribution theorem. The algebraic construction, sign counts and density calculation are written mathematics.

Take coprime nonzero integers $P,Q$ with $P$ even, $Q$ odd and $P^2<4Q$. Write $Q=D u^2$ with $D$ squarefree and $u>0$. Set $e=1$ for $D\equiv1\pmod4$ and $e=2$ otherwise. In the sequence $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$, a **witness** is a prime outside $P^2-4Q$ that first appears at the indicated positive index and has odd valuation there. Here $Q>1$ and the root ratio has infinite order since its trace $P^2/Q-2$ is a nonintegral rational.

**Claim.** Fix any odd $b>1$ divisible by $D$, with arbitrary prime factors and exponents, and any finite $k\ge2$.

* A positive proportion of primes $q$ give **at least two distinct witnesses, both 3 modulo 4**, simultaneously at all $e b q^j$ for $2\le j\le k$.
* The same holds starting at $j=1$ if the four states below occur for $b$. For **every** prime $r>8b$, replacing $b$ by $br$ guarantees this condition. The factor $r$ is fixed before taking the density in $q$.

The primes furnishing the witnesses may vary with the index. This adds multiplicity information to the [earlier one-witness work](rotation-cube.md). It gives neither all exponents for one $q$ nor a consecutive cutoff. The fixed coefficients do not change as the primes vary.

## 1. What the product forgets

The [unsigned test](trace-depth.md) always loses its signal with three or more odd index primes. Two negative factors can have positive product. We can still detect **both** factors changing sign.

![At index 105, opposite labels flip both signs before the cutoff.](norm-cells.svg)

For odd $m$ divisible by $D$ with at least two distinct prime divisors, take $n=em$, $d=\varphi(m)/2$. Use the two coprime integer factors $N(T+|P|),N(T-|P|)$ of $C_n$ from [the norm construction](twin-norm.md#2-the-two-factors). Here $z=\exp(2\pi i/m)$ and $T=\sqrt Q(z+z^{-1})$ if $e=1$, or $\sqrt{-Q}(z-z^{-1})$ if $e=2$. Assume for now
$$
                 Q^{d/2}\equiv1\pmod4. \tag{1}
$$
This holds if there are at least three distinct prime divisors of $m$, or if one is 1 modulo 4. The evenness of $\mathrm{Tr}(1/T)$ gives $N(T\pm |P|)\equiv N(T)\pmod4$. For this parity alone, doubling permutes the units modulo $m$ in an even number of cycles, as in [the trace argument](twin-norm.md#4-the-second-residue-calculation). The cycle length divides the least common multiple of the prime-power totients, at most half their product. Also $|N(T)|=Q^{d/2}$.

If both factors have sign opposite to $N(T)$ then **both absolute values are 3 modulo 4**. Each contains a prime 3 modulo 4 to odd order. Coprimality separates them. By [the order argument](twin-norm.md#1-a-criterion-independent-of-the-signs) only the largest prime of $m$ can be old. Thus we have one witness, and two if that prime is absent from $C_n$. Condition (1) matters. If its left side is 3, the same sign changes give absolute residues 1 modulo 4.

For instance take $(P,Q,m)=(4,121,105)$. The absolute factors are $4360607864795249573032799$ and $4532185664512999410284639$, both 7 modulo 8. The primes 631 and 419 respectively occur once. Neither divides the index, and both are witnesses.

## 2. Count the signs without computing a norm

Put $\chi(j)=(j/D)$ with the trivial convention for $D=1$. For any odd multiple $b$ of $D$, keep a pair of bits $H_b(t)$ for $t\ge0$. Start at $00$. For each integer $0<j<t$ coprime to $b$, use this table. Flip the first bit for a positive label and the second for a negative label.

| $e$ | Allowed $j$ | Label | $\theta$ |
|---|---|---|---|
| 1 | odd | $(-1)^{(j-1)/2}\chi(j)$ | $2\arcsin(|P|/(2\sqrt Q))/\pi$ |
| 2 | all | $(-1)^j\chi(j)$ | $\arcsin(|P|/(2\sqrt Q))/\pi$ |

**Sign rule.** Both signs change exactly when $H_m(m\theta)=11$. The angle $\theta$ is irrational, since a rational angle would make the root ratio a root of unity.

To see the rule, move the parameter from zero to $|P|$. A conjugate of $T$ with absolute value below the endpoint changes one sign, determined by its own sign. Quadratic Gauss sums give the factor $\chi(a)$ at the embedding $z\mapsto z^a$. We may reverse all labels simultaneously.

* For $e=1$ use the unique odd $0<j<m$ congruent to $\pm4a$ modulo $m$. Choose the sign of $a$ so $4a=hm+j$. Then $h$ is odd and $\chi(a)=\chi(j)$. The cosine has magnitude $\sin(\pi j/(2m))$ and sign $-(-1)^{(h-1)/2}$, a fixed sign times $(-1)^{(j-1)/2}$ by reduction modulo four.
* For $e=2$ use $0<j<m/2$ congruent to $\pm2a$ modulo $m$. Choose $2a=hm+j$. Then $h$ has parity $j$, and $\chi(a)=\chi(2)\chi(j)$. The sine is $(-1)^j\sin(\pi j/m)$.

These are bijections on inverse pairs. Multiplying the magnitudes by $2\sqrt Q$ gives the asserted thresholds. In the example the cutoff is about $12.22$. Only 1 and 11 qualify, with opposite labels.

## 3. Why the same prime can work at many powers

The path $H_b$ is periodic with period $L=8b$. For the first row the labeled positions repeat every $4b$, for the second every $2b$. Two copies cancel in parity. Both labels occur, by shifting a unit by $2b$ in the first row or by $b$ in the second. Thus at least three of the four states occur on open unit intervals. Two states alone would permit only one type of flip. Among any three states are two complementary ones, differing by $11$.

If $q$ is an odd prime outside $b$, delete the positions divisible by $q$. For positive $t$ away from endpoints this gives
$$
 H_{bq}(t)=H_b(t)+S_q H_b(t/q). \tag{2}
$$
Addition is bitwise modulo two. The permutation $S_q$ either fixes or swaps the bits according to the multiplier of the label on replacing $j$ by $qj$. That multiplier is $(-1)^{(q-1)/2}\chi(q)$ in row one and $\chi(q)$ in row two. Higher powers of $q$ do not affect the deletion rule.

First take $q\equiv1\pmod{4D}$, so (1) holds for $m=bq^j$ and $S_q$ is the identity. Write $v_i=H_b(b\theta q^i)$. The desired condition for exponent $i\ge1$ is exactly $v_i+v_{i-1}=11$. For exponents 2 through $k$ we may prescribe $v_1,\ldots,v_k$ to alternate between any two complementary states. To include exponent 1, start with the complement of the fixed $v_0$ instead, which is possible if all four states occur.

The vector $(b\theta q^i/L)_{1\le i\le k}$ modulo one is equidistributed in the unit cube over these primes. Here we use the classical polynomial equidistribution theorem over primes (Vinogradov, see also G. Rhin, *Sur la répartition modulo 1 des suites f(p)*, Acta Arith. 23, 1973). In Weyl's criterion each nonzero integer combination is a polynomial with irrational leading coefficient. Inserting the additive character expansion of the residue-class indicator adds only a rational linear term. The prime number theorem in fixed arithmetic progressions supplies the normalization. Thus the prescribed open unit intervals in a period give relative density at least $L^{-k}$ within the progression. The resulting lower density among all primes is at least $L^{-k}/\varphi(4D)$.

For sufficiently large $q$, the largest index prime $q$ cannot be old in any of these factors. Indeed $q\mid C_{ebq^j}$ would give reduced order $eb$ and hence $q\mid U_{eb}$, a fixed nonzero integer. Discard its finitely many prime divisors. This proves the two-witness conclusion.

Finally, let $r>L$ be prime. The visited state set $V$ of $H_b$ has size at least three. Every target is a sum $v+S_r w$ with $v,w\in V$, since two subsets of size three in a four-element group intersect. Choose an open unit interval for $w$. As $t/r$ runs through it, $t$ traverses an interval longer than $L$, so $H_b(t)$ attains $v$ on an open subinterval. Equation (2) gives the target for $H_{br}$. The jumps are at integers, hence each attained state also occupies an open unit interval. This proves the assertion about adding a prime.

## 4. A concrete density and a limitation

For $(P,Q)=(2,3)$ and $b=15$, the four lengths in a period of 120 are $48,32,32,8$ in order $00,10,01,11$. Here $15\theta$ lies between 2 and 3 and both early labels are negative, so $v_0=00$. For every large prime $q$ outside 15, condition (1) holds and swapping fixes both $00$ and $11$. Thus **one fifteenth of primes** meet this sufficient sign test at $30q$, giving at least two witnesses. At all $30q^j$ for $1\le j\le k$ simultaneously, the fraction passing this test is
$$
 (1/15)^{\lceil k/2\rceil}(2/5)^{\lfloor k/2\rfloor}.
$$
This is an exact density for the test only. For $b=3$ the length of state $11$ is zero. The first-exponent qualification cannot simply be dropped from the argument.

[Reproduce the tests](audit_norm_cells.py) with Python, SymPy and mpmath in this folder. The program compared 256 traces exactly using Ramanujan sums, checked 1,215 pairs of numerical norm products against integer cyclotomic factors, and verified 152 signed certificates with the index primes absent. Numerical products are cross-checks. The [Lean file](TwinReturn.lean) proves the final arithmetic implications with parameter $c=1$ for this note and $c=0$ for the unsigned test. It assumes the split, residue classes and disjointness away from the index. It does not prove the equidistribution or the sign rule.

### Checking the Lean implications

Use the [clean project's sources at this revision](https://github.com/iandoxsee/lucas-primitive-divisors/tree/0d142e6cf3626fc67875929f382d84b9d30c654e) with Lean 4.24.0. From that project, with the path to this note's Lean file substituted, run

~~~sh
lake build FirstPrimes.Primitive.SampleSigns
lake env lean -DwarningAsError=true /absolute/path/to/TwinReturn.lean
~~~

The printed dependencies of `one`, `two`, `once`, `coprime` and `nonvanishing` are `propext`, `Classical.choice` and `Quot.sound`.
