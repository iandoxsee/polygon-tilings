# Four local tests for an infinite family of Lucas sequences

The same four tests work for real and nonreal roots. They certify every product of eligible primes above two, including arbitrary prime powers. The key is to repeat one test pattern at two different primes. The repeated pattern distinguishes a possible old divisor from the new prime we seek.

![At index 55, changing Q by the modulus gives a complex example with witness 661 and a real example with witness 109.](orbit-family.svg)

## The theorem checked by Lean

Write $U_0=0,\ U_1=1,\ U_{j+2}=P U_{j+1}-Q U_j$ and $\Delta=P^2-4Q$. The project uses a plus sign in its recurrence, so the Lean arguments are `P (-Q)`. Set

$$
L=(97,281,41,113),\qquad M=97\cdot281\cdot41\cdot113=126281681.
$$

Call a prime $p$ eligible if $p\bmod 7\in\{2,3,4,5\}$ and either of the following holds.

* The Legendre symbols of $p$ at 97 and 281 differ.
* All four Legendre symbols of $p$ at the primes in $L$ equal $+1$.

**Theorem** ([Seven.family](OrbitFamily.lean)). Suppose $P,Q$ are coprime integers and $Q\equiv 54990P^2\pmod M$. For every $n>2$ whose prime divisors are eligible, some prime $\ell$ satisfies

$$
\ell\nmid\Delta,\quad \ell\nmid U_j\ (1\le j<n),\quad v_\ell(U_n)\ \text{is odd}.
$$

In particular, for $P=1,\ Q=54990+Ma$ with any integer $a$, we can take any product above two of $2,3,5,11,17,47,59,61,73,89$ with arbitrary nonnegative exponents. [Seven.examples](OrbitExamples.lean) checks this subfamily.

The Chinese remainder theorem and the prime number theorem in arithmetic progressions give relative density $(4/6)(1/2+1/16)=3/8$ among **primes**. Indeed the two symbol conditions are disjoint and the four signs are independently balanced on the reduced classes modulo $M$. This density calculation is separate from the Lean proof. No density claim about composite indices is needed.

## Why four tests suffice

**1. Isolate the factor for the current index.** [OrbitProduct.lean](OrbitProduct.lean) proves the integral identity $U_n=\prod_{1<d\mid n} A_d$ for every $n\ge 1$ and all integer coefficients. Here $A_2=P$ and the higher factors are the paired cyclotomic expressions in [CyclotomicValue.lean](CyclotomicValue.lean). To avoid division by the difference of the roots, write the roots in an algebraic closure as $gy,y$. If $Q=0$ take $g=0,\ y=P$. The recurrence gives $U_{k+1}=gyU_k+y^k$, whence

$$
U_n=y^{n-1}\sum_{i=0}^{n-1}g^i,\qquad A_d=y^{\varphi(d)}\Phi_d(g).
$$

Factor the geometric sum and use $\sum_{1<d\mid n}\varphi(d)=n-1$. Both sides come from integers. The identity holds even at a repeated root.

**2. Read three positions at four primes.** Label the classes $\pm1,\pm2,\pm4$ modulo 7 by $0,1,2$ in that order. Write $t(j)$ for the label and let $f=(1,0,0)$. For $P=1,Q=54990$ and $7\nmid j$ the Legendre symbol of $U_j$ at each test prime $l$ equals $(-1)^{f(t(j)+r)+c+bj}$, with positions read modulo three.

| $l$ | Rotation $r$ | $c$ | $b$ |
|---:|---:|---:|---:|
| 97 | 1 | 0 | 0 |
| 281 | 1 | 0 | 0 |
| 41 | 2 | 1 | 1 |
| 113 | 0 | 0 | 1 |

Check the first six terms and use $U_7\equiv0$ and $U_{j+7}\equiv U_8U_j\pmod l$ to continue. For the whole coefficient family the term gets multiplied modulo $l$ by $P^{j-1}$. Coprimality forces $l\nmid P$, so this changes only $c,b$. Lean checks the table and the transfer. In particular $U_n\ne0$ follows from the tests.

**3. Force a negative sign while keeping two signs equal.** Möbius inversion on the product removes $c+bj$ because the constant contribution is zero and $\varphi(n)$ is even for $n>2$. The remaining operation on $f$ applies a binary difference for each distinct prime divisor, followed by a shift accounting for repeated factors. Every eligible prime rotates by one or two positions. A difference on the three positions takes a nonconstant binary word to another nonconstant word. Indeed a constant difference would sum to zero around the odd cycle, hence would vanish, forcing the original word to be constant. All rotations are represented, so some $A_n$ symbol is negative. The symbols at 97 and 281 agree because they use the same rotation. See [the odd orbit argument](odd-orbit.md) and [the character certificate](OrbitCertificate.lean).

**4. Eliminate old primes.** By the [order and valuation argument](orbit-witness.md), absence of a witness would force $A_n=\pm2^e q^b z^2$ with $q$ the largest odd prime dividing $n$ and its factor omitted for powers of two. Each test prime is 1 modulo 8, so the sign and the power of two are invisible. A negative symbol thus requires an odd exponent of $q$. Eligibility now forces the two equal test symbols to differ, a contradiction.

At $n=55$ the four symbols of $A_{55}=U_{55}/(U_5U_{11})$ are $(-,-,-,+)$, while the symbols of $11$ are $(+,-,-,+)$. This exhibits both obstructions in a single example.

## Verification and limits

From this directory with the adjacent Lean project installed, run

```bash
bash verify_orbit_family.sh | diff - orbit-family.txt
python3 -B audit_orbit_family.py
```

The [Lean 4.24 log](orbit-family.txt) records ten axiom checks with only the standard axioms of Lean. The [independent integer checks](audit_orbit_family.py) verify the illustrated witnesses and strip all primes dividing the discriminant or any previous positive-index term from each eligible term through 300 for four sequences, 536 checks in total. Nonsquareness of the remainder gives a witness.

The divisor product is unconditional. The witness theorem still requires the coefficient congruence and prime eligibility. For instance multiplication by $p\equiv\pm1\pmod7$ acts trivially and kills the binary differences. This proof leaves Granville's general question open.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization and checks.
