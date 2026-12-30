# A prime set invisible to the first three grid tests

**Counterexample to a proposed shortcut.** The [grid calculation](grid.md) needed only starting multipliers $a=1,2,3$ for every radical through 15001. Here all three tests give zero on **every** interior grid candidate for every shift. Their arithmetic targets are zero too.

Each prime supplies a binary difference. On a cyclic group of order a power of two, sufficiently many differences compose to zero. We give two repairs, including one using just $a=5$.

![All candidates pass the first tests. Starting at four leaves two and at six removes both.](cancellation.svg)

## 1. The family

Take a prime $q$, $L=2^k\mid q-1$ and a squarefree product $h$ of at least two distinct primes $3<r<q$. Require their orders $o_r$ modulo $q$ to divide $L$ and be at least four. Assume
$$
                      \sum_{r\mid h,\ r\ \mathrm{prime}} L/o_r\ge L. \tag{1}
$$
Set $N=hq^{b+1}$ for any $b\ge1$, $K_t=\lfloor tN/(2q)\rfloor$ for $1\le t<q$. For $a=1,2,3$ and $1\le c<q$ we claim
$$
 \begin{aligned}
 F_N(K_t,a+cN/q)+F_N(K_t,a)&=0,\\
 D_N(a+cN/q)+D_N(a)&=0.
 \end{aligned}\tag{2}
$$
Here $F_N$ sums the parities of least absolute residues of the multiplier times the unit positions through the cutoff. The correction $D_N$ sums inverse-residue parities at moduli $N/v$ for squarefree $v\mid N$, with nonunits contributing zero. See [the definitions](grid.md#1-the-two-targets).

Take $q=147457$, $L=16384$. List the eligible primes in decreasing order of $L/o_r$, breaking ties by decreasing prime. Take the first 625. Their weights sum to 16384 and their product has 2991 decimal digits. The [certificate](audit_cancellation.py) checks these facts by integer arithmetic.

This disproves sufficiency of three starting multipliers for the grid step. It gives no Lucas counterexample. The grid step treats the candidates **after** the lower-conductor reduction. We make no claim that all cells separate at this radical.

## 2. A cancellation lemma

For $a=1,2,3$ choose a sign so that $v^*=\pm v\equiv1\bmod 2a$ for $v\mid h$. Use the positive sign for $a=1$. This is a multiplicative rule since the units modulo 4 or 6 are just the two signs. Then
$$
      \#\{v\mid h:v^*\equiv x\bmod q\}\equiv0\bmod2
      \quad\text{for every }x . \tag{3}
$$
Fix a generator $g$ of the order-$L$ subgroup modulo $q$. Write $r^*=g^{j_r}$ modulo $q$. Negation preserves the order since $o_r$ is a power of two at least four. Thus $L/o_r\mid j_r$. In $\mathbb F_2[X]/(X^L-1)$ form
$$
                   \prod_{r\mid h,\ r\ \mathrm{prime}}(1+X^{j_r}).
$$
Each factor is divisible by $(1+X)^{L/o_r}=1+X^{L/o_r}$. The product vanishes by (1), since $(1+X)^L=1+X^L=0$. Its coefficients count exactly the subsets in (3). The [Lean theorem](GridCancellation.lean) proves the ring calculation in any commutative ring where two is zero, given the exponent divisibilities, order identity and total weight inequality.

## 3. Why the interval counts cancel

For any positive odd $i$ and any $y\ne0\bmod q$, count integers
$$
              1\le j\le i q h/(2a),\qquad (j,h)=1,\qquad j\equiv y\bmod q .
$$
This count is even. By inclusion-exclusion modulo two its summand for $v\mid h$ counts through $zq/(2a)$ in residue $x$, where $z=ih/v$ and $x=y/v\bmod q$. Use $1\le x<q$. The summand is
$$
          C(z,x)=\left\lfloor \frac{z}{2a}+1-\frac{x}{q}\right\rfloor\bmod2.
$$
For signed odd $z$ this formula satisfies $C(-z,q-x)=C(z,x)$ since $z/(2a)-x/q$ is nonintegral. Also $C(z+2a,x)=1+C(z,x)$. We may therefore replace $v$ by $v^*$ in both arguments.

Write $v^*\equiv1+2a\,e_v\bmod 4a$ for a bit $e_v$. These bits add on products, and the inverse of this residue equals itself. Thus
$$
                C(ih/v^*, y/v^*)=C(ih,y/v^*)+e_v
$$
with second arguments reduced modulo $q$. The first terms sum to zero by (3), the bits because each prime belongs to an even number of subsets. This also proves evenness with no residue prescribed among units, by summing over $y$.

In the [crossing formula](grid.md#4-a-finite-test-for-every-exponent) the lower endpoints are $i h q^b/(2a)$, so apply this count with $i$ replaced by $iq^{b-1}$. The upper endpoints are covered by whole or half blocks at $a=1$. The first equality in (2) follows.

## 4. Why the inverse terms cancel too

Terms with $q\mid v$ are unchanged by the shift. For $v\mid h$ put $H=q^bh/v$. Look at the term for $a+cN/q$ with modulus $qH$. Its least signed inverse $x$ satisfies
$$
 ax=1+jH,\qquad -aq/2\le j<aq/2,\qquad j\equiv -cv/a\bmod q .
$$
Indeed the last congruence uses $q\mid H$, so $x\equiv1/a\bmod q$. The first equation requires $j\equiv-1/H\bmod a$, and these conditions determine $j$ uniquely. See [the signed interval calculation](grid.md#4-a-finite-test-for-every-exponent).

Except when $a=2,c=0$, $j$ is strictly inside the interval. Negating $v$ negates $H$ and $j$ in the formulas, leaving $x$ unchanged. Replace $v$ by $v^*$ as before. Now $H$ modulo $2a$ is fixed. Hence the parity of $(1+jH)/a$ depends only on $v^*\bmod q$, so the sum vanishes by (3). In the exceptional case the magnitude of the inverse is $(qH-1)/2$. Its parity is a constant plus the bit $[(v\bmod4)=3]$, again with even total. This proves (2).

## 5. A repair using 18 comparisons

For the explicit example, the [verifier](audit_cancellation.py) certifies the following statements on the entire grid, for both targets and every $b\ge1$.

| Starting multiplier | Shifts $c$ | Remaining labels $t$ |
|---|---|---|
| 1, 2, 3 | All | All 147456 |
| 4 | 1 through 17 | 36864 and 110593 |
| Then 6 | 1 | None |
| Alternatively, 5 alone | 1 through 20 | None |

This works without enumerating the $2^{625}$ divisors. To compute the interval parities at an intermediate product $f$, store $B_f(i,y)$, the parity of the count through $iqf/(2a)$ in nonzero residue $y$ modulo $q$, excluding multiples of primes of $f$. Appending a new prime $r$ gives
$$
                B_{fr}(i,y)=B_f(ir,y)+B_f(i,y/r).
$$
The second term deletes multiples of $r$ by dividing them through by $r$. Indices $i$ reduce modulo $4a$ by two complete periods. At $f=1$ the array is a floor count. Thus computing these arrays takes $O(aq)$ operations per prime. The upper endpoint always vanishes by §3 at $a=1$. For each shift cumulate the lower-endpoint bits over odd labels $i<at$ as in the grid formula.

For the inverse terms, store divisor parities by the two residues modulo $4a$ and $q$. Each prime adds a permuted copy of the previous table by multiplication of both residues. This gives all inputs to §4 even for $a=4,5,6$ without any sign normalization. All the primes in this example exceed 6. The shift rows at $4,6$ are unchanged with $b$ since $q\equiv1$ modulo 16 and 24. At 5 it suffices to check four exponents since $q^4\equiv1\bmod20$.

**Separation on the grid.** Take the first 12 shifts at $a=4$ and the first 20 at $a=5$. Record the 32 left-hand sign differences in (2) as one integer per label. Include zero for the two extreme cutoffs identified together. Exact sorting gives **147457 distinct integers** in each of the four exponent classes. Thus these rows also separate all grid positions from one another, with arbitrary exponent on $q$. This check says nothing about collisions between arbitrary cutoffs off the grid.

~~~sh
python3 audit_cancellation.py --weights
python3 audit_cancellation.py  # requires NumPy
# From the repository Lean project with mathlib built
# lake env lean ../lucas-frontier/sieve/GridCancellation.lean
~~~

The repair is specific to this family. We have neither proved a universal bounded list nor shown that every bounded list must fail. The reusable observation is that normalized divisor parities can identify a whole set of useless rows before searching for replacements.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof draft, computations and partial formalization.
