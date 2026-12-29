# How much of the Lucas question is covered?

[Granville, §7](https://arxiv.org/abs/1212.6306) asks for a threshold **for each fixed non-periodic Lucas sequence**, beyond which **every** index has a primitive prime divisor of odd valuation. In our convention $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$, so his $c=-Q$. We take coprime nonzero integer coefficients and a nontorsion root ratio. A witness must also avoid $\Delta=P^2-4Q$. The question remains open here.

## Results for individual indices

| Roots | Coefficients | Indices or restriction | Status |
|---|---|---|---|
| Real | $P,Q$ odd | All $n\ge13$ | [End-to-end Lean](../../lean/proof.md) |
| Real | $Q\equiv2\pmod4$ | All $n\ge7$, also 4 and 5 | [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) |
| Real | All | Every $Hq^e\ge13$ for an odd prime $q\nmid P Q\Delta$ first occurring at $H$, every $e\ge1$ | [New return draft](return-rank.md), local step in Lean |
| Complex | $Q\equiv2\pmod4$ | Every squarefree $n>30$ and [prime powers and their doubles](digits.md) in the indicated ranges | [Squarefree proof draft](squarefree-complete.md) |
| Complex | $Q\equiv2\pmod4$ | Odd $N$, $q^2\mid N$, $a>1$, rank and size condition below, at $N,2N$ | [New draft, §4](angle-lock.md#4-when-the-larger-prime-is-repeated) |
| Complex | All | A test on the angle at $D$ under the rank and size condition, with the separate squarefree result above for $Q\equiv2\pmod4$ | [New angle draft](angle-lock.md) |
| Complex | $Q\equiv2\pmod4$ | Three gaps for the returning-prime case with a proper lower level, without a sign rank bound | [New two-level draft](separated.md), partial Lean |
| Both | Local congruence conditions | All exponents in selected families, including $13^a29^b$ for $(4,3)$ and $(2,5)$ | [Lean-checked examples and transfer](mixed-tower.md) |

Remove a single 2 from $n$ when $n\equiv2\pmod4$ to get $N$, otherwise take $N=n$. Let $q$ be the largest prime of $N$, assumed odd. Set $a=\operatorname{rad}(N/q^{v_q(N)})$, $D=N/(aq)$. The new rank and size condition is $q>12a$ at full sign rank, or $q>24a(\delta+1)^2(\delta+2)$ at positive codimension $\delta$. It does not constrain the number of prime factors separately. It can be very restrictive for comparable primes. For complex roots with angle $\theta=\arccos(|P|/(2\sqrt Q))$, failure then requires
$$
 \|2D\theta/\pi\|\le8/q\quad(PQ\text{ even}),\qquad
 \|6D\theta/\pi\|\le24/q\quad(PQ\text{ odd}),
$$
in the scope of the angle draft. For a fixed sequence with $D=1$ these left sides are fixed and positive. For changing $D$ the angle can approach a rational boundary.

**Concrete overlap.** At every $3\cdot2689^e$, $e\ge1$, the drafts give a witness both for the real pair $(392,391)$ and for every complex-root pair with $Q\equiv2\pmod4$. The rank is 1342 out of 1344. A second example works at $15\cdot181^e$. See [the derivation](angle-lock.md#shared-indices-for-real-and-complex-roots). These are statements about different sequences at common indices. The two roots of one real quadratic are either both real or a complex-conjugate pair.

## What the statistical results say

* [All integer indices](../../../dominoes/lucas-density.md). The density-one draft covers both signs, including slowly varying coefficients. A density-zero exceptional set may still contain infinitely many indices.
* [All exponents simultaneously](rotation-cube.md). For a fixed complex-root sequence, multiplier $M$ and dimension $r$, the draft covers **every** positive exponent vector on all but $O(X^{r-c})$ ordered tuples of distinct prime bases through $X$ for some $c>0$. See also the [growing dimension extension](growing-cube.md). The prime bases themselves can be exceptional. For real roots the [earlier bound](power-box.md) allows an exceptional set that depends on the exponents.

## Audit and next proof obligations

The real calculation removes the old prime from the list of possible obstructions at mixed indices. It gives no contradiction yet for a genuine square $C_n$. A full-term Jacobi symbol can lose all information in this case. Look for divisors that keep a nontrivial symbol. On the complex side the periodic filter avoids the exponential cost of treating every divisor separately. A direct proof that the particular difference of two masks cannot lie in the sign orthogonal complement would bypass the general codimension bound. The two-level obstruction still needs the interior digits and has no proper level for squarefree $h$ at $e=2$. The [previous checkpoint](checkpoint-rotations.md) gives the context for these routes.

Two warnings. The complex sequence $(1,2)$ fails at 30 despite the return of 5 from 6. Also the folded parity mask can vanish at an unexpected cutoff for an even cofactor, for example $a=6,q=73,k=217$. This is why the exact endpoint proof in §4 retains odd $N$.

From this directory, with the [Lean project](../../lean/) dependencies installed, Python 3.10+ and SymPy, run

~~~sh
set -o pipefail
bash verify_returns.sh | diff - returns-lean.txt
python3 -B audit_return_rank.py
python3 -B audit_angle.py
python3 -B audit_return.py
python3 -B testlevels.py
~~~

[Recorded Lean output](returns-lean.txt) covers 11 declarations including the three previous projection lemmas. The new files prove the local quotient calculation and exclusion given the test symbol, the diagonal identities, and the elimination of a common table with matching parity. They do not certify the complete new theorems. The audits are integer and binary calculations, with counts and assumptions in each note. These drafts need independent review. No priority claim is made.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the research, formalization, checks and writing.
