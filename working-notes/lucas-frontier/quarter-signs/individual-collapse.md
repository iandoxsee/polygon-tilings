# An obstruction for an individual Lucas sequence

[Prime tests](audit-collapse.py) · [Independent implementation](audit-collapse-direct.cpp) · [Results](audit-collapse.txt) · [General dimension bound](local-dimension.md) · [Lean](CollapseHeight.lean) · [Powers](CollapseTower.lean)

**Research draft for review.** The [previous argument](moving-window.md) controlled an exceptional count. Here the prime tests constrain one fixed input. A missing witness forces **the same small integer in the coefficients** to be divisible by every accepted test prime. This couples the local conditions to the [integer gap](height-gap.md). One test can also certify an unbounded family of indices without using the gap.

Let $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$ for coprime nonzero integers with $\Delta=P^2-4Q\ne0$ and $U_i\ne0$ for all $i>0$. A witness is a prime away from the discriminant, new at that index and of odd multiplicity. It is automatically odd at the indices here.

## 1. Two concrete conclusions

**All powers.** For any of the following rows take admissible $P,Q$ in the indicated residue classes modulo $\ell$, with $Q\not\equiv2\bmod4$. There is a witness at **every** $2^a p^b$, $a\ge0,\ b\ge1$.

| $p$ | $\ell$ | $P,Q\bmod\ell$ | first zero modulo $\ell$ |
|---:|---:|---|---:|
|73|293|3, 8|294|
|89|179|1, 8|20|
|127|509|1, 8|510|
|257|1543|1, 8|193|

The general criterion in §4 allows every residue pair satisfying a rank test. For $Q\equiv2\bmod4$ it still works if $a\ge2$ or $b\ge2$. The auxiliary prime need not be the witness. For instance 509 cannot divide any of the indicated terms at $2^a127^b$, because 510 never divides that index. It rules out failure through the conjugate factors.

**All $P$ for the ordinary square.** Take $n=p$ or $2p$, with $s=1$ or $-1$ respectively. Suppose $Q\not\equiv2\bmod4$. In the following ranges there is a witness for every admissible $P$ if the correction of [the exact criterion](squarefree-frontier.md) is 1. This means $p\nmid\Delta$ for $p$ and $p\nmid P$ for $2p$. The conclusion **also includes a correction** if $4\mid Q$, if $P,Q$ are odd, or if $P$ is even and $Q\equiv-s\bmod4$.

| $p$ | primes of the real field above 2 | auxiliary primes | bits in their product | upper bound on $\lvert Q\rvert$ |
|---:|---:|---:|---:|---:|
|73|4|600|9812|$2^{319}$|
|89|4|515|8449|$2^{224}$|
|127|9|346|5646|$2^{44}$|
|257|16|158|2597|$2^{12}$|

The coefficients can have either discriminant sign. We selected examples with multiple places over two, outside the single-place hypothesis of the [earlier descent](quartet-infinity.md). We have not screened out all overlap with earlier proofs at particular indices. The result of interest is the uniform implication in §§2–5. The four rows illustrate its size. There is no claim that these exponents are optimal.

## 2. Arithmetic input

Let $p\ge17$ be prime, $d=(p-1)/2$, $K=\mathbb Q(\zeta_p)^+$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$ for $1\le i\le d$. Assume the circular units have full **real signature rank**. A sufficient test uses the all-ones vector and the rows
$$
 (\lfloor ai/p\rfloor\bmod 2)_{1\le i\le d},\qquad 1\le a<p,\quad a\text{ odd}.
$$
These are the signs of $-1$ and of the sine quotients $\zeta_p^{(1-a)/2}(1-\zeta_p^a)/(1-\zeta_p)$, respectively. Full rank implies that the circular units span the units modulo squares by Dirichlet. The prime-conductor circular-unit index formula (Sinnott, or Washington, *Introduction to Cyclotomic Fields*, Chapter 8) gives odd ordinary class number. The full signatures give identical ordinary and narrow class numbers. Thus a quadratic extension of $K$ unramified at all finite places must be trivial by class field theory. This includes possible ramification at real places.

Write
$$
 B_i=P^2-Q(2+s\eta_i),\qquad \pi_i=2-\eta_i.
$$
At failure each $B_i$ has even valuations away from the unique place over $p$. Indeed the norm is the homogeneous cyclotomic factor at $n$. Away from $p$ an odd prime dividing a factor misses $Q$, determines a unique reduced trace and gives residue degree one, since the trace generates the integer ring. The reduced root ratio is a primitive $n$th root (a primitive $p$th root multiplied by $s$). Thus this prime misses the discriminant and is new. The valuation equals that in $U_n$ since earlier factors are units. At two the trace reduces to neither 0 nor 1, as the reduced root of unity still has order $p$. All $B_i$ are dyadic units. See also [the norm calculation](conjugate-route.md#1-what-the-rank-buys-globally). Let $e\in\{0,1\}$ be the common parity over $p$, independent of $i$ by conjugation. It is zero in the no-correction case by reduction at $\eta_i=2$.

Choose $\lambda_i$ and a sign $\delta$ as follows.

| Hypothesis | $\lambda_i$ | $\delta$ |
|---|---|---|
| $4\mid Q$ | $1$ | $1$ |
| $P$ even | $1$ | the sign congruent to $-sQ\bmod4$ |
| $PQ$ odd | $1+c\eta_i$, $c=\pm1$, $c\equiv sQ\bmod4$ | $-1$ |

The $\lambda_i$ are units by the cyclotomic product formula (use $(1-X^3)/(1-X)$ or $(1+X^3)/(1+X)$). We claim
$$
            \frac{B_i}{\delta\,\lambda_i(-\pi_i)^e}\in K^{\times2}.       \tag{1}
$$
The denominator removes the odd valuation if present because $\pi_i$ generates the prime over $p$. At two, $-\pi_i\equiv 2+\eta_i=\eta_{i/2}^2\bmod4$, where division by 2 is modulo $p$. In the even-$P$ row, $2+s\eta_i\equiv s(2+\eta_i)\bmod4$. In the odd row $B_i\equiv-\lambda_i\bmod4$. Thus the quotient is a unit square modulo four everywhere over two. This gives local unramifiedness by dividing by a square and using $X^2-X-(u-1)/4$ for $u\equiv1\bmod4$. At odd places even valuation suffices. The narrow class number argument proves (1).

The ratios $\pi_i/\pi_j$ are squares by the sine quotient. In particular every pairwise product of the algebraic integers $B_i\lambda_i$ is square in $K$ and has an integral square root by integral closure.

## 3. A single prime forces a divisor

Take a prime $\ell\equiv\pm1\bmod p$. Its residue field in $K$ is $\mathbb F_\ell$ in both cases. At one place above it take the set of reduced traces $t_i$. Use the quadratic character $\chi$ in this field. Call a list of values consistent if its nonzero characters all agree. **Zeros are ignored**, including when $\ell$ divides a primitive factor.

Accept $\ell$ if these exact tests pass as $x$ varies over $\mathbb F_\ell$.

* The list $x-t_i$ is consistent exactly at $x=\pm2$.
* For each $v=1,-1$ the list $(x-t_i)(v-t_i)$ is consistent exactly at $x=v$.

At failure the reductions of $B_i\lambda_i$ are consistent by (1) and the pair products. [collapseSigns](CollapseHeight.lean) proves this finite implication. If $\ell\nmid Q$, substitute $x=s(P^2/Q-2)$. A common nonzero scalar cannot affect consistency. In the odd row take $v=-c$. If $\ell\mid Q$ in the odd row, the $B_i$ are all the same nonzero residue. Consistency of $v-t_i$ contradicts the first test. We obtain at every accepted prime
$$
 \ell\mid D,\qquad D=
 \begin{cases}
 |P Q\Delta| & PQ\text{ even},\\
 |P^2-(2-sc)Q| & PQ\text{ odd}.
 \end{cases}                                                       \tag{2}
$$
The integer $D$ is nonzero by admissibility, using $U_3$ and $U_6$ in the second row. The test is finite for any proposed $\ell$. The [dimension argument](local-dimension.md) also supplies a sufficient size condition without enumerating $x$.

## 4. Transferring one test to unbounded powers

In both rows (2) implies $\ell\mid Q\Delta U_6$, since $U_6=P(P^2-Q)(P^2-3Q)$. Suppose an accepted $\ell$ misses $Q\Delta$ and its first zero has a prime divisor $r\nmid6p$. The first zero divides every zero index by the rank law. For $2^a p^b$ sample at $t=2^{\max(a-1,0)}p^{b-1}$, leaving base $p$ or $2p$. The sampled pair $(P',Q')=(V_t,Q^t)$ satisfies
$$
 \Delta'=\Delta U_t^2,\qquad U_t U_6(P',Q')=U_{6t}.
$$
Neither $t$ nor $6t$ is divisible by $r$. Hence $\ell$ misses $Q'\Delta' U_6(P',Q')$, contradicting the necessary condition for failure at the base whenever $Q'\not\equiv2\bmod4$. The shared prime support transfers the witness. [collapseTower](CollapseTower.lean) verifies this implication for general bases, with the base obstruction and the rank divisibility as hypotheses. The ranks in §1 are calculated by direct recurrence and depend only on the original residues.

## 5. An empty range from the product

Let $L$ be the product of any finite set of accepted primes. Bound $|Q|\le B$, $B\ge1$, put $k=\lfloor d/2\rfloor$ and choose an integer $M$ with
$$
 M^{2k+2-d}\ge 2^{7d+5}B^{k+1},\qquad L>B M(M^2+4B).
$$
By (2), $L\mid D$. Both rows have $D\le B|P|(|P|^2+4B)$. Thus $|P|>M$, as in [collapseHeight](CollapseHeight.lean). For correction one, range 1 of the [integer gap](height-gap.md) contradicts failure.

Here $P^2>4|Q|$ so all $B_i$ are positive. For odd $P,Q$, $\lambda_i$ takes both signs since the traces straddle $1$ and $-1$. This contradicts (1) for either $e$. In the other rows if $e=0$, all valuations of $B_i$ are even, so the positive norm is a square and the same integer gap applies directly. For $e=1$, (1) is impossible when $\delta=1$ because every $\pi_i$ is positive. This leaves the corrected even-$P$ row with $Q\equiv s\bmod4$ outside the argument.

These inequalities work with any height bound and prime set meeting them. They do not prove that sufficiently many accepted primes exist for every bound. A fixed product cannot settle arbitrary coefficients by divisibility alone. Increasing the number of testing primes without controlling their product relative to the input is the limitation already seen in the [fixed-list problem](moving-window.md#2-four-candidates-and-a-limitation).

## 6. Checks and scope

For each row of §1 all primes $\ell\le250000$ congruent to $\pm1\bmod p$ passed. The Python verification uses traces via $T_j(t)=z^j+z^{-j}$ for $t=z+z^{-1}$, exact binary masks over all $x$, and integer comparisons of the two bounds. The independent C++ implementation uses powers in the quadratic field for nonsplit primes and tests every $x$ by a direct loop. It also checks the transposed signature matrix. It outputs the prime lists. The counts, products and exponents agree. The checks concern 1,619 pairs $(p,\ell)$.

Other advances in this round include the [balanced factor obstruction](pade-split.md), the [even degree extension](even-centers.md) and [two simultaneous triangles](two-triangles.md). The global arguments, class field theory, analytic bounds and numerical certificates are outside Lean. The [Lean reports](individual-checks.txt) record the theorem names and axioms checked and [kernel replay](individual-kernel.txt) verifies the modules. The universal cutoff at 30 remains open.

Run the [previous build](moving-window.md#8-parallel-approaches-and-reproduction) first, keeping its output directory as **window**. The Python mask computation uses NumPy. Keep assertions enabled.

~~~sh
sh check-individual.sh "$out" "$lucas" "$effective" "$construction" "$above" "$squarefree" "$neighbors" "$window"
python3 -B audit-collapse.py
g++ -std=c++17 -O2 audit-collapse-direct.cpp -o /tmp/verify-collapse
/tmp/verify-collapse
python3 -B audit-pade-split.py
python3 -B audit-even-centers.py
python3 -B audit-two-triangles.py
~~~
