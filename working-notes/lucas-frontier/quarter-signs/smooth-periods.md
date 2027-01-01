# A finite set of tests for every exponent vector in almost every prime tuple

[Local Lean lemmas](ExponentMenu.lean) · [Earlier fixed-exponent calculation](antipodal.md) · [Square criterion](single-twist.md) · [Checks](twist-checks.txt)

**Paper proof for independent review.** Let $P,Q$ be fixed coprime nonzero integers, with nontorsion root ratio. A witness first divides $U$ at the specified index, misses $\Delta=P^2-4Q$ and occurs to odd multiplicity. Fix $s\ge2$ and $c\ge0$. Assume either

* nonreal roots, or
* $Q\equiv2\bmod4$ and $c=0$ or $1$, with either root type.

Consider distinct odd prime tuples and the indices
$$
       n=2^c p_1^{a_1}\cdots p_s^{a_s}>30,\qquad a_i\ge1 .
$$

**A. Finite tests, simultaneous exponents.** Prescribe any reduced progression for each prime and any $\epsilon>0$. There is a finite set of auxiliary primes certifying witnesses for **every exponent vector at once** on a union of residue boxes of limiting relative density at least $1-\epsilon$ in these prime tuples. Here the coordinates can tend independently to infinity. The conclusion holds simultaneously for any fixed finite list of eligible data sets satisfying the assumptions, and for all subsets of at least two positions, by a finite union bound.

**B. Intervals with unrestricted locations.** There exists $\delta>0$ such that in any $s$ intervals of $H$ consecutive positive integers, at most
$$
                    O_{P,Q,s,c}(H^{s-\delta})
$$
ordered distinct odd prime tuples fail at even one exponent vector. Outside this bound one can use the same batch for all such boxes at a given $H$, together with a check for possible returns. Constants are independent of the interval starting points. This counts tuples in absolute terms. It gives relative density one whenever the product of the prime counts is $\gg H^{s-o(1)}$, with no assumption that all short intervals contain many primes.

The [existing support bounds](../sieve/few-supports.md) already allow unrestricted exponents in a global size range and cover more coefficient cases. The points here are simultaneous finite local certification and independence of the ambient size in B. No uniform bound on the largest exception for a fixed sequence follows.

## 1. The tests and their supply

Use $D_0=2^{u-1}\ge s$ with $u\ge2$ fixed. We will use primes $d\equiv1\bmod 12\cdot2^u$ with an auxiliary prime $\ell\equiv3\bmod4$ at which the root ratio has exact order $2^c d$. There are $\gg Y/\log Y$ such $d$ in $(Y,2Y]$.

Here are details of the supply. Set $L(j)=U_j$ if $c=0$, otherwise $L(j)=V_{2^{c-1}j}$ with $V$ the sum of root powers. As in [Antipodal §3](antipodal.md), $C_{2^c d}=L(d)/L(1)$ has a fixed odd residue modulo four. In the nonreal case both signs occur with relative frequency one half, by Vinogradov's equidistribution of irrational rotations at primes in the fixed progression. Indeed write $\alpha=\sqrt Q e^{i\theta}$. The numerator's sign comes from $\sin(d\theta)$ or $\cos(2^{c-1}d\theta)$ times a fixed sign, and $\theta/\pi$ is irrational. Thus a positive proportion have absolute value 3 modulo four.

For clarity on the residue calculation, write $(A,T)=(P,Q)$ at $c=0$ and $(V_{2^{c-1}},Q^{2^{c-1}})$ otherwise. At odd $A,T$ the companion matrix has order dividing six modulo four, by squaring its cube which is identity modulo two. At even $A$, necessarily $T$ odd, $U_d(A,T)$ and $V_d(A,T)/A$ reduce to $(-T)^{(d-1)/2}$ and $d(-T)^{(d-1)/2}$ respectively. This uses the polynomial quotient before reducing. At even $T$ the reductions are $A^{d-1}-(d-2)TA^{d-3}$ and $A^{d-1}-dTA^{d-3}$. These follow by the power-sum and Lucas recurrences. In particular when $Q\equiv2\bmod4$ and $c=0,1$ the residue is 3. For real roots the cyclotomic factor is positive, giving the same supply.

Take a prime $3\bmod4$ occurring to odd order in the absolute value. At large $d$ the prime $d$ does not divide that value by the Frobenius identity at $d$ away from $PQ\Delta$. In detail, the ratio to power $2^c$ would have to be 1 modulo $d$, impossible for large $d$ since the corresponding fixed Lucas term is nonzero. All other odd factors have the stated order by reduction of the cyclotomic polynomial. We may discard any finite initial exceptions. Distinct $d$ here give distinct $\ell$, and the two sorts of primes are disjoint modulo four.

## 2. Each sign has a uniform probability

Write $[x]_\ell$ for the nonsquare bit of a unit. Put $m=\prod p_i^{a_i}$ and $w=m/\prod p_i$. Pairing the two levels at 2 if present gives
$$
 [C_n]_\ell=\sum_{S\subseteq\{1,\ldots,s\}}
           [L(w\prod_{i\in S}p_i)]_\ell\pmod2 .
$$
This is the signed cyclotomic factor, before taking absolute values. Equivalently use the product of all signed terms in the divisor product since denominators have the same bit as numerators. All arguments here are odd and prime to $d$, which is enough for these $L$ values to be units. We exclude the case $p_i=d$.

On units modulo $4d$, changing the lift of an odd residue by $2d$ changes its bit by a constant. We may replace all multipliers by the lifts that are 1 modulo four. Indeed the change per corner is a constant times a linear combination of the binary subset coordinates and a constant term. The sum is zero since $s\ge2$. In these lifts the involution $j\mapsto2d-j$ complements the bit. For $U$ use $U_{2d-j}=-Q^{d-j}U_j$, and for the sampled $V$ use $V_{2d-j}(A,T)=-T^{d-j}V_j(A,T)$ at the test prime. These identities follow from the ratio order, and $d-j$ is even. A shift by $4d$ has square scalar. This also explains the use of $\ell\equiv3\bmod4$.

In logarithms to a generator of the units modulo $d$, let $f$ be this bit word of period $d-1$. Set $t=(d-1)/2^u$. We have $f(x+tD_0)=1+f(x)$. Each prime with logarithm $x_i$ acts by the operator
$$
    F(y)\longmapsto F(y+e_i x_i)+F(y+(e_i+1)x_i),\quad e_i=a_i-1.
$$
Choose powers $2^{k_i}$ summing to $D_0$, possible by splitting summands in two. At any given input, vary each $x_i$ independently between its original value and $x_i+t2^{k_i}$. Among these $2^s$ choices **both** outputs occur, for every fixed exponent vector and starting point.

[ExponentMenu.both](ExponentMenu.lean) proves this last assertion. The XOR of the two operators at the first position consumes exactly $2^{k_i}$ levels of the difference in direction $t$. After the remaining differences, one of the two consecutive exponents gives an even number of flips and the other gives an odd number. Induct on the remaining positions. Averaging the comparisons over uniform inputs shows each bit has probability at least $2^{-s}$. The argument does not assume the word depends only on the two-part of the group. [ExponentMenu.reduce](ExponentMenu.lean) proves that each $e_i$ may be reduced modulo any common word period.

## 3. The common period is the decisive issue

Using $J$ independent tests gives an exponential bound for any fixed vector. A union bound over the naive product of the periods would lose that gain. Instead select the tests so that
$$
 J\gg Y/\log Y,\qquad
 L_*=\operatorname{lcm}_{d}(d-1),\qquad \log L_*=O(Y^{1-\eta})
$$
for some fixed small $\eta>0$.

Retain $d$ for which every prime factor of $d-1$ is at most $Y^{1-\eta}$. To bound the losses, write $d=br+1$ with $r>Y^{1-\eta}$ prime and $b\le2Y^\eta$ even. The standard two-linear-form upper-bound sieve gives, uniformly for these even $b$ and $\eta<1/4$,
$$
 \#\{r\le2Y/b:r,br+1\text{ prime}\}
 \ll \frac{b}{\varphi(b)}\,\frac{Y/b}{\log^2 Y}.
$$
For the uniformity, sieve the variable through $X=2Y/b$ with the two forbidden classes at primes not dividing $b$ and one at primes dividing $b$. The usual Selberg upper-bound sieve with level $X^{1/2}$ and sifting limit $X^{1/10}$ gives the product bound $\ll (b/\varphi(b))/\log^2 X$ times $X$. The remainders per squarefree modulus $k$ are at most $2^{\omega(k)}$ by CRT, even with the standard $3^{\omega(k)}$ error weights giving $O(X^{1/2}\log^5 X)$. Primes below the sifting limit contribute $O(X^{1/10})$. The constants here are absolute. Summing costs $O((\eta+1/\log Y)Y/\log Y)$ since $\sum_{b\le Z}1/\varphi(b)\ll\log(2Z)$ by expanding $b/\varphi(b)=\sum_{d\mid b}\mu^2(d)/\varphi(d)$. Choose $\eta$ small relative to the supply constant in §1. No independence between the angular restriction and factorization of $d-1$ is needed.

Each prime at most $Y^{1-\eta}$ contributes at most $\log(2Y)$ to $\log L_*$. The prime-counting upper bound proves the claim. In particular $s\log L_*=o(J)$ for fixed $s$.

## 4. Finite simultaneous certificate

Discard the finitely many test moduli conflicting with the prescribed progressions. For a possible failure at $n$ the signed cyclotomic factor is a signed square or a signed index prime times a square by [the order argument](local-words.md). Equivalently apply [the product criterion](single-twist.md) to the signed product, keeping either sign. The possibilities for the multiplier are $1,2,p_1,\ldots,p_s$. Omit tuples containing test primes or conductors, a density-zero deletion for a fixed batch.

Condition on all prime residues modulo all $\ell$ first. For each possible multiplier and sign this fixes the required bit at every test. The prime residues modulo the $d$ are still independent and uniform by CRT and the prime number theorem for fixed progressions. By §2 a fixed exponent vector matches all required bits with probability at most $(1-2^{-s})^J$. By §3 the fraction not certified simultaneously is at most
$$
              2(s+2)L_*^s(1-2^{-s})^J=o(1).
$$
Take $Y$ large but fixed before taking limits in the input primes. This proves A. The union is over finitely many exponent classes, even though the original exponents have no bound. The tests may depend on the tuple and the exponents within this fixed batch.

## 5. Power saving in arbitrary intervals

The $\ell$ can be enormous. For B we eliminate returns first so that only the small moduli $d$ enter the counting.

Delete primes at most $2Y$ and the fixed divisors of $2PQ\Delta$, at a cost $O((Y+1)H^{s-1})$. If an index prime $q$ contributes to a twist, some different odd index prime $p$ divides $q-1$ or $q+1$. Indeed the returning rank must contain all the other prime powers by [the cancellation proof](single-twist.md), and it divides $q\pm1$ by Frobenius on the two roots. A return at 2 is impossible as there are at least two distinct odd primes. For each ordered choice of positions, the number of pairs with $q\equiv\pm1\bmod p$ is $O(H\log(2H))$ uniformly in both starting points, by summing $2(H/p+1)$ over the first interval. Thus all such deletions cost $O_s(H^{s-1}\log(2H))$. On the remaining tuples a failure requires the same bit at every $\ell$, either all zero or all one, regardless of whether some input prime happens to equal an $\ell$.

Put $Y=(\log H)^{1+\sigma}$ for a fixed $\sigma>0$ small enough that $(1+\sigma)(1-\eta)<1$. Thus $L_*^s=H^{o(1)}$. Fix one reduced exponent vector and a target bit. Over **integer** inputs modulo $d$ let $I_d$ indicate the opposite output, setting it to zero if any coordinate is zero modulo $d$. It has mean $\mu_d\ge 2^{-s}(1-1/d)^s\ge 2^{-s-1}$ for large $Y$. Put $Z_d=I_d-\mu_d$. On a failing tuple $|\sum Z_d|\ge2^{-s-1}J$.

Choose $k=\lfloor\log H/(4\log(2Y))\rfloor$. In the expansion of the $2k$th moment, each monomial is periodic in each variable modulo a product of at most $2k$ different $d$, hence a modulus at most $H^{1/2}$. Its average in the actual box differs from its complete average by $O_s(H^{-1/2})$ by counting residues in each interval. The complete averages agree with the model of independent centered variables by CRT. In that model Hoeffding's inequality and integration of the tail give the moment bound $(CkJ)^k$ for an absolute $C$. Equivalently integrate $2\exp(-v^2/(2J))$ against $2kv^{2k-1}dv$.

Dividing the moment by the failure threshold gives a fraction at most
$$
         (C_s k/J)^k + O_s(2^{2k(s+1)}H^{-1/2})
         \le H^{-\sigma/(4(1+\sigma))+o(1)}+H^{-1/2+o(1)}.
$$
Indeed $\log(J/k)\ge\sigma\log\log H-O(1)$. Summing over two signs and $L_*^s$ choices preserves a power saving. For instance $\delta=\sigma/(8(1+\sigma))$ works for sufficiently large $H$. This proves B. The result counts exceptional tuples once regardless of the number of exponents they might fail.

## Limits and dependency audit

Only the finite-difference and period identities and the integer square criterion are kernel checked here. The supply, sieve, CRT density, finite-field order argument and probability estimates are paper arguments. The [checker](check_twist.py) exhausts the two-coordinate sign frequencies for three small orders and compares three-coordinate evaluations as a sanity check.

A finite collection still misses tuples with every prime equal to one modulo all its conductors (and four). The argument pays for that set by counting. It does not show it is empty, does not cover arbitrary growing support sizes, and does not prove the eventual or universal Lucas conjecture.
