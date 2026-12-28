# A classification of Stanley's original polynomial through the 32-bit range

**Computer-assisted result proposed for independent review.** Let $k\ge1$ be the width, $n=k+1$ and $X=2^{32}-1$. Use Stanley's explicit denominator over the rationals for **all** lengths before cancellation. The result below uses the [Galois criterion](irreducibility.md) and [Pell computation](pell-prime.md#5-independent-sweep-and-prime-powers). It does not assume the all-width recurrence theorem or any conjecture about Pell numbers beyond the finite computation. Ian Doxsee used Astra extensively to develop the argument, write code and test it.

**[Download the offline width lookup](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/dominoes/width-lookup.html)** and open the HTML file locally. It contains all 199 rows.

## 1. A rule with 199 rows

For $2\le n\le X$ use the following test, in order.

1. If 7 or 30 divides $n$, the polynomial is reducible.
2. Otherwise, if $n=bj^2$ for a base $b$ in the [table](sign-families.tsv) and a positive integer $j$, the polynomial has **two irreducible factors of equal degree**.
3. In all remaining cases the polynomial is irreducible.

~~~text
4,294,967,294 positive widths
   ├──   736,280,107 with 7 or 30 dividing width + 1
   └── 3,558,687,187 left
            ├──        67,073 split by the overall sign
            └── 3,558,620,114 irreducible
~~~

For example, width 23 has $n=24$. Here $n/2=12$ is three times a square and the order-four block supplies the class 3. The polynomial has degree 4,096 and splits into two factors of degree 2,048. Width 215 has $n=24\cdot3^2$ and inherits the same obstruction. At width 119, $n=24\cdot5$ is already excluded in step 1. Always apply the divisibility test first.

**What the table counts.** The middle column counts the surviving $j$ for each base after step 1, up to $X$. The last column lists the orders of the blocks producing the split. The empty selection gives the first family, $n=2j^2$. The rows are disjoint after step 1.

| First bases $b$ | Orders | Count |
|---:|---|---:|
| 2 | none | 37,072 |
| 24 | 4 | 9,173 |
| 136 | 8 | 4,496 |
| 264 | 12 | 2,766 |
| 408 | 4, 8 | 2,225 |
| 410 | 10 | 1,850 |

Each row remains a sufficient condition for reducibility at **arbitrary** multiples by squares. Exhaustiveness and the assertion about two equal factors here are bounded by $X$. See the [general argument](sign-density.md) for the asymptotic question.

## 2. Why the search becomes small

For $m>2$ let $L_m=\Phi_m(1+\sqrt2,1-\sqrt2)$ in homogeneous notation, and put $R_m=L_m/\Phi_m(-1)$ using the ordinary cyclotomic polynomial in the denominator. Let $\operatorname{sf}$ denote the positive squarefree representative of a positive rational square class. Define

$$
r_m=\operatorname{sf}(R_m),\qquad
u_m=\prod_{\substack{p\ {\rm odd},\,p\nmid m\\ v_p(L_m)\ {\rm odd}}}p,
\qquad s_m=\operatorname{lcm}(2,m).
$$

For $m\mid n$ surviving step 1 the [segmented Pell check](pell-32.cpp) gives $u_m>1$. Also $\Phi_m(-1)=1$ except at $m=2p^a$ for prime $p$ and $a\ge1$, when it equals $p$. Thus outside the primes dividing $m$, the odd primes of $r_m$ are exactly those of $u_m$. No $r_m$ is even, since $L_m$ is odd except at powers of two, where its valuation is one and the denominator is two.

The [norm criterion](irreducibility.md) gives irreducibility for odd $n$ after step 1. For even $n$ a split occurs exactly when some subset $S$ of the divisors $m>2$ satisfies

$$
\operatorname{sf}(n/2)=\operatorname{sf}\left(\prod_{m\in S} r_m\right).
$$

The subset is unique by independence of the block classes. Necessity uses the norm hypothesis. Sufficiency for reducibility alone always holds, since multiplying the overall sign by all selected block parities gives a nonconstant invariant on labels when the displayed equality holds. This explains persistence along square multiples.

**Restriction on every selected order.** If $p\mid u_m$, reduction modulo $p$ shows $(1+\sqrt2)/(1-\sqrt2)$ has order exactly $m$ in the residue field. Therefore $p$ divides no other $u_d$, and $s_m\mid p\pm1$ by Frobenius. If $p\nmid n$ it would occur on the right of the square-class equality exactly once and on the left zero times. Consequently

$$
\prod_{m\in S}u_m\mid n,\qquad s_m u_m\mid n,\qquad
s_m(s_m-1)\le X,\qquad u_m\equiv\pm1\pmod{s_m}.
$$

The second assertion uses coprimality. The third uses $p\ge s_m-1$. The last uses the congruence for each prime separately. In particular $m\le65536$ throughout this computation. This restriction needs to hold even for a block whose outside prime cancels with a prime inside a different block.

## 3. Computing all families

For $m\le65536$ first compute Pell numbers $P_j$ and divide out the factors at proper divisors in increasing order, using $P_j=\prod_{d\mid j,d\ge2} L_d$ with $L_2=2$. Remove from $L_m$ every prime dividing $m$, keeping track of its parity. Call the remainder $x$. The least positive integer $u$ with $ux$ square is $u_m$. Thus [sign-blocks.cpp](sign-blocks.cpp) tries only the increasing candidates $hs_m\pm1$ up to $X/s_m$, beginning at $h=1$, since $u_m>1$. The test $u\equiv x\bmod8$ follows from oddness. A first hit gives $u_m$, since if anything passes the true minimum must have appeared too. There are 32 orders before the joint divisibility tests, with largest order 66.

For each subset set

$$
d=\operatorname{lcm}\bigl(\{2\}\cup\{m u_m:m\in S\}\bigr),
\qquad t=\operatorname{sf}\left(\prod_{m\in S}r_m\right).
$$

Prune when $d>X$ or $7\mid d$ or $30\mid d$, since adding orders can only increase the divisibility requirements. Otherwise every possible $n$ is $2t z^2$ with $d\mid2t z^2$. Put $a=d/\gcd(d,2t)$. Then $z$ must be divisible by $w=\prod_{p\mid a}p^{\lceil v_p(a)/2\rceil}$. The whole family has base $b=2t w^2$. Discard individual bases exceeding $X$ or failing step 1. The program continues to larger subsets even after discarding such a base, because $t$ may change.

[sign-families.py](sign-families.py) enumerates the actual values and checks disjointness. There are respectively 1, 24, 72, 72, 28 and 2 families from selections of size zero through five. Only 24 distinct orders occur, the largest being 54. Subtracting the sign splits from $X-1-\lfloor X/7\rfloor-\lfloor X/30\rfloor+\lfloor X/210\rfloor$ gives the count in Section 1. The subtraction of one excludes $n=1$, which has width zero.

## 4. Independent arithmetic checks

[sign-audit.cpp](sign-audit.cpp) treats every remaining candidate $m\ge67$ using modular characters. If $u=u_m$, then $uL_m$ or $quL_m$ must be square, where $q$ is the largest prime factor of $m$. Indeed only that prime can divide $L_m$ from its index, by the [order argument](pell-result.md#assembling-all-powers), with powers of two handled by the same multiplier 2. The modular check uses $P_{m/d}$ for squarefree $d\mid m$, testing only nonzero products. Möbius exponents of either sign give the same quadratic character. Both alternatives were excluded for all 64,916,486 pairs $(m,u)$, with largest final witness prime 151.

[sign-audit.py](sign-audit.py) recomputes $m\le66$ by Möbius inversion and trial division of the outside part in the two progressions. Once the trial divisor exceeds $X/s_m$, any nonsquare remainder whose prime factors exceed that bound disqualifies the order. If instead the trial divisor exceeds the square root, the remaining nonunit is prime. For the 32 eligible orders it checks pairwise coprimality of the outside kernels. The eight smallest have product above $X$, so combinations through size seven suffice. This enumeration starts at the lcm of 2 and the orders, then flips prime exponent parities to get the least possible parameter. Inclusion-exclusion counts the allowed multipliers $j$. It reproduced all 199 bases, selections and counts.

## 5. Reproduction

From the repository root on 64-bit Linux with GNU C++17, GMP development libraries and Python 3.10 or later, leave assertions enabled and check all exit codes.

~~~sh
g++ -O3 -std=c++17 -fopenmp dominoes/pell-32.cpp -o pell-32
OMP_NUM_THREADS=3 ./pell-32 4294967296
g++ -O3 -std=c++17 dominoes/sign-blocks.cpp -lgmpxx -lgmp -o sign-blocks
./sign-blocks > blocks.txt
python3 dominoes/sign-families.py < blocks.txt > families.tsv
diff dominoes/sign-families.tsv families.tsv
g++ -O3 -std=c++17 dominoes/sign-audit.cpp -o sign-audit
./sign-audit
python3 dominoes/sign-audit.py < families.tsv
~~~

The first command pair checks the shared norm premise. The remaining checks verify the shorter family enumeration in two ways. The arithmetic replays do not certify the underlying Galois proof.
