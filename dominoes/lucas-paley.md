# The extra square class for eight Lucas sequences

**Research draft.** Ian Doxsee used Astra extensively in the mathematics, computations and exposition. The finite conclusion uses the [Jacobi and rank argument](paley-rank.md#2-cancellation-across-the-divisors-of-the-index). The sharper asymptotic estimate also uses the separate [Lucas density draft](lucas-density.md). These dependencies need independent review.

For positive odd $c$, put $U_0=0,U_1=1,U_{j+2}=2cU_{j+1}+U_j$, $\alpha=c+\sqrt{c^2+1}$, $\beta=c-\sqrt{c^2+1}$, $B_m=\Phi_m(\alpha,\beta)$ in homogeneous notation. Pell is $c=1$. Let $\mathcal Q_c$ consist of odd primes $q$ for which

$$
q B_{rq^b}\text{ is a square for some } b\ge1,\quad r>2,\quad q\nmid r.
$$

The distinction matters for the domino application. A nonsquare Pell factor might still have every odd prime *outside* its index occurring evenly. The largest prime of the index would then be the only possible odd prime of odd multiplicity. These tests address that possibility. The ordinary square problem remains open.

~~~text
Each c in 1, 3, 5, 7, 9, 11, 13, 15
          50,817,342 possible primes below 2³² per sequence
                       ↓ first nonsquare before first zero
          15 surviving pairs (c, q) across all eight sequences
                       ↓ one periodic witness for each pair
           0 surviving pairs for any positive exponent
~~~

## 1. A bound on the prime with no bound on the index

**Proposed finite result.** For odd $1\le c\le15$, every $q\in\mathcal Q_c$ exceeds $2^{32}-1$. For $c=1$ this reproduces the [Pell sieve](paley-sieve.md). The restriction $r>2$ is essential to the argument for general $c$.

The rank argument gives $q\equiv1\bmod8$, first zero $U_r\bmod q$, and nonzero square residues for all earlier positive terms. If $q\mid c$ or $q\mid c^2+1$ the ratio of the two characteristic roots has order two or one, incompatible with $r>2$ by reduction of $B_m$. Otherwise the roots are distinct and the order divides $q-1$ or $q+1$ by Frobenius. Thus it suffices to run the recurrence modulo each eligible prime until a nonsquare or zero. The [segmented sieve](lucas-sieve.cpp) uses the same composite marking and binary Jacobi algorithm as [the Pell implementation](paley-segments.cpp). Recurrence intermediates are below $31\cdot2^{32}$.

For a survivor choose a prime $\ell$ and a full pair period $T$ of $U$ modulo $\ell$. Starting at $a=1$, repeatedly replace $a$ by $qa\bmod T$ until a state repeats. At each visited state require negative quadratic character modulo $\ell$ for

$$
q\prod_{\substack{i\mid r\\\mu(r/i)\ne0}} U_{ia} U_{iqa}.
$$

By Möbius inversion the sign equals that of $qB_{rq^b}$ for $a\equiv q^{b-1}\pmod T$, since a negative result ensures nonzero factors and inverses have the same character. Periodicity is exact because the recurrence transition is invertible. The [cycle program](lucas-cycles.py) rechecks each survivor using Euler's criterion and finds the following certificates. Powers of $q$ need not be invertible modulo $T$.

| $c$ | $q$ | $r$ | $\ell$ | $T$ | States |
|---:|---:|---:|---:|---:|---:|
| 1 | 1800193921 | 35 | 67 | 136 | 1 |
| 3 | 53353 | 7 | 5 | 20 | 4 |
| 3 | 3077343361 | 21 | 17 | 36 | 1 |
| 5 | 107140801 | 30 | 7 | 16 | 1 |
| 7 | 45697 | 7 | 5 | 20 | 4 |
| 7 | 52734529 | 11 | 19 | 40 | 2 |
| 7 | 1800193921 | 35 | 67 | 136 | 1 |
| 9 | 1049 | 5 | 3 | 2 | 1 |
| 9 | 34539049 | 7 | 7 | 16 | 2 |
| 11 | 97 | 3 | 7 | 16 | 1 |
| 11 | 2689 | 7 | 23 | 48 | 1 |
| 13 | 113 | 4 | 5 | 20 | 4 |
| 13 | 7503961 | 15 | 7 | 6 | 1 |
| 15 | 17 | 3 | 3 | 2 | 1 |
| 15 | 7673 | 7 | 3 | 2 | 1 |

From the repository root use GNU C++17 and Python 3.10 or newer with assertions enabled. Check each exit code. The [second sieve](lucas-euler.cpp) marks the entire progression in one bit vector and uses Euler's criterion with unsigned 64-bit products. Its candidate list matched the first sieve after sorting. OpenMP is optional.

~~~sh
g++ -O3 -std=c++17 -fopenmp dominoes/lucas-sieve.cpp -o lucas-sieve
OMP_NUM_THREADS=3 ./lucas-sieve > candidates.txt
python3 dominoes/lucas-cycles.py < candidates.txt
g++ -O3 -std=c++17 -fopenmp dominoes/lucas-euler.cpp -o lucas-euler
OMP_NUM_THREADS=3 ./lucas-euler > replay.txt
sort candidates.txt > first.sorted
sort replay.txt > second.sorted
diff first.sorted second.sorted
~~~

## 2. A larger exponential saving via Burgess

**Proposed estimate.** For each fixed positive odd $c$ and every fixed

$$
0<\gamma<\frac{2\pi\log2}{\sqrt{3\log\alpha}},
$$

the number of $q\in\mathcal Q_c$ up to $X$ is $O_{c,\gamma}(X\exp(-\gamma\sqrt{\log X}))$. For Pell the threshold is about 2.6783, twice the threshold in the [elementary count of residue classes](paley-sieve.md). This strengthens an upper bound. It gives no finite cutoff.

Put $y=\lfloor A\sqrt{\log X}\rfloor$ for $\gamma/\log2<A<2\pi/\sqrt{3\log\alpha}$. The integer

$$
M=2c\prod_{j=3}^y B_j,\qquad
\log M=(3\log\alpha/\pi^2)y^2+O_c(y\log y)
$$

is at most $X^{4-\eta}$ for some fixed $\eta>0$. Indeed $\log B_j=\varphi(j)\log\alpha+O_c(1)$ by summing the absolutely convergent logarithmic errors from $\beta/\alpha$, then use the classical summatory totient estimate. The primes dividing $M$ cost $O_c(y^2)$. Outside them every $U_i$ for $1\le i\le y$ is nonzero modulo $q$, since the factors of $U_i$ appear in $M$. The rank condition therefore gives $(U_i/q)=1$ and hence $(B_j/q)=1$ throughout this range.

Apply the [density statement](lucas-density.md#1-statement) with parameters $4c^2,-1$ and exponent two. It supplies $h=y-o(y)$ indices $j\ge3$ through $y$ with an odd prime of odd valuation in $B_j$ absent from earlier terms. Write $D_j$ for the squarefree part of the odd part of $B_j$. Their square classes are independent by taking the largest index in any putative dependence. Reciprocity and $q\equiv1\bmod8$ give $(q/D_j)=1$.

Here we can permit $M$ larger than the summation range. On all positive integers use the nonnegative majorant

$$
2^{-h}\prod_j(1+(a/D_j)).
$$

It equals one on surviving primes outside $M$. In its expansion every nonempty product is a nonprincipal quadratic character. More precisely it is a primitive character modulo the odd squarefree kernel $f>1$ of the product of the selected $D_j$, with additional zeros at primes in their union absent from $f$. Both $f$ and the product of these extra primes divide $M$. Remove the extra zeros by inclusion-exclusion. This costs at most $\tau(M)=X^{o(1)}$ character sums, each over an initial interval of length at most $X$, with harmless factors of magnitude at most one.

Use the classical Burgess bound for a nonprincipal primitive character of cube-free conductor $f$, for any fixed integer $t\ge2$ and $\epsilon>0$,

$$
\left|\sum_{a\le N}\chi(a)\right|
\ll_{t,\epsilon} N^{1-1/t} f^{(t+1)/(4t^2)+\epsilon}.
$$

See D. A. Burgess, *On character sums and L-series. II*, Proc. London Math. Soc. (3) 13 (1963), 524–536. For intervals longer than the conductor, remove complete periods. Choose $t$ so $(4-\eta)(t+1)<4t$ and then $\epsilon$ sufficiently small. Each normalized nonempty term before averaging is $O(X^{1-\delta})$ for some fixed $\delta>0$, absorbing the divisor cost. The weights sum to one. The empty term is at most $X2^{-h}$, proving the estimate.

**A fallback independent of the Lucas density draft.** Keep only prime indices $j\equiv3,5\bmod8$. Their $B_j=U_j$ are 5 modulo 8 by the recurrence for odd $c$, and pairwise coprime by strong divisibility. They supply $\gg y/\log y$ independent characters by the prime number theorem in progressions. The same proof gives $X\exp(-\gamma_c\sqrt{\log X}/\log\log X)$ up to a constant for some $\gamma_c>0$, sufficient for convergence of the reciprocal sum. This still uses the rank argument.
