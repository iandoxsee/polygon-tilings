# One prime sieve for all index sizes

**Extension.** The [Lucas sieve and Burgess estimate](lucas-paley.md) extend the calculation to eight parameters and double the threshold for the proposed exponential saving below.

**Proposed theorem, subject to review of the [rank argument](paley-rank.md) and the computation below.** Suppose $q$ is an odd prime divisor of $m$ and $q L_m$ is square. Then $q>2^{32}-1$. This leaves $m$ completely unrestricted.

For a mixed index $m$ all of whose prime factors are below $2^{32}$, it follows that $L_m$ has an odd prime outside $m$ of odd valuation **if and only if $L_m$ is nonsquare**. Indeed $L_m$ is odd and only the largest prime factor of $m$ could divide $L_m$ among index primes. See the [order calculation](pell-result.md#assembling-all-powers).

This complements the [earlier sweep](pell-prime.md#5-independent-sweep-and-prime-powers), which bounds the **index** and tests both square classes. Here we bound the **prime** and test only the extra class. Ian Doxsee used Astra extensively for mathematics, code and writing. This is an internal research draft without a priority claim.

~~~text
50,817,342 primes q ≡ 1 mod 8 below 2³²
             |
             |  Some Pell term before the first zero is a nonsquare
             |  for all but one prime
             v
q = 1,800,193,921     first zero at index 35
             |
             |  Check every power of q by cycling modulo a Pell period at 67
             v
No survivors for the extra square class
~~~

## 1. A shortcut in the all-width computation

For the [fixed modulus in the domino proof](all-widths.md#3-certify-the-finite-list), **no large sieve is needed**. Every prime dividing the modulus is at most 53. The rank argument forces $q\equiv1\bmod8$, leaving only 17 and 41. For 17 the term $P_3=5$ is a nonsquare, and for 41 the term $P_4=12$ is a nonsquare. All preceding positive terms are nonzero modulo the relevant prime.

Thus the rank argument supplies an alternative to all 6,093 extra multiplier tests for mixed indices in that computation. The main 247,726,076 order checks remain, including the separate treatment of powers of two. The original computation stands independently and does not require the new lemma.

## 2. Two ways to run the sieve

For a possible $q$ the first positive zero of the Pell recurrence modulo $q$ must occur at $r=m/q^{v_q(m)}$. Every earlier positive term has character 1 by the [rank argument](paley-rank.md). Test until the first zero or the first nonsquare, whichever comes first. The zero must occur by $q-1$ since $\alpha/\beta$ lies in $\mathbb F_q^\times$ at $q\equiv1\bmod8$.

The [first checker](paley-sieve.cpp) marks composites in the progression 1 modulo 8 by walking from $d^2$ in steps of $8d$ for odd $d\ge3$ up to the square root of the limit. Each composite has a least prime factor $d$ and is reached that way, since $d^2\equiv1\bmod8$. Euler's criterion tests terms computed by the recurrence modulo $q$. Products of two residues fit in unsigned 64 bits. The test found that all rejections occur by index 31.

The [second implementation](paley-segments.cpp) uses a segmented prime sieve, Jacobi symbols computed by reciprocity and exact Pell numbers through index 31. It retains any prime with an early zero or with no rejection through index 31. Both runs gave the counts above. They test the arithmetic independently of each other and share the same mathematical hypothesis.

The only survivor has $r=35$. The [final cycle check](paley-rank.py) verifies the rank, checks a period at 67 and rules out $qL_{35q^b}$ square for all $b\ge1$. See [Section 4](paley-rank.md#4-a-counting-consequence-and-finite-checks). The second illustrative survivor there is above the present cutoff.

~~~sh
g++ -O3 -std=c++17 dominoes/paley-sieve.cpp -o paley-sieve
./paley-sieve
g++ -O3 -std=c++17 -fopenmp dominoes/paley-segments.cpp -o paley-segments
OMP_NUM_THREADS=3 ./paley-segments
python3 dominoes/paley-rank.py
~~~

Expected final lines for the two compiled programs follow. The second program uses GNU C++17. OpenMP is optional.

~~~text
primes 50817342 survivors 1 latest rejection index 31
50817342 1 31
~~~

## 3. Counting obstructing primes without a cutoff

Let $\mathcal Q$ be the odd primes $q$ for which **some** $m$ divisible by $q$ has $qL_m$ square. For every fixed

$$
0<c<\frac{\pi\log 2}{\sqrt{3\log(1+\sqrt2)}}=1.3391\ldots
$$

we propose

$$
\#\{q\le X:q\in\mathcal Q\}\ll_c X\exp(-c\sqrt{\log X}).
$$

In particular $\sum_{q\in\mathcal Q}1/q$ converges by dyadic summation. This argument uses the density-one consequence of the [Pell divisor estimate](pell-tail.md) for the stated rate. We give a way to get convergence without that input below.

Put $\alpha=1+\sqrt2$. For an integer $y$ use modulus

$$
M=8\prod_{j=3}^y L_j,\qquad
\log M=(3\log\alpha/\pi^2)y^2+O(y\log y).
$$

Indeed $\log L_j=\varphi(j)\log\alpha+O(1)$ by the cyclotomic product, since $\sum_{d\ge1}|\log(1-(-\alpha^{-2})^d)|$ converges. Sum using the classical totient estimate. Every $P_j$ for $j\le y$ divides $M$. Primes dividing $M$ cost $O(y^2)$.

For $q\in\mathcal Q$ outside these primes, the first zero is beyond $y$. Thus $(P_j/q)=1$ for every $j\le y$ and $(L_j/q)=1$ for $3\le j\le y$ by division. On the units modulo $M$, the conditions $q\equiv1\bmod8$ and quadratic reciprocity turn the latter symbols into $(q/o(L_j))=1$, where $o$ denotes odd part.

The [Pell divisor estimate](pell-tail.md) gives $y-o(y)$ indices $3\le j\le y$ with an odd prime outside $j$ of odd valuation in $L_j$. Each such prime is new at $j$ because $\alpha/\beta$ has exact order $j$ modulo that prime. The corresponding quadratic characters are independent. In any proposed nonempty dependency take the largest participating index and vary the unit at its new prime by the Chinese remainder theorem, leaving all other components fixed. The product of the characters changes sign. Thus the admissible classes number at most $M 2^{-y+o(y)}$.

Choose $y=\lfloor A\sqrt{\log X}\rfloor$ with $c/\log2<A<\pi/\sqrt{3\log\alpha}$. Then $M\le X$ eventually, so every class contains at most $2X/M$ positive integers through $X$. Adding the $O(y^2)$ exceptions proves the estimate.

**A version avoiding the divisor estimate.** Take only prime indices $j\equiv3,5\bmod8$ up to $y$. Then $L_j=P_j\equiv5\bmod8$ and the terms are odd and pairwise coprime by strong divisibility. Each provides an independent character. The prime number theorem in progressions supplies $\gg y/\log y$ such indices, giving a bound $X\exp(-c'\sqrt{\log X}/\log\log X)$ for some $c'>0$ and all large $X$. This too gives convergence. Neither estimate implies that $\mathcal Q$ is finite.
