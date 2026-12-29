# Products with no bound on the number of primes

**Proposed computer-assisted result.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. Set $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$. For the indices $N$ below, each of $N$ and $2N$ has a prime away from the discriminant dividing the term to odd exponent and dividing no earlier positive-index term.

**Variable support.** Choose one row. Form $N$ from any number of distinct odd primes, at least two, each in either listed class modulo the indicated modulus. Give each prime any positive exponent independently. Squarefree products are allowed.

| Modulus | First residue | Second residue |
|---:|---:|---:|
| 77,805 | 30,046 | 68,506 |
| 855,855 | 6,106 | 481,471 |
| 855,855 | 114,676 | 372,901 |
| 855,855 | 159,721 | 327,856 |
| 855,855 | 196,186 | 291,391 |
| 855,855 | 241,231 | 246,346 |
| 855,855 | 526,516 | 816,916 |
| 855,855 | 613,141 | 730,291 |
| 855,855 | 658,186 | 685,246 |

For instance $613141^a\,1041511^b$ belongs to the first row for all $a,b\ge1$. We can keep multiplying by powers of primes in that row. All classes are units, so Dirichlet's theorem supplies infinitely many primes in each. Mixing rows is outside the statement.

**Fixed support.** The same conclusion holds when the set of distinct primes dividing $N$ is exactly one of

$$
 \{11,23\},\quad\{2003,4007\},\quad
 \{2003,16048037\},\quad\{101,103,107\}.
$$

In particular $16048037=4\cdot2003^2+1$. At exponent two on 2003 the larger prime can be old. Both the upper bound 2000 and the excluded congruence in the [earlier calculation](odd-pairs.md) matter in this example.

![Only three pairs of residues can occur, regardless of how many factors are added](products.svg)

## Why residue classes work

Use the [certificate theorem](compression.md). The only large data needed for a list of tests are the residues of $V/w$ counted modulo two, plus the flags for the actual terms 1 and 2. Here all indices are odd. We can compute the possible lists **once for an entire family**.

Let $D>1$ be odd and let $A$ be any nonempty set of units modulo $D$. Use their odd lifts modulo $2D$. Take tests $r>1$ dividing $D$. For an odd integer $V$ supported on the classes, write $U(V)$ for the residues of $V/w\bmod 2D$ occurring oddly often as $w$ runs over the divisors of $\operatorname{rad} V$. Multiplication of a set by a unit acts on all its elements. The sum of two sets below is symmetric difference.

Start with $\{1\}$. Appending a new prime of class $t$ to power $a\ge1$ acts by

$$
 U\longmapsto t^{a-1}(U+tU).
$$

Indeed a divisor either uses that prime or omits it. For each $t$ the orbit in $a$ is finite. Repeatedly apply every transition until no new set occurs. Every nonempty product occurs in this closure by induction. Different primes can use the same class. The closure can be large for general $D$.

**Sufficient condition for any such $D,A$.** For each reachable set $U$, reduce modulo $2r$ for each test, cancelling coincidences in pairs. Require both checks below to reject every cutoff.

1. Use $U$ as the top residues with no lower level. Try both values of the flag for an actual 1, since the product may be squarefree.
2. For each possible class $t$ of the largest prime use $U$ as the lower residues and $tU$ as the top ones, with the flag zero.

The first check takes $V=N$. The second takes $V=M=N/q$, where $q$ is the largest prime. The top entries of (1) in the certificate proof are $N/w=q(M/w)$ for $w\mid\operatorname{rad} M$. None equals 1. This is valid whether or not $q$ divides $M$. The paired test only needs to apply when the old prime is possible. Checking every class allows extra cases and makes the result independent of the ordering of the primes. This proves the criterion for every number of factors.

### Why just three states suffice in the table

Each row has the form $s,s^2$ with $s$ of order three. After the first factor the state contains two members of $\{1,s,s^2\}$. Rotating a pair by a nonidentity power gives a different pair. Their sum cancels the shared member, leaving two again. Multiplication by any power just rotates the result. This step is [checked in Lean](Compress.lean) as an identity of evaluations against an arbitrary Boolean function.

[classes.py](classes.py) computes the closure and runs both checks at all divisors $1<r\le260$ of $D$. Each row gives three states and no surviving cutoff. For the larger modulus the program loops over the eight unordered pairs of inverse roots of order three that are nontrivial modulo each of $9,7,13,19$. See the [log](classes.txt).

[cubic.py](cubic.py) instead uses only those tests where $s$ retains order three, building the three states directly. See [output](cubic.txt). A separate [grid computation](grid.py) dispenses with the sorted sweep and the program's inverse-bit shortcut. For each of the same tests it lifts the two residues to large positive odd representatives, computes the inverse bit directly there, then toggles the flag for 1 when required. It enumerates both endpoint parities on the grid $j/(260^2+1)$ in the prescribed ranges. Distinct boundaries of denominator at most 260, including $0,1/2,1$, are at least $1/260^2$ apart by cross multiplication. Thus every interval contains a grid point. All [nine rows pass](grid.txt). These programs share the mathematical reduction.

## A different way to cover all exponents

For a given set of at least two distinct odd primes, [powers.py](powers.py) chooses a period $h$ and retains odd tests $r>1$ for which $p^h\equiv1\bmod r$ at every input prime. Put $L=2\operatorname{lcm}(r)$. Because the primes are odd, powers repeat modulo $L$ with period dividing $h$.

* Without an old prime, generate all possible multipliers $N/\operatorname{rad}N$ modulo $L$ by successive multiplication by each prime to powers $0,\ldots,h-1$. The squarefree flag may be true only at multiplier 1, where both values are allowed.
* For the old prime $q=\max p$, the product of the smaller prime powers must divide $q-1$ or $q+1$. For each sign, the exponent of each smaller prime $p$ ranges from 1 to $v_p(q\pm1)$. If any valuation is zero the sign gives no possibilities. Generate the corresponding multipliers with each exponent decreased by one. If $q$ occurs once, these are the lower multipliers $M/\operatorname{rad}M$. Otherwise include $q$ in the filter and multiply also by $q^j$ with $0\le j<h$, covering the exponent $v_q(N)-2$ modulo $h$. Multiply the lower residues by $q$ for the top.

This avoids a loop over tuples of exponents. At most $L$ distinct multipliers per choice of flags are stored. The modulus can itself be large. We refine with successively longer lists of tests using the same final modulus.

| Prime support | Period | Starting states | Possible old prime states included | Final test bound | Survivors |
|---|---:|---:|---:|---:|---:|
| 2003, 4007 | 60 | 3662 | 61 | 260 | 0 |
| 2003, 16048037 | 60 | 3723 | 122 | 260 | 0 |
| 11, 23 | 60 | 3662 | 61 | 260 | 0 |
| 101, 103, 107 | 12 | 217 | 0 | 819 | 0 |

The [log](powers.txt) includes a negative control. The same settings leave 807 states for 3 and 5. We make no inference from the survival of a state.

## Reproduction

Run in this directory with Python 3.10+ and the project's Lean toolchain. Only the audit and large input examples require SymPy.

~~~sh
for file in classes cubic grid powers audit_compress large
do
    python3 -B "$file.py" | diff - "$file.txt"
done
cd ../../lean
lake env lean ../lucas-frontier/sieve/Compress.lean | diff - ../lucas-frontier/sieve/compress-lean.txt
~~~

The [large inputs](large.py) take the first 3, 12, 32, 64 and 100 primes above a billion, with exponents $10^{100}+2i$ from $i=0$ onward. All five are [certified](large.txt) using tests up to 309. These are examples at specified exponents.

These are proof drafts for independent review addressing [Granville, §7](https://arxiv.org/abs/1212.6306). Neither the arithmetic nor the finite programs are fully formalized. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation and writing.
