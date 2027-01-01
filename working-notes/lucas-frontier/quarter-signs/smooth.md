# Prime supports through 10,000 for D equal to 5 and 15

This is a computer-assisted draft using the arithmetic sign transfers at [a526915](https://github.com/iandoxsee/polygon-tilings/tree/a526915/working-notes/lucas-frontier/sieve). The finite certificate uses the elementary projection and deletion technique of [Peeling, §2](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/peeling.md). It is independent of the two new local rank criteria for [5](five.md) and [15](d15.md).

**Claim.** Let $v$ be positive and odd. Assume $P,Q$ coprime with $P^2>4Q$. For either row, every $n\ge13$ whose prime factors are all at most 10,000 has a primitive prime divisor outside the discriminant of odd multiplicity.

| Coefficient | Condition |
|---|---|
| $Q=5v^2$ | $4\mid P$ |
| $Q=15v^2$ | $2\mid P$ |

There is no bound on prime exponents or the size of the index. **Update.** [The new proof](q5.md) drops the prime bound throughout the first row. [The later proof for 15](q15.md) removes it in several classes and extends the residual certificate through 100,000.

## 1. Deletion certificate

Write $n=2^a m$, $m$ odd, and $D=5$ or $15$. When $m>3$, use [Common quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/common-quarter.md) for $4\mid P$, or [Critical quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/critical-quarter.md) for $2\parallel P$ and $D=15$. Their condition is nonvanishing of $\delta_2\prod_{l\in S}\delta_l T_m$ where $S$ is the set of primes of $D$ absent from $m$.

For fixed $S$, allow all odd primes up to the bound outside $S$, forming a candidate set $L$. If $p\in L$ divides a missed $m$, project to $p$ by $x=(m/p)y$. Fold the quarter interval, removing multiples of each other prime in the support by inclusion-exclusion. The projection adds one difference for each such prime. All unit multipliers at $p$ lift. Projecting first to the radical is valid by [the folding calculation](q3.md). Applying the differences for every additional prime of $L$ cannot make the zero function nonzero. Therefore if
$$
 \delta_2\prod_{l\in S\cup (L\setminus\{p\})}\delta_l T_p
$$
is detected, delete $p$. This works for every exponent of $p$ at once.

[peel_more.py](peel_more.py) takes a primitive root $g$ and the odd lift $u$ of $g$. Write $N=(p-1)/2$. At the inputs $x=g^i$ the word $T_p(x,u)$ equals the cyclic sum of shifts by $\log_g j$ over quarter positions $j$ of the word
$$
 W_i=([g^i]_p+[g^{i+1}]_p)\bmod2.
$$
Here brackets give least residues. This follows by subtracting the two floors with odd $u$, and both parities flip together under negation. The checker multiplies packed binary words with block size exceeding $\log_2 N$, so coefficient sums have no carries between blocks. Every remaining difference is a cyclic rotation and XOR.

| Missing primes | Initial | Successive descending passes | Remaining |
|---|---:|---|---|
| 5 | 1227 | 60, 15, 4, 3, 1, 1 | 3 |
| 3 and 5 | 1226 | 59, 14, 3, 2, 0 | none |

With only 5 missing, the remaining pure powers of 3 above 3 project to 9, where $x=1,u=5$ gives bits $0,0,1,0$ at shifts $1,2,5,10$. With only 3 missing use [the two-difference proof](q3.md) or the earlier peeling certificate, leaving $m=5$. With nothing missing use the existing doubling theorem in Common quarter §5. This leaves odd parts 1 and 3 in the first row and 1, 3 and 5 in the second.

## 2. Elementary residual indices

Write $s=2^{a-1}$, $V=V_s=\alpha^s+\beta^s$, $q=Q^s$. For the remaining indices $s$ is even, $V>0$, $V\equiv2\bmod4$, and $V$ is coprime to $Q$. Let $C_n$ be the homogeneous cyclotomic factor. The order argument of [Return](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/return-rank.md) reduces the goal to nonsquareness after removing primes of the index.

* For $m=1$ we have $s\ge8$, $C_n=V\equiv P^s\equiv1\pmod5$ and $V/2\equiv3\pmod5$, a nonsquare.
* For $m=3$ we have $s\ge4$, $C_n=V^2-3q$ odd and prime to 3. Indeed when $3\mid Q$, $3\nmid V$ follows from coprimality. Otherwise $V_4=V_2^2-2Q^2$ is nonzero modulo three, and further doublings preserve this. A square $Y^2$ would give coprime positive odd factors $(V-Y)(V+Y)=3q$. The one prime to 5 is a fourth power or three times a fourth power, hence 1 or 3 modulo 5. Yet their sum is $2V\equiv2\pmod5$.
* For $m=5$ only $D=15$ remains, with $s\ge2$. Here $C_n=V^4-5qV^2+5q^2$ is odd and prime to 5. A square yields positive factors
$$
 (2V^2-5q-2Y)(2V^2-5q+2Y)=5q^2.
$$
  They are coprime, since their sum $4V^2-10q$ is coprime to $5Q$. The factor prime to 3 must be one modulo three by the sum. It cannot contain 5, since then its exponent of 5 would be odd and all other exponents multiples of four. Thus it is a fourth power prime to 5, hence one modulo 5. But $4V^2-10q\equiv4\pmod5$ since $V^2\equiv P^{2s}\equiv1\pmod5$. This is impossible.

An additional 82,836 direct recurrence checks over both families at indices 13 through 120 all passed. The certificate and the proof cover arbitrarily large eligible indices.

## 3. An infinite set of allowed prime factors

For either row of the table, all indices
$$
 n=2^a 3^b 19^c \prod_{r\in B} r^{e_r},\qquad
 a,b\ge0,\ c,e_r\ge1
$$
are covered by the new local criteria and the same arithmetic drafts, where $B$ is any finite set of odd primes $r\equiv2\pmod3$. In particular neither the size nor the number of the primes in $B$ is bounded.

Indeed when both 3 and 5 are missing take $p=19$ in [the nine-ratio test](d15.md). When only 5 is missing use $p=19$ in [the four-argument test](five.md). At 19 the orders of both 25 and 4 equal 9. Every other prime $r$ of the odd support has $3\nmid r-1$, so the exponent $E$ in either applicable test is prime to 9. Thus $h=2$ at 19 in each case, and both finite span tests pass, as verified in [check_19.py](check_19.py). When only 3 is missing use [the two-difference theorem at 3](q3.md), and when neither is missing use Common quarter §5. The conclusion includes prime factors congruent to 1 modulo 19, which kill a direct projection to 19 alone.
