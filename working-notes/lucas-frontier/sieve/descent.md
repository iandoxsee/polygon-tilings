# From arbitrary factorizations to two questions about signs

**Conditional reduction, with finite checks.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. Write $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$. A witness at $n$ is a prime away from $P^2-4Q$ dividing $U_n$ to odd order and dividing no earlier positive-index term.

Write $N=n/2$ if $n\equiv2\bmod4$, and $N=n$ otherwise. **If H and D below hold for every indicated modulus, there is a witness whenever $N\ge73^2$.** This uses the earlier [prime power](digits.md) and [fixed multiple](multiples.md) drafts. Neither H nor D is established in general. The number 73 is a convenient cutoff for this reduction. We do not predict exceptions below $73^2$.

**Idea.** Remove one prime factor $p$ and test the resulting smaller field. If $p$ occurs twice or more, the reference symbol vanishes downstairs. We ask whether the only prefixes giving such signs are the two ends of the list (H). If $p$ occurs once, removing the multiples of $p$ gives precisely two prefixes, one with its argument multiplied by a unit. We ask whether they can reproduce the reference symbol (D). The same two questions suffice regardless of how many different primes occur.

![Two alternatives on removing one prime](descent.svg)

**A consequence already accessible by finite computation.** Take $73\le m\le3000$ odd or divisible by four. For any odd prime $p\nmid m$ with $p\not\equiv\pm1\bmod m$, the draft gives a witness at $mp$ and also at $2mp$ if $m$ is odd. There is no size bound on $p$. This follows directly from D at $m$ and §2. For example, at $m=105$ this tests an entire family of squarefree indices with four prime factors. The same argument allows $p\equiv\pm1\bmod m$ when a larger prime divides $m$. At odd semiprimes it suffices to check D at the larger prime.

## 1. Two elementary questions

Take $m\ge3$. Use positive odd units $r$ modulo $2m$. Write $I_m$ for the increasing list of $0<j<m/2$ prime to $m$. For a prefix $A$ of this list, possibly empty or full, define the bit vectors

$$
 X_A(r)=\sum_{j\in A}\lfloor rj/m\rfloor,\qquad
 X_A^s(r)=X_A(sr)+X_A(s)
$$

with $s$ another odd unit. All sums of bits are modulo two. The second vector measures signs at the conjugate indexed by $s$. Define $J_m=J(m,m;\cdot)$ as in the [certificate theorem](compression.md#1-the-sign-equations), including its correction at exponent 2.

Let $q$ be the largest prime of $m$, and $h=m/q^{v_q(m)}$. The allowed error vectors $L$ are as follows.

* If $h=1$ and $q$ is odd, allow zero and the Legendre bit modulo $q$.
* If $h>1$ and $h$ divides either $q-1$ or $q+1$, allow every vector depending only on $r\bmod 2h$ and zero at 1.
* Otherwise allow only zero.

**H (homogeneous equation).** For $m\ge73$ with at least two different prime factors, does $X_A=L$ imply that $A$ is empty or full? Include $m\equiv2\bmod4$.

**D (two prefixes).** For $m\ge73$ odd or divisible by four, is it impossible to have

$$
 J_m=X_A+X_B^s+L
$$

for any two prefixes $A,B$ and any $s$?

The quantifiers are deliberately strong. The two prefixes need not come from a common cutoff. A collision could therefore refute D without refuting the Lucas conjecture. At 35 the computation finds a collision candidate even though the [individual tests](individual.md) rule out a failure at the index 35 itself.

## 2. What removing a prime does

Suppose a witness is absent at $n$. We recall the [comparison proof](comparison.md) with the order argument in [compression](compression.md). In $K_N=\mathbb Q(\zeta_N+\zeta_N^{-1})$ the element $B=P^2-2Q\mp Q(\zeta_N+\zeta_N^{-1})$ has even finite valuations except possibly at a place over the largest prime of $N$. Here the minus sign applies for $n=N$. An index prime $\ell$ in its norm requires $N/\ell^{v_\ell(N)}\mid\ell\pm1$. This excludes all smaller odd primes, and 2 divides $Q$. Use the reference $R_N=5-2(\zeta_N+\zeta_N^{-1})$ and the units

$$
 E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z).
$$

The real signs of $B$ select one prefix up to $k<N/2$, or a suffix for $n=2N$. At mixed odd $N$ the full sign bit of the top unit is zero. For a lower unit from $K_m$, the full bit is its norm sign repeated $[K_N:K_m]$ times. When removing a singleton this degree is even. When removing a repeated odd prime, $m$ still has mixed support and its full bit is zero by the same permutation argument. Thus the same prefix works below. We use only mixed $N$ here.

Put $m=N/p>2$. The trace of $\xi_N=\zeta_N+\zeta_N^{-1}$ to $K_m$ is zero when $p\mid m$, and $-\sigma_s\xi_m$ otherwise, where $s=p^{-1}\bmod 2m$ in the latter case ($p$ odd). Indeed sum over lifts of 1 modulo $m$. All lifts sum to zero, and only in the second case is a lift omitted, the multiple of $p$. Consequently the norm of $R_N$ is congruent modulo four to 1 or $\sigma_s R_m$, respectively. Both comparisons are totally positive. The projection and reciprocity argument of [the paired equation](compression.md#why-the-paired-equation-holds) identifies their odd symbols against lower units.

If the potential old prime is retained in $m$, it is still the largest prime $q$ there. At that place $\zeta_m$ reduces to order $h$, so the contribution of any fixed conjugate of $E_r$ depends only on $r\bmod2h$ when $h>1$. For $h=1$ the unit reduces to $r$, giving at most the Legendre bit. These are exactly the allowances in §1, possibly enlarged. When the largest prime is removed completely we require that the order argument already excludes it.

Write $F_m(u,r)$ for $X_A(r)$ with $A$ ending at bound $u$ when $u<m/2$. Extend to $0\le u<m$ by the identical sum over all allowed $1\le j\le u$. Reflection $j\mapsto m-j$ preserves parity since $r$ is odd. Thus $F_m(u,r)=F_m(m-1-u,r)$ and every such vector is a prefix vector.

**Repeated $p$.** Test $E_r(\zeta_m)$. At every position $j$ its sign is $\lfloor rj/m\rfloor+\lfloor j/m\rfloor$. This is periodic modulo $m$ and sums to zero over complete periods by reflection. The coprimality filter is unchanged. We obtain

$$
 F_m(k\bmod m,r)=L(r). \tag{1}
$$

**Single $p$.** Test $E_r(\zeta_m^s)$. The matching conjugations of the unit and reference give $J_m(r)$. First sum over all positions prime to $m$, then remove multiples $j=pi$. The first sum gives the translated vector at $k\bmod m$ by the same periodicity. On multiples of $p$ the conjugation disappears since $sp\equiv1\bmod 2m$. Hence

$$
 J_m(r)=F_m(\lfloor k/p\rfloor,r)+
 F_m(k\bmod m,sr)+F_m(k\bmod m,s)+L(r). \tag{2}
$$

All odd units at $m$ are available because these tests are units in the lower field. This proves the finite consequence in the introduction when D is checked there.

## 3. Sorting a general index

Assume $N\ge73^2$. The [prime-power draft](digits.md) treats one prime. For mixed support:

* If two or more primes occur once, remove the smallest of those. It is at most $\sqrt N$, and a larger prime remains. Equation (2) contradicts D.
* For each prime $p$ occurring at least twice, $m=N/p\ge\sqrt N$. By (1) and H the cutoff must agree, on the unit positions, with $tN/(2p)$ for some integer $0\le t\le p$.
* If there are at least two repeated primes, their two grids force an endpoint. Section 4 excludes this case.
* Otherwise there is exactly one repeated prime and exactly one singleton. Section 5 treats it.

Here is the grid assertion in detail. After folding the cutoff modulo $m$, the empty prefix has bound zero since 1 is a unit. The full prefix begins at the unit just below $m/2$. That unit is $(m-1)/2$ for odd $m$, $m/2-1$ for $4\mid m$, and $m/2-2$ for $m\equiv2\bmod4$. In the last case the intermediate position $m/2-1$ is even and $m/2$ is a nonunit since $m>2$. Consequently $k$ is within two of the grid point, with no change on unit positions, including at the endpoints of the intervening gap. More precisely a unit at the smaller included endpoint stays included. For distinct repeated primes $p,l$ different points on the two grids are at least $N/(2pl)\ge\sqrt N/2$ apart. Their common points in the half interval are just 0 and $N/2$.

## 4. An endpoint is impossible with two repeated primes

The full sign of $E_r$ is zero at mixed odd levels as above. It is also zero at mixed levels $4\mid N$. Here is a verification of the even case. Write $rj=\pm j'+b_jN$ with $j,j'$ in the half list. The floor bit is $b_j$ plus the minus-sign bit. The sum of minus-sign bits is the permutation sign bit on the units modulo $N$, by pairing opposite units. The sum of $b_j$ is the permutation sign bit on the units modulo $2N$ up to sign, by pairing the two lifts of each class modulo $N$ up to sign. In both groups multiplication by $r$ is an even permutation. Indeed both have a noncyclic 2-part. For the first group use CRT. For the second, the units modulo $2^{v_2(N)+1}$ have 2-rank two and an odd prime adds at least one rank before quotient by sign. In a group with noncyclic 2-part any translation has an even number of cycles.

Take the actual prefix to be empty or full. If an old prime is possible use the [paired comparison](compression.md#why-the-paired-equation-holds) with the largest prime $q$ and $M=N/q$. The extra unit also has full sign zero. Indeed $M$ still has mixed support and is odd or divisible by four. Otherwise use $M=N$. Thus in either case

$$
 J(N,M;r)=0\quad\text{for all tests}.
$$

Set $C=N/\operatorname{rad}M$. At least two distinct primes divide $C$, and each prime of $N$ divides $C$ except possibly one odd singleton. For $q$ removed completely the extra factor $q$ is in $C$. All exponents $v=N/w$ in the symbol are greater than two. For a positive unit $b$ modulo $N$ take an odd inverse $r$ of $b$ modulo $N$. The inverse bits give

$$
 J(N,M;r)=\sum_{u\mid\operatorname{rad}M}\lfloor 2b/(Cu)\rfloor .
$$

This counts modulo two the positive integers up to $2b/C$ coprime to $M$. It is one if $1<2b/C<3$ and $M$ is even. For odd $M$ we need $1<2b/C<2$.

For even $C$ take $b=C/2+e$ or $3C/2-e$, choosing $e=1$ if $4\mid C$ and $e=2$ otherwise. Both are odd, coprime to $C$ and in the required range since $C\ge6$. The possible missing odd prime cannot divide both since their sum is $2C$.

For odd $C$ take $b=(C+1)/2$. If the missing prime divides this number, take $b=C-1$. The missing prime is odd and divides $C+1$, so it cannot divide $C-1$. Both choices give $1<2b/C<2$. This contradicts the zero bit.

## 5. A repeated prime and a singleton

Write $N=mq$ with $m=p^a$, $a\ge2$, $q$ an odd prime different from $p$. Here $q$ denotes the singleton, which need not be the larger prime. By §3 use $k=\lfloor tN/(2p)\rfloor$ with $0\le t\le p$. Substituting this representative is legitimate in any sum over the original unit positions.

### 5a. When the singleton could be old

This requires $q\equiv\pm1\bmod m$. Use the paired comparison at $N,m$. Its real bit equals the original $F_N(k,r)$ plus

$$
 F_m(\lfloor k/q\rfloor,r)+F_m(k\bmod m,r).
$$

The two extra terms cancel. Put $z=tm/(2p)$. If $p$ is odd then $q=C_0m\pm1$ with $C_0$ even, so $qz\equiv\pm z\bmod m$ even for half-integral $z$. If $p=2$ then $z$ is integral. Reflect as in §2. When $z$ is integral and $p\mid z$, the point $z$ itself contributes nothing, so the two reflected bounds give identical sums. For $p=2$ we use this only when $m\ge16$. The required target is

$$
 [2(r^{-1}\bmod N)>N]+[2(r^{-1}\bmod N/p)>N/p].
$$

**Odd $p$.** Take slopes $r_\pm=1\pm2N/p$, adding $2N$ if necessary. Since $p^2\mid N$, the inverses have the opposite signs of the perturbations. The two target bits differ, as the lower inverse is 1 in both cases.

The real bits agree. At a unit $j\le k$, write $x=j/N$ and $u$ for the distance of $2j/p$ to the nearest integer. The sum of the two floors has odd parity precisely when $x<u$. Equality would make $r_+j/N$ or $r_-j/N$ integral, impossible. On each residue pair $\pm b\bmod p$, $u$ is fixed and is a multiple of $1/p$. Hence we are counting unit positions in that pair up to a multiple of $N/(2p)$. Every block of length $N/p$ contains $2p^{a-2}(q-1)$ such positions. Reflection within a block exchanges its halves and preserves the residue pair, so each half contains an even number. This contradicts the opposite targets.

**$p=2$, $m\ge16$.** Use $r=1+N/2$, its own inverse. The target is one. For odd unit $j\le k=tN/4$ the floor parity is that of $\lfloor j/2\rfloor$. Among the integers through $k$ there are $tmq/16$ in class 3 modulo 4. Of these $tm/16$ are multiples of $q$ since multiplication by $q$ permutes the odd classes. The difference is even.

### 5b. All remaining singleton cases

When $m\ge73$ remove $q$ and use D at $m$ as in §2. If $p$ is larger and could be old, its Legendre bit is already allowed. For $m=4,8,9$, including the old singleton cases, use the [fixed-multiple theorem](multiples.md) since $q\ge29$.

For the remaining prime powers $m<73$, $q>73$ and $q\not\equiv\pm1\bmod m$. Thus no old prime is possible. In (2) the two bounds are $\lfloor tm/(2p)\rfloor$ and $\lfloor (tq\bmod 2p)m/(2p)\rfloor$. Try every odd unit $q\bmod 2m$, omitting the two excluded classes modulo $m$, for every $t$. The [short computation](boundaries.py) leaves only $m=16$, $t=1$, $q\equiv5,11,21,27\bmod32$.

Here $k=4q$. For these four residues respectively use $r=1+lq$ with $l=6,2,6,2$. The [output](boundaries.txt) checks disagreement in the original equation at representatives $q_0=32+(q\bmod32)$. These representatives need not be prime. We evaluate only the formulas with the real filter $2\nmid j,\ q_0\nmid j$ and the four inverse terms at $16q_0,8q_0,16,8$. To see periodicity, write $j=bq+i$ with $0\le b<4,\ 1\le i<q$. Its floor is $\lfloor(lj+b)/16\rfloor$. Adding 32 to $q$ preserves parity on the old positions and adds a full period of length 32 whose halves agree in parity. At $vq$ for $v=8,16$ the inverse is $1+q(-l/(1+lq)\bmod v)$, so the bit is fixed too, including equality at the midpoint of the coefficient range. This completes the conditional reduction.

## 6. Checks and open steps

[descent.cpp](descent.cpp) verifies H on all mixed levels through 3000 and D on all levels from 73 through 3000 that are odd or divisible by four. It lists any unresolved rows even below the proposed thresholds. No H row remains. The largest unresolved D level is 72. See the [log](descent.txt).

For a periodic allowance, subtract one representative in each residue class modulo $2h$. Otherwise subtract the coordinate at 1. For an odd prime power also try adding the Legendre vector. This removes the allowed error. For a coordinate pair $r,b$ the contribution of position $j$ to a translated prefix is

$$
 \lfloor r(sj)/m\rfloor+\lfloor b(sj)/m\rfloor\pmod2 .
$$

Only $sj\bmod 2m$ matters. Replacing $s$ by $s+m$ or $-s$ leaves the difference unchanged by oddness and reflection, so one sign suffices. Store the target plus each prefix and look up each translated prefix. The hash table compares complete stored words and probes past collisions. Up to 64 deterministically selected coordinates suffice for rejection. An actual equality would persist on every selection. The code is quadratic per modulus in the number of prefix positions apart from setup and table costs.

[reference_descent.py](reference_descent.py) instead uses every coordinate, direct Jacobi symbols of cyclotomic values and the full set of odd translates through 150. The [unresolved levels](reference_descent.txt) agree exactly. [audit_descent.py](audit_descent.py) compares (1) and (2) **before** assuming failure by replacing $L$ with the Jacobi bit of the test unit computed in the actual Lucas norm ring. The [log](audit_descent.txt) also checks §5a against direct sums for both signs of the congruence. The latter checks allow composite representatives for $q$ and use only the stated floor and inverse formulas.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra descent.cpp -o /tmp/lucas-descent
/tmp/lucas-descent 3 3000 | diff - descent.txt
python3 -B boundaries.py | diff - boundaries.txt
python3 -B reference_descent.py | diff - reference_descent.txt
python3 -B audit_descent.py | diff - audit_descent.txt
~~~

Use Python 3.10 or later with SymPy for the last two commands. The tests are finite. The outstanding steps are to prove H and D uniformly, or to recover the restrictions on actual cutoffs and translates at any collisions. The seven-test result at primes alone does not prove D even at a prime because D permits an additional translated prefix.

This research draft concerns [Granville, §7](https://arxiv.org/abs/1212.6306). It awaits independent review and has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation and writing.
