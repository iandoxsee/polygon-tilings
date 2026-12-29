# Four slopes remove the endpoint assumption

**Research draft for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\pmod4$ and $P^2<4Q$. Set $U_0=0$, $U_1=1$ and $U_{i+2}=PU_{i+1}-QU_i$. A witness at $n$ is a prime away from $P^2-4Q$ that divides $U_n$ to odd order and divides no earlier positive-index term.

**Theorem.** Let $N$ be a positive integer with at least two distinct odd prime factors, in which every prime occurs at least twice. Put $q$ equal to its largest prime factor and $h=N/q^{v_q(N)}$. If

$$
 h\nmid q-1\qquad\text{and}\qquad h\nmid q+1,
$$

there is a witness at $N$ and, for odd $N$, also at $2N$. For an individual one of these indices $n$ the same conclusion holds without the two nondivisibilities if $q\nmid U_n$.

There is **no bound on the primes, the exponents or the number of primes**. For example this proves the assertion at $p^a q^b$ and $2p^a q^b$ for odd primes $p<q<p^2-1$ and arbitrary $a,b\ge2$. It applies equally when $q$ is much larger, provided $p^a\nmid q\pm1$.

The previous [argument with roots of unity](spectrum.md) needed the homogeneous assertion H at a smaller level. H would say that a prefix with the required lower signs must be empty or full. Here we keep the cutoff anywhere in its block. In the odd case, three slope comparisons force a crossing near the end of the block. Once that happens, doubling the slope makes a second count include **all** the even positions in the remaining interval. Their parity is already known. In the even case the same idea works with a residue class modulo four. Neither H nor D nor a finite search enters this proof.

![An odd-level example in which the first crossing forces the rest of the interval into the doubled test](crossings.svg)

The [old-prime argument](windows.md) now treats the remaining congruences through $q=100000$ and gives additional criteria at arbitrary powers of the largest prime.

## 1. The two sign equations we need

Write $s$ for the product of the distinct odd primes of $N$, $D=N/s$ and $a=s$ for odd $N$, $a=4s$ for even $N$. Then $s^2\mid N$, $a\mid D$ and $s\ge15$. Set

$$
 F_m(k,r)=\sum_{1\le j\le k,\ (j,N)=1}
 \left(\lfloor rj/m\rfloor+\lfloor j/m\rfloor\right)\pmod2.
$$

All subsequent counts and equalities of bits are modulo two. Remainders are least nonnegative. Assume a witness is absent. The [sign comparison](compression.md#1-the-sign-equations) gives one integer $0\le k<N/2$ such that for every positive odd $r$ prime to $N$,

$$
 F_N(k,r)=\sum_{w\mid\operatorname{rad}N}
 [2(r^{-1}\bmod (N/w))>N/w]. \tag{1}
$$

The possible index prime in the norm is $q$. It would require $h\mid q\pm1$ and would divide $U_n$. Either hypothesis in the theorem thus excludes its local contribution. The least exponent $N/\operatorname{rad}N$ is at least $s$, so the correction at exponent two never occurs.

We also use
$$
 F_m(k,r)=0 \qquad(m=a\text{ or }s) \tag{2}
$$
for all positive odd $r$ prime to $m$. Here is the deduction from [lower-level comparison](descent.md#2-what-removing-a-prime-does). Test $E_r(\zeta_m)$ in the top field. Its real signs give the two floors in $F_m$. The reference $5-2(\zeta_N+\zeta_N^{-1})$ has relative norm 1 modulo four since the trace of $\zeta_N+\zeta_N^{-1}$ vanishes already on removing one repeated odd prime, with $m$ still dividing that lower level. The reference is totally positive. Reciprocity therefore gives no reference bit, and the index prime has been excluded. For the suffix at $2N$ the full sign is zero. The lower full sign is the sign at $s$ repeated by the relative degree. At each odd mixed level here multiplication permutes the units modulo that level with even sign, by the noncyclic 2-part of the group. Pairing opposite units identifies this sign with the full floor parity for odd multipliers, as in [the endpoint proof](descent.md#4-an-endpoint-is-impossible-with-two-repeated-primes). This justifies using the same cutoff. We rely on the arithmetic comparison in the linked drafts.

One more consequence of (2) will be convenient. For any even $t$ prime to $s$ the base sum
$$
 \sum_{1\le j\le k,\ (j,N)=1}\lfloor tj/s\rfloor \tag{3}
$$
is independent of $t$. Indeed use the odd lift $t+s$ in (2). The two sums differ by $\sum(j+\lfloor j/s\rfloor)$ over the same positions. This also works for $2t$.

## 2. Four small residues

For $t$ a unit modulo $s$ use a positive even lift and take $r=1+tD$. These are odd units at $N$. Define
$$
 H(x)=[2(x\bmod s)>s],\quad J(t)=\sum_{w\mid s}H(wt),\quad R(t)=J(t)+J(2t).
$$
Fractions in the arguments below denote inverses modulo $s$. The elementary values needed are
$$
 J(1)=0,\quad J(1/2)=1,\quad J(1/4)=1,\quad J(-t)=1+J(t). \tag{4}
$$
Indeed every proper divisor $w$ lies below $s/2$ and is odd, so $(s+w)/2$ is its upper-half residue after halving. There are an odd number of proper divisors. After division by four a proper divisor lands in the upper half precisely for $w\equiv s\bmod4$, by writing the representative as $(w+cs)/4$ with $c=1$ or $3$. The number of all divisors in this class is even. Either every prime is 1 modulo four or toggling one prime interchanges the two classes, and there are at least two primes. Removing $s$ leaves an odd count. Negation reverses each proper-divisor bit.

Since $N\mid D^2$, the inverse of $r$ is $1-tD$ modulo $N$. For $v=N/w$ the bit in (1) is
$$
 [s\nmid wt]+H(wt).
$$
Indeed in fractions of $v$ the residue is $-wt/s$ with offset $1/v$. If $e=(s,w)$, the spacing is $e/s$ and $v\ge s^2/e$, so the offset cannot change halves or wrap a nonzero residue. At odd $N$ the sum is $1+J(t)$. At even $N$ pair $w$ odd with $2w$ to get $R(t)$.

At odd $N$ also use $r'=2r+N$. Twice its inverse reduces modulo $v$ to $1+(-wt\bmod s)D/w$ in the least residue range. Its parity gives the upper-half bit of the inverse. As $D/w$ is odd, that bit is $[s\mid w]+H(wt/2)$. Indeed for $z=wt/2\bmod s$ the residue of $-2z$ is even exactly when $z=0$ or $2z>s$. Thus the **sum** of (1) at $r,r'$ has target $J(t)+J(t/2)=R(t/2)$, since the constant one per divisor sums to zero.

## 3. Count crossings, keeping the unfinished block

Write $d=\lfloor k/D\rfloor$, $g=\lfloor2k/D\rfloor$. Then $2d<s$, $2d\le g<s$. For each allowed $j$,

$$
 \lfloor rj/N\rfloor
 =\lfloor tj/s\rfloor+
 \sum_{1\le i\le j/D}[tj\equiv-i\pmod s]. \tag{5}
$$

Let the block length $l$ be $s$ for odd $N$ and $2s$ for even $N$. In a complete block there is exactly one allowed position for each unit residue modulo $s$. In the even case this is its odd lift. Put $b_0=k\bmod l$.

For a fixed $1\le i\le d$ the count starts at $iD$, a block boundary and a nonunit. Every complete block contributes a bit independent of $t$. In the last partial block a position $j$ contributes just when $(-tj\bmod s)\le d$, since the residue cannot be zero. By (3) the base sum can be dropped in comparisons.

When $N$ is odd add the equation at $r'$. Its extra integer $j$ is constant in $t$, and its base floor uses $2t$ in (3). Its even heights cancel exactly with the heights in (5). Each odd height $i\le g$ begins at $iD/2$, halfway through a block since $D/s$ is odd. With $m=(s-1)/2$ the floor of this starting point is congruent to $m$ modulo $s$. After removing complete blocks the count is therefore on the positions strictly above the smaller of $m,b_0$ through the larger. If the interval runs backwards, subtraction equals addition modulo two.

**Folding.** We may use $b=\min(b_0,l-1-b_0)$ and assume the initial interval ends at $b$. If it was reflected, the complement in the first count costs a full block, independent of $t$, and $j\mapsto l-j$ replaces $t$ by $-t$. For the paired count reflection carries the interval between the two cutoffs to $(b,m]$ with exactly the same replacement. By (4) negation changes $J$ by a constant and preserves $R$. We use only differences. The four tests in either case are closed under negation.

## 4. Odd indices

Let $I$ be the units in $[1,b]$ and $V$ those in $(b,m]$. Then
$$
 |I|\equiv0,\qquad \#\{j\in V:2\mid j\}\equiv0. \tag{6}
$$
Indeed each summand of (2) at $s$ is periodic modulo $s$ and unchanged in parity by reflection, so full periods cancel and folding is legitimate. At $2s-1$ it is one on every position and at $s+2$ it is $j\bmod2$ on the lower half. Thus $I$ contains evenly many positions of each parity. The entire lower half has the same property by the full sign argument in §1.

Take $t=\pm1,\pm1/2$. By §§2–3 each of the following expressions must be constant in $t$:
$$
 A(t)+J(t),\qquad C(t)+R(t/2),
$$
where
$$
 A(t)=\#\{j\in I:(-tj\bmod s)\le d\},
$$
$$
 C(t)=\#\{j\in V:i=(-2tj\bmod s)\text{ is odd and }i\le g\}.
$$

Now $A(1)=0$ since $b,d<s/2$. By (4), $A(-1)=A(1/2)=1$. The first nonzero count forces $d<b$, since otherwise it counts all of $I$. The second forces $s-b\le2d$. In fact for even $j$ the residue of $-j/2$ is $s-j/2>d$, so some odd $j\le b$ must have $(s-j)/2\le d$.

Consequently $C(-1)=0$ since $2j<s$ is even throughout $V$. At $t=1/2$ the residue is $s-j$, at most $s-b\le2d\le g$. Hence $C(1/2)$ counts exactly the even positions in $V$, again zero by (6). But $R(-1/2)=1$ and $R(1/4)=0$. This contradicts constancy.

For the diagram take $N=33^2$, $k=343$. Then $b=13$, $d=10$ and $g=20$. The units through 13 are $1,2,4,5,7,8,10,13$. Only 13 contributes to $A(1/2)$. The doubled test counts 14 and 16, so its two hits cancel. This illustrates the final comparison without assuming that this cutoff comes from a Lucas sequence.

## 5. Even indices

Now $I$ consists of odd $j\le b<s$ prime to $s$. It contains evenly many positions in each of the classes 1 and 3 modulo four. To see this use (2) at $4s$ with $r=8s-1$ and $2s+1$. At the first multiplier each summand has parity one. At the second it has parity $\lfloor j/2\rfloor$ on the first block $1\le j<2s$, and repeats modulo $2s$ on odd positions after including the denominator floor. Indeed shifting from the first to the second block adds $s+1$ to the first floor and zero to the denominator floor. The full block contains $\varphi(s)/2$ in each odd class by reflection about $s$, an even number. The reflection $j\mapsto2s-j$ swaps the classes, so folding preserves the assertion.

Take $t=\pm1/2,\pm1/4$. The first count $A(t)$ of §4, now on this $I$, must make $A(t)+R(t)$ constant. At $-1/2$ the residue $(s+j)/2$ exceeds $d$. Since $R(\pm1/2)=1$ and $R(\pm1/4)=0$, both quarter counts must be odd.

A hit at $1/4$ requires $4i=s-j$ with $1\le i\le d$ and a hit at $-1/4$ requires $4i=s+j$. These are the only possibilities because $j$ is odd and $4i<2s$. If $4d<s$ the second count is empty. Otherwise the first counts the entire class $j\equiv s\bmod4$ in $I$, an even count. Either case contradicts the required parity.

## 6. Why the old-prime exception matters

Can we just insert the missing local bits in these same tests? Here is a counterexample to that approach. Take

$$
 (P,Q)=(61,6686),\qquad N=12321=3^2\cdot37^2.
$$

The prime 37 first divides at 9 and occurs to order one in the cyclotomic factor at $N$. The actual cutoff is $4661$, determined by the sign changes in $U_1,\ldots,U_N$. Indeed if $\theta=\arccos(P/(2\sqrt Q))$ then $U_j$ has the sign of $\sin(j\theta)$ and $k=\lfloor N\theta/\pi\rfloor$. The trace at the old place is $P^2/Q-2\equiv23\pmod{37}$. This lets us compute the quadratic character of each test unit by the trace recurrence.

This cutoff satisfies the selected lower tests at $s=111$ and all eight upper comparisons of §4 when the old bit is included. At $r=12211$ we get

| Level | Real bit | Reference bit | Old bit |
|---|---|---|---|
| $N=12321$ | 1 | 0 | 1 |
| $N/37=333$ | 0 | 0 | 1 |

The first row satisfies the corrected test. The extra row contradicts it. More precisely, the reference at 333 is the relative norm of the top reference, which is 1 modulo four because 37 repeats. The old bits are equal by Frobenius. In the [paired comparison](compression.md#why-the-paired-equation-holds) they cancel, leaving different real and reference parities. Thus this example **has** a witness. It shows that the proof needs more information in the old-prime case. It does not show that pairing at these slopes always suffices.

See [exact calculation](old_crossings.py) and [all the bits](old_crossings.txt).

**Pairing the same slopes still leaves a gap.** A second input is

$$
 (P,Q)=(5831,8502022),\qquad N=7027801=11^2\cdot241^2.
$$

Here $k=33281$. The prime 241 first appears at 121 and has valuation one in the cyclotomic factor at $N$. The trace at this prime is 80. The selected lower tests in the audit at $s=2651$ pass with their local bits. At all eight upper tests, both the corrected top comparison and the extra comparison at $N/241$ pass. Their paired versions therefore pass too. The extra test $r=5$ at $N$ gives real, reference and old bits $0,0,1$ respectively, a contradiction under missing witness.

The [reproduction](paired_limit.py) brackets $k$ using rational Taylor bounds and Machin's identity for $\pi$. It checks the cyclotomic valuation by Möbius inversion on valuations of the recurrence terms obtained by binary powering modulo $241^6$. See [the eight comparisons](paired_limit.txt). Both examples concern the finite choices of multipliers used here. Neither satisfies all necessary sign equations.

## 7. Scope and checks

* [Crossings.lean](Crossings.lean) checks the two final contradictions for arbitrary finite filters with the stated parity inputs and comparisons. See [axioms](crossings-lean.txt). The passage from Lucas failure to those inputs, including reciprocity, is outside Lean.
* [The audit](audit_crossings.py) computes (1) by actual modular inversion and (2) by the unfurled floor sums, for every cutoff on 123 levels. It also checks the reference by Jacobi symbols of $\Phi_N(2)$ through 4000 on these levels. See [output](audit_crossings.txt). On levels admitting an old prime this checks only the equations with the old term set to zero. The proof uses no finite verification bound.

~~~sh
python3 -B audit_crossings.py | diff - audit_crossings.txt  # requires SymPy
python3 -B old_crossings.py | diff - old_crossings.txt  # requires SymPy
python3 -B paired_limit.py | diff - paired_limit.txt  # requires SymPy
cd ../../lean
lake env lean ../lucas-frontier/sieve/Crossings.lean | diff - ../lucas-frontier/sieve/crossings-lean.txt
~~~

For example $N=3^2\cdot17^2$ admits the old prime 17 since $9\mid18$. The local bit can then vary between our slopes. The earlier [spectrum argument](spectrum.md) covers this example by a finite verification of H. The present proof gives no unrestricted treatment of that contribution. It also uses the repeated-prime hypothesis in the inverse formula and the alignment of the crossings. Indices with primes occurring once need further work.

This draft concerns [Granville, §7](https://arxiv.org/abs/1212.6306). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, implementation, writing and checks. No claim of priority or independent verification is made.
