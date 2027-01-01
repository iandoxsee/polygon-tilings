# Two local tests for all powers of a moving prime

[Combined Lean theorem](BothPowers.lean) · [Specialization at five](FivePowers.lean) · [Return density](return-density.md) · [Exact rank](exact-route.md) · [Conjugate descent](conjugate-route.md) · [Height gap](height-gap.md) · [Checks](neighbor-checks.txt)

Take coprime nonzero integer $P,Q$, with $\Delta=P^2-4Q\ne0$, $U_0=0$, $U_1=1$, $U_{i+2}=P U_{i+1}-Q U_i$ and $U_i\ne0$ at every positive index. A witness at $n$ is a prime outside $\Delta$ dividing $U_n$ to odd order and dividing no earlier positive term. A prime has rank $H$ when it first divides at $H$. Equivalently its positive zero indices are the multiples of $H$, by the recurrence matrix at the first zero. A prime of $Q$ cannot divide any positive term.

**The universal assertion above 30 is open.** The [earlier squarefree proof draft](../sieve/squarefree-complete.md) uses the coefficients to force the largest prime to have appeared earlier, then derives incompatible counts. That first implication is precisely what we lose in other coefficient classes. Here two different local calculations cover the two possibilities together on entire progressions. Both signs of the discriminant and all coefficient parities are allowed.

## A simple consequence

Let $m=\operatorname{rad}(H)$ be the product of the distinct primes in $H$. Assume some prime $p\ge5$ divides $H$. Take a prime $r$ of rank $H$ and any prime $q$ satisfying
$$
 q\equiv1\bmod 2m,\qquad q\equiv2,3\bmod5,\qquad q\text{ is a nonsquare modulo }r.
$$

Then **every** $Hq^a$ with $a\ge1$ has a witness, whether or not $q$ divides $U_H$. This is [fivePowers](FivePowers.lean). The hypotheses automatically exclude $5\mid H$. The theorem needs only the earlier rank at $r$ and congruences on $q$.

For instance $U_7(1,8)=-167$. Every admissible pair congruent to $(1,8)$ modulo 167 has rank 7 at 167 since 7 is prime. For each such pair **all** $7q^a$ work when $q$ is prime, $q\equiv1\bmod14$, $q\equiv2,3\bmod5$ and $(q/167)=-1$. This includes $q=43$. At $(1,8)$ it does not divide $U_7$, while at $(1,13368)$ it already does. The same proof works for both sequences.

For every fixed $H>30$ divisible by a prime above 3 and prime to 5, Bilu–Hanrot–Voutier supplies an odd primitive prime $r$ at $H$. Its rank divides $r\pm1$, so $r$ is prime to $2m$ and exceeds 5. Within primes $q\equiv1\bmod 2m$, **one quarter** meet the two other conditions by CRT and the prime number theorem in progressions. With $h$ distinct primitive primes available and needing a nonresidue at just one, the fraction becomes $(1-2^{-h})/2$. The prime classes can depend on the coefficients. The conclusion holds simultaneously for all exponents. Only this supply and density corollary uses external results here.

## The two tests

Start with a squarefree index $n=mq>12$, $m>1$, $q$ prime. For the return test take an odd prime $\ell$ with $q>\ell+1$. Suppose $m$ has odd prime divisors $p_-,p_+$ satisfying
$$
 p_-\equiv\pm1\bmod(\ell-1),\qquad
 p_+\equiv\pm1\bmod(\ell+1).
$$
The choices and signs may differ. Write $q^\circ=q$ if $q\equiv1\bmod3$ and $q^\circ=-q$ otherwise.

1. If $q$ has rank $m$ away from $\Delta$, a failure forces $q^\circ$ to be a square modulo $\ell$. This is [coveredReturn](NeighborReturn.lean). No restriction on $q$ modulo either neighbor of $\ell$ is needed.
2. Suppose $q\equiv1\bmod 2m$. If $q$ is not a return and $r$ is a prime of rank $m$, a failure forces $q$ to be a square modulo $r$. See [exactTransport](ExactRoute.lean) for the more general identity at any residue.

Thus the two nonsquare tests together force a witness, by [bothCases](BothCases.lean). At $\ell=5$ every prime $p\ge5$ supplies both congruences. Either sign of $q$ is a nonsquare when $q\equiv2,3\bmod5$.

### Why pairing works

Use the [exact reduction](squarefree-frontier.md). With $V_j$ the sum of the $j$th powers of the characteristic roots, put
$$
 Y_q=\prod_{j\mid m} U_q(V_j,Q^j)=\prod_{j\mid m}U_{qj}/U_j .
$$
In the return case failure requires $q^\circ Y_q$ to be a square in the integers. In case 2 the largest prime is $q$ and there is no correction, so $Y_q$ must be a square. In both cases $Y_q\equiv1\bmod3$. This sign also follows from the argument below with $\ell=3$, since any odd $p\mid m$ qualifies at 2 and 4.

For case 1, work modulo $\ell$. Every factor of $Y_q$ is nonzero. For any sampled sequence, if its $q$th term vanished then the rank would be $q$ since $q$ is prime. The rank is $\ell$ at a repeated root, and divides $\ell-1$ or $\ell+1$ at distinct nonzero roots, by Frobenius. If one root is zero the other is a unit by coprimality. All possibilities exclude rank $q$. See [axisUnit](NeighborAxis.lean).

If $\ell$ divides $Q$, each factor is already a square since $q$ is odd. Otherwise choose $p$ from $p_-,p_+$ according to whether Frobenius fixes or exchanges the roots. For a repeated root either choice works. Thus
$$
 \ell\mid \Delta\,U_{p-1}U_{p+1}.
$$
This divisibility persists after sampling at any stride $w$. The sampled discriminant is $\Delta U_w^2$. If $U_w$ is a unit one can use $U_i\mid U_{wi}$ and cancel it. When $U_w$ vanishes the sampled discriminant already suffices.

In the sampled parameters $A=V_w,B=Q^w$, Cassini's identity gives
$$
 V_p(A,B)^2-A^2 B^{p-1}
 =(A^2-4B) U_{p-1}(A,B) U_{p+1}(A,B)\equiv0.
$$
The odd-term recurrence now gives
$$
 U_q(V_p(A,B),B^p)=U_q(A,B)\,(B^{p-1})^{(q-1)/2}\pmod\ell .
$$
The multiplier is a square. Pair $w$ with $wp$ among the divisors of $m$. Each pair has nonzero square product, so $Y_q$ is a nonzero square and $q^\circ$ must be square as claimed. See [PairLeaves](PairLeaves.lean) and [NeighborCover](NeighborCover.lean). This proof uses neither the real angle nor the arithmetic comparison in the older block argument. It extends the ideas of [testing both neighbors](../sieve/return-filter.md) and [grouping rank divisors](rank-divisors.md) by allowing **different** index primes on the two sides.

In case 2 let $C=U_{m+1}\bmod r$, a unit. The recurrence gives $U_{j+m}=CU_j$ modulo $r$. For $q=1+2km$ each proper divisor $j$ supplies a square $C^{2kj}$. At $m$ cancellation would be invalid. The integral quotient reduces to $q C^{q-1}$ by the repeated-root formula. Thus $Y_q$ is $q$ times a nonzero square modulo $r$. This proves case 2. The [exact rank note](exact-route.md) treats every residue of the moving prime and explains why this calculation alone cannot exclude a return.

### Transfer to all exponents

Write $H=bm$ where all prime divisors of $b$ divide the squarefree $m$. For $a\ge1$ take stride $t=bq^{a-1}$. The prime divisors of $t$ already divide $mq$, so [powerOdd](PowerDescent.lean) transfers witnesses in the sampled sequence at $mq$ to $Hq^a$. If a prime has rank $H$ in the original sequence, it does not divide $U_t$ and its new rank is exactly $m$, since $H\mid tj$ iff $m\mid j$. An unramified return stays unramified. This proves [neighborPowers](NeighborPowers.lean) for returns alone and [bothPowers](BothPowers.lean) with both tests.

For a return example requiring separate prime factors at the chosen modulus, take
$$
 (P,Q)=(334473,32587558472),\quad H=31\cdot73,\quad q=1357801,\quad \ell=17.
$$
The roots reduce to $1,334472$ of ratio order $H$. Here $8\mid Q$, $\Delta<0$, $q\equiv1\bmod24$, and $q$ is a nonsquare at 17. The factors 31 and 73 cover 16 and 18 respectively. Neither factor covers both and $q$ covers neither. This gives all $2263\cdot1357801^a$, starting at $3072703663$. The audit checks the rank using the original recurrence.

## Scope and next priorities

* [Counting returns](return-density.md) gives a **paper proof** that a restricted version of the local test certifies a proportion tending to one of candidate pairs $(q,H)$ ordered by $q$. It counts possible ranks dividing a neighbor of $q$. It says nothing about the proportion of indices for a particular sequence. A sparse set of uncovered pairs could still contain every exception.
* [Conjugate descent](conjugate-route.md) attacks prime indices and their powers where there is no second odd prime. A trace calculation replaces separate elliptic checks under explicit field hypotheses. The global descent needs review. [Multiplier six](TraceSix.lean) removes the last residue exception in the finite-center calculation.
* [Height gap](height-gap.md) excludes uncorrected squares at both extremes of coefficient size. Its ranges shrink with the index. It leaves comparable coefficients untreated.

**Priority for the next round.** Attack ordinary squares in the residue classes that pass every rank test. For instance when $q\equiv1\bmod 2m$ and $q$ is a square at all rank-$m$ primes, the exact-rank calculation is automatically consistent. A finite collection of quadratic congruences can leave entire progressions. The missing input must distinguish candidates in those progressions or bound them sharply. On the conjugate side, the shallow and infinite centers have a provably vanishing trace, so repeating the same pairing cannot address them.

**Research discipline.** For each proposed improvement record the previously unresolved case, whether the index and coefficients can grow without a preset bound, the remaining obstruction, and the independent check. Keep paper arguments, formal implications and experiments separate. Use isolated examples to test reductions. Count a new family only after checking overlap with the earlier results.

## Verification

[Lean reports](neighbor-checks.txt) · [Kernel replay](neighbor-kernel.txt) · [Audit](audit-neighbors.py) · [Output](audit-neighbors.txt)

Using the pinned [above-30 environment](effective-granville.md#verification) and the [squarefree build](squarefree-frontier.md#reproduction), let **squarefree** be the output directory of check-squarefree.sh.

~~~sh
sh check-neighbors.sh "$out" "$lucas" "$effective" "$construction" "$above" "$squarefree"
python3 -B audit-neighbors.py
python3 -B audit-exact-route.py
python3 -B audit-conjugate.py
python3 -B audit-height-gap.py
~~~

The local audit uses matrix powers of the recurrence. It checks 40,912 residue cases, including 964 with vanishing $Q$ and 964 with repeated roots, and separately checks 92 witness instances by stripping old primes. The latter uses the terms at maximal proper divisors, which suffice by the rank law. The [exact-rank audit](audit-exact-route.txt) uses every earlier term. The other two audits check [binary trace calculations](audit-conjugate.txt) and [integer gaps](audit-height-gap.txt). The 11 new Lean modules include the two witness proofs and their power extensions. The density, global descent and height proofs remain outside Lean.
