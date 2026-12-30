# The two missing neighbours of twice a prime

**Proof draft for independent review.** Keep all assumptions of [the comparable-prime argument](comparable.md), except now take $q=2p+1$ or $2p-1$. Thus $p,q$ are primes, $p\ge5$, and we retain the signature condition at $p$ only. For coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$, we obtain the same conclusion at every $2^c p^a q^b$, $a,b\ge1$, $c\ge0$. A prime outside $P^2-4Q$ first divides the Lucas sequence $U$ there with odd valuation.

The coincidence $q\equiv\pm1\bmod p$ defeats the sum of squares argument at $p$. But now $1/p\equiv\pm2\bmod q$, so doubling aligns the two intervals at $q$ in a useful way.

![Doubling and complementing the two intervals at 23 leaves one position in the middle third.](twice-neighbors.svg)

## 1. Projections

Use the preliminary cases of [§1](comparable.md#1-two-consequences-of-a-missing-witness) there and suppose a witness missing in the remaining complex cases. The only possible odd old valuation is at $q$. For $c\le1$ it requires $8p\mid q\pm1$ by [the return congruence](return-turn.md#2-how-the-return-forces-a-symmetry), whose derivation precedes the signature condition at $q$ and applies since the odd part of the index repeats a prime. For $c\ge2$ the reduced order $2^c p^a$ would divide $q\pm1$. Both are impossible since $q+1<4p$.

Write $q=2p+1-2\delta$ with $\delta=0,1$. Put $H=(pq-1)/2$, $h=(q-1)/2$. By the [two projections](cubic-collision.md#1-two-projections-and-a-common-cutoff), using only the lower sine tests at $q$ and the smaller-prime condition at $p$, we have a common $0\le K\le H$. Set
$$
 K=Jq+r=Lp+t,\qquad 0\le r<q,\quad 0\le t<p,\qquad D=\min(r,q-1-r).
$$
At $p$ we get $t=J$ or $p-1-J$. At $q$ the sign vector on opposite pairs is, up to rescaling,
$$
 F(x)=f_D(x)+f_L(2x),
$$
where $f_j$ selects the first $j$ pairs. It is orthogonal modulo two to every translated sine signature. In particular the constant one is impossible by an odd-weight signature, and the [middle-third test](dyadic.md#the-interval-theorem) gives
$$
 \sum_x F(x) B(ux)=0,\qquad B(y)=[q/3<(y\bmod q)<2q/3] \tag{1}
$$
for every unit $u$. The two primes exceed 3, so reduction modulo 3 and 4 gives $q=12w-1$ for $\delta=0$, $q=12w+1$ for $\delta=1$. In either case $B$ has weight $2w$ on opposite pairs. Thus (1) holds also for the complement of $F$.

If $D$ or $L$ is $0$ or $h$, the other must be as well by the [dyadic prefix theorem](dyadic.md#the-interval-theorem), since every proper nonempty prefix has a nonconstant middle-third sum. Both then coincide since $F$ cannot be constant one. If $D=L$ then (1) makes the middle-third sum on this prefix invariant under halving the multiplier, again forcing $D=L=0$ or $h$. In the first case $K<p$ and $r=0$, giving $K=0$. In the second $r=h$, $L=h$ and $t\in\{J,p-1-J\}$. Since $K\le H$ and $H-hp=(p-1)/2<q$, there is only one possible $K$ with this residue modulo $q$, namely $H$.

For clarity, here are all possible remainders $r$ from reducing $Jq+r$ modulo $p$. Discard entries beyond the cutoff.

| $\delta$ | $t$ | Already treated | Remaining |
|---|---|---|---|
| 0 | $J$ | $0,p,2p$ | |
| 0 | $p-1-J$ | $2p-1-2J$ | $p-1-2J$ |
| 1 | $J$ | $2J$ | $p+2J$ |
| 1 | $p-1-J$ | $p-1$ | |

## 2. Three positions of the cutoff

In the remaining column $D=h-(2J+1)$, $L=2J+\delta$. Multiply the complement of $F$ by 2. The upper $2J+1$ positions become the odd numbers through $4J+1$ up to sign. Adding the prefix through $L$ leaves exactly
$$
   2,4,\ldots,2J \quad\text{and}\quad 2J+1+2\delta,2J+3+2\delta,\ldots,4J+1.
$$
Use these as lists modulo two, so that opposite representatives cancel.

* If $2J+1<q/3<4J+1$, use $u=1$. The evens are below the middle third. The selected odds start at $4w+1$ and end at $4J+1<2q/3$, giving $2J-2w+1$ hits, odd.
* If $4J+1<q/3$, let $m=J+1-\delta$ be the number of odds. We have $m>0$ since $\delta=1,J=0$ would give $D=h-1,L=1$ but **in this case the list is empty and $F$ is constant one**, already excluded. Let $d$ be the exact power of two dividing $m$. Test at $u=1/(2d)$ modulo $q$. For $j<q/3$, $B(uj)$ equals the middle-third bit of $zj\bmod 2d$ for odd $z$ with $1+zq\equiv0\bmod 2d$, by [the lower-third calculation](dyadic.md#lower-third). If $d=1$ just the odds contribute, giving odd parity. If $d>1$, each block of $d$ consecutive odd terms contributes even weight by reflection modulo $2d$. The evens $2j$ give the middle-third bit of $zj\bmod d$, of odd weight per period by the unique selected fixed point $d/2$. Here $J=m$ or $m-1$ and $j=m$ contributes zero. The number of periods is odd.
* If $2J+1>q/3$, multiply the complement of $F$ by **four** instead. This gives $4,8,\ldots,4D$ and the odds through $2(h-L)-1$. Test at $u=1/2$. Since $D<q/6$, each $4j$ maps below $q/3$. Since $J\ge2w$, $h-L\le2w-1$ and every listed odd $y$ maps to $(q+y)/2$ in the middle third. There are $h-L$ such odds, an odd number.

All cases contradict (1). The endpoints $K=0,H$ now finish exactly as in [the comparable-prime proof](comparable.md#2-three-multipliers), which uses no further restriction on $q$ at this step.

[Finite checks](audit_twice_neighbors.py) test the sign statement directly for 68 prime pairs with $p\le1000$. All 54,692 interior cutoffs passing the smaller-prime projection fail the larger-prime tests. The proof depends on linked drafts and has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
