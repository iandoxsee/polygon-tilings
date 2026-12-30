# Nine times an arbitrary squarefree cofactor

**Proof draft with a finite check.** Use coprime nonzero $P,Q$, $Q=2\pmod4$, $P^2<4Q$, and the [witness convention](compression.md). Let $N=9M$ with $M>1$ squarefree and coprime to 6, and let $q$ be its largest prime. Both $N$ and $2N$ have a witness provided

* some prime dividing $M$ is $\pm1\pmod9$, and
* $q$ is neither $1$ nor $-1$ modulo $9M/q$.

For example $M=17\cdot23$ works. There is no upper bound on the number of primes. We actually only require in place of the second condition that the old prime have even valuation in the cyclotomic factor at the index being tested. The result does not address odd old-prime valuation.

![Divisors paired by a factor 17](nines.svg)

The idea is to use slopes $t+aM$ instead of small fixed slopes. At $t=1,2$ the real signs need only nine blocks and their halves. The arithmetic targets depend only on the parity of divisor counts modulo 36. A prime equal to $\pm1$ modulo 9 creates a symmetry incompatible with those tests.

## Sign equations

Suppose there is no witness. The [order argument](compression.md#arithmetic-inputs) excludes any odd valuation above the index under the second condition. Use the folded prefix $1\le x\le K<N/2$ with $(x,3M)=1$ from that proof, for either index. All sums below are modulo two. Put
$$
 S_v(x;r)=\lfloor rx/v\rfloor+\lfloor x/v\rfloor,\qquad
 H_v(y)=[2(y\bmod v)>v].
$$
Use the [projected reference calculation](squarefree-complete.md#independent-calculation-of-the-reference), including its repeated-prime rule. For odd $r$ prime to $v$ it gives

* At $v=N$, $\sum_x S_N(x;r)=\sum_{D\mid M}\sum_{m=3,9}H_{mD}(r^{-1})$.
* At $v=3M$ and $M$, $\sum_x S_v(x;r)=0$. The complementary factor shares a prime with the level or contains a square.
* At $v=9$, $\sum_x S_9(xM^{-1};r)=H_3(r^{-1})+H_9(r^{-1})$. Indeed we twist by $M^{-1}$ modulo 9 to undo the projected twist. Equivalently take the quotient of tests with multipliers $ur,u$ for an odd $u$ inverse to $M$ modulo 9.

Complementing signs is harmless. The relative degrees to $M,9$ are even, and levels $3M,N$ each have two distinct prime factors. By testing the six odd units modulo 18 the last equation forces the parity counts in opposite classes $x/M\equiv\pm1,\pm2,\pm4\pmod9$ to be $(0,1,1)$. Also $r=3M-2$ at $3M$ gives
$$
 \sum_x x=\sum_x\lfloor x/(3M)\rfloor+\sum_x [2(x\bmod 3M)<3M].
$$

## The small system

Write $K=kM+T$, $x=iM+y$, $0<y<M$, and $z=x/M\bmod9$ in $1,2,4,5,7,8$. Guess $0\le k\le4$, $\lfloor2T/M\rfloor$ (zero at $k=4$), and six bits $A_z$ counting the last block $i=k$ by $z$. For $t=1,2$ also record $j=\lfloor ty/M\rfloor$. Counts for every triple $(i,z,j)$ now follow. Indeed for $l=z-i$ the count of admissible $y$ with $y\le uM/t$, $0\le u\le t$, is
$$
 W_l(u)=\sum_{D\mid M}\#\{1\le w\le uD/t:w\equiv lD\pmod9\}
$$
by inclusion-exclusion with $y=(M/D)w$. At $u=t$ the endpoint $M$ cancels. Difference consecutive counts, replacing the upper count by $A_z$ for the piece containing $T$ in the last block and omitting later pieces. Each divisor summand depends only on $D\bmod 18t$, since adding $18t$ adds $2u$ terms.

For $r=t+aM$ odd, let $b=aM\bmod18$ run through all residues of parity opposite to $t$. The bit $\sum_x\lfloor rx/N\rfloor$ equals
$$
 \sum_x\left(\left\lfloor\frac{bz+ti+j}9\right\rfloor+[t=2] (x+z)\right).
$$
Indeed $ax-bz$ is a multiple of 9 of parity $[t=2] (x+z)$. Replace the sum of $x$ by the sum of $\lfloor i/3\rfloor$ and the preceding indicator, true when $i\equiv0\pmod3$ or $i\equiv1\pmod3$ with $j=0$ at $t=2$.

If $3\mid r$, the required bit is $\sum_x\lfloor i/3\rfloor$ for $9\nmid r$ and $\sum_x i$ otherwise, by the two lower equations at slopes $r/3$ and $r/9$ respectively. Otherwise use the top equation. To compute the inverse modulo $mD$, take $(1+cD)/t$ with $0\le c<mt$ given by
$$
 cD+1\equiv0\pmod t,\qquad cD(b+t)+b\equiv0\pmod m.
$$
This is the inverse by CRT, strictly below $mD$ since equality is not invertible. Its upper-half bit is $[2c\ge mt]$ with one correction when $D=1$ and $2c=mt-1$.

## Exhaustion

Run `python3 audit_nines.py`. Starting at $\{1\}$, take every possible nonempty sequence of updates $S\mapsto S\triangle pS$ on residues modulo 36, with $p$ any unit. Stop expanding a state once it has been visited. This covers all squarefree cofactors, with $S$ the residues of divisors counted oddly. Of 164 states, 73 pass the equations above. Projecting these to residues modulo 9, again cancelling pairs, gives precisely
$$
 1245,\quad1248,\quad1578,\quad17,\quad25,\quad28,\quad4578,\quad47
$$
where each digit denotes one residue. None is stable under negation. But a prime factor $1$ modulo 9 makes the projection empty, and a prime factor $-1$ makes it stable under negation by pairing divisors with and without that prime. This proves the stated exclusion. The eight surviving masks are necessary conditions only.

Draft prepared with substantial assistance from Astra 6.3. The finite check is Python, not Lean.

## How close can a surviving cutoff be to a third or sixth?

Even without the first condition of the theorem, failure under the second condition forces
$$
 |K/M-3/2|<1/4 \quad\text{or}\quad |K/M-3|<1/4.
$$
Apply the same calculation once more at $t=4$, using divisor counts modulo 72. In the real sum use $bz+4i+j$ and retain the parity correction $x+z$. Its indicator now uses $j<2$ when $i\equiv1\pmod3$. The inverse computation works unchanged since $4$ is prime to $3$. The final partial quarter is one of the two quarters refining the previous half. The script checks 4,309 states and returns only $5,6,11,12$ as possible values of $\lfloor4K/M\rfloor$. Equality at the outside boundaries is impossible because $M$ is odd. This locates the folded cutoff, without proving any limit on its distance from those centers independent of $M$.
