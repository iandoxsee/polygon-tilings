# Six offsets from the quarter point

This is an auxiliary lemma for [the eight-step sine test](quarter-neighbors.md). The only computation is over residue classes. The test arguments have small denominators, so one can count each interval on arithmetic progressions and prove a period for the answer.

## Statement

Suppose $p>20000$ is prime, $e=\pm1$, $q\equiv e\pmod p$, $q\equiv ez\pmod 8$ with $z\in\{3,7\}$, and
$$
 n=\lfloor 8K/q\rfloor=2p+\delta,\qquad
 \delta\in\{-4,-3,-2,1,2,3\},\qquad J=\lfloor n/8\rfloor.
$$
Write $[x]_p$ for the least nonnegative residue, evaluating fractions modulo $p$. Let $W(y)$ be identically zero or $[J<[y]_p<p-J]$. Put
$$
 C_s=[\lfloor sq/8\rfloor+(1-e)/2]_p,
 \qquad G_s(y)=[1\le[y+es/8+(1-e)/2]_p\le C_s].
$$
Then the following parity **cannot be constant** over $u\ne0,-e/8$ in $\mathbb F_p$:
$$
 \sum_{1\le a\le n,\ p\nmid a}
 \left(G_{a\bmod8}(ua)+W((u+e/8)a)\right).
$$
We make no claim here about $\delta=-1,0$.

## A finite set of rational arguments

Test $u=e m/(8d)$ where $1\le |m|,d\le13$, $(m,d)=1$, $m\ne-d$. These are admissible. Put $s=a\bmod8$, $r=zs\bmod8$, $L=8d$. For $s=4$ one has $C_s=0$. For $s=0$, the length is $(1-e)/2$ and the bit vanishes since $ua$ is nonzero modulo $p$. For the other six residues put $C=[(s-r)/8]_p\ne0$. Then $C_s=[eC]_p$. For $e=-1$, the bit with argument $1-x$ and length $p-C$ complements the bit with argument $x$ and length $C$. Thus up to a constant we may always count
$$
            1\le [(ma+ds)/L]_p\le C.
$$
We can include $p\mid a$ here as its contribution is independent of the test. Since $W$ is even and zero at zero, two periods cancel in its sum, leaving
$$
             \sum_{j=1}^{\max(\delta,-1-\delta)}
                     W(j(m+d)/L).
$$

## Why the test repeats

For the bounds just given, both normalized parities depend only on $p\bmod 16d|m|$ once $p>2048$ and $(p,16dm)=1$. This includes composite representatives. For the $W$ sum each residue equals $(j(m+d)+kp)/L$ with $k$ fixed modulo $L$ by the residue class of $p$. Take $0\le k<L$ unless $k=0$ would give a negative numerator, in which case take $k=L$. The constant term has absolute value at most 78. Comparing with $J$ and $p-J$ after multiplication by $L$ gives linear expressions with integer slopes and constant terms of magnitude below 300, whose signs are fixed.

For the first sum write $a=t+Li$, $1\le t<L$, with $s=t\bmod8\notin\{0,4\}$. Then $0\le i\le I=\lfloor(2p+\delta-t)/L\rfloor$. Choose fixed $0\le k<L$ and $0\le j<8$ so that
$$
 B=mt+ds+kp,\quad A=d(s-r+jp)
$$
are multiples of $L$. Here $A=LC$. We count integers $i$ in this range with
$$
             0<B+Lmi-hLp\le A
$$
for each integer $h$. Only $|h|\le6$ can contribute, since $|ma+ds|\le13(2p+3)+91$, $0\le k<L$ and $0<A<Lp$.

At both endpoints $i=0,I$, the middle expression and its difference from $A$ have integer slopes in $p$ with constant terms of absolute value below 2048. Indeed $LI=2p+\delta-t-\rho$ with $0\le\rho<L$ fixed, and $L\le104$. Thus the signs are fixed, including exact ties. If $m<0$, reverse via $i\mapsto I-i$ so the slope in $i$ is positive. Each count is the difference of the numbers of terms at most $A$ and at most zero. For either bound the count is zero, $I+1$, or one plus a floor with denominator $L|m|$ and numerator affine in $p$ with integer slope. The endpoint signs determine which rule applies. Increasing $p$ by $2L|m|$ changes each such count by an even number. This proves the period.

## Exhaustion

In [the check](audit_quarter_sieve.py), require each test with $d\cdot\lvert m\rvert$ dividing $M$ to agree with $(m,d)=(1,1)$. One representative above 2048 for each invertible residue modulo $16M$ suffices. The last column uses $0$ for the zero word and $1$ for the middle interval.

| $M$ | Surviving $p\bmod16M$ | Surviving $(z,\delta,W)$ |
|---|---|---|
| 24 | 13, 205 | $(3,-2,1),(7,1,0),(7,2,0)$ for each |
| 312 | none | none |

The second period is a multiple of the first. Only lifts of the six surviving cases need testing. The script evaluates the sums directly, without the progression counting formula. Together with the period proof this excludes all six offsets for every prime in the stated range.

Proof draft with a finite computation. No Lean verification is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and computation.
