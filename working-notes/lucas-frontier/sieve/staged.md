# Counting from the other end

Here is a second calculation for the unbounded part $q>120$ of the [two-prime draft](transport.md), with a Lean proof of both prefix transfers used in the original calculation. The arithmetic reduction to [equation (1)](transport.md#1-the-only-shift-that-matters) and the small-prime check are shared.

![Numbers of classes remaining after each denominator stage](staged.svg)

## Count positions before each crossing

Keep $q=cp+e$, $e=\pm1$, $L=60$, $R=120$ and the tests of [§2](transport.md#2-a-finite-set-of-tests). For the translated prefix and fraction $a/b$ put
$$
 K=(b-ca)q^{-1}\bmod 2b,\quad U=\lfloor LcB/q\rfloor,\quad
 I=\lfloor aU/L\rfloor=\lfloor caB/q\rfloor.
$$
The original proof starts at height zero and adds the crossings already reached at position $j$. Instead start every position at height $I$. From
$$
 \sum_{j=1}^B\left\lfloor\frac{Kj+I}{b}\right\rfloor
$$
subtract the heights each position has yet to reach. For $1\le i\le I$ count positions $1\le j\le iq/(ca)$ with $Kj+i\equiv0\bmod b$. Equality at the endpoint is impossible by coprimality and $B<q$. Splitting by residue $y$ of $j$ gives the correction
$$
 G_v(i)=\sum_{\substack{0\le y<b\\Ky+i\equiv0\bmod b}}
 \left(\left\lfloor\frac{ip-ay+v}{ab}\right\rfloor+[y>0]\right),
 \qquad v=\lfloor ei/c\rfloor.
$$
For fixed $v$ this repeats in parity after $2ab$ heights. **Its sum over that period can be odd.** Pair heights at distance $ab$. For each $y$ there are $a$ pairs and the floors change by $p$, odd. Thus prefixes are determined modulo $2ab$ when $ab$ is even and modulo $4ab$ otherwise. Both periods divide $R$.

Set $m=\lfloor LB/q\rfloor$, $k=\lfloor am/L\rfloor$, $v_w=w$ for $e=1$ and $v_w=-w-1$ for $e=-1$. Tabulate $H_w(t)=\sum_{i=1}^t G_{v_w}(i)$ over one period. At each change of perturbation replace the earlier segment by its correct sum. Modulo two the correction is
$$
 H_k(I)+\sum_{w=1}^k\big(H_{w-1}(t_w)+H_w(t_w)\big),
 \qquad t_w=wc-[e=1].
$$

For the first prefix use step 1 and height $\lfloor aA/q\rfloor$. The sole eligible residue is $y=iq a^{-1}\bmod b$ and the early count is $\lfloor(\lfloor iq/a\rfloor-y)/b\rfloor+[y>0]$. This uses $q\bmod 2ab$. The translated calculation includes $1/1$ to subtract the unmodified step. The test $-1$ requires $A+B\equiv1+(q-1)/2\bmod2$.

## Keep only the data used so far

For denominators dividing $D=1,2,4,12,60$ in turn retain
$$
 \lfloor LA/q\rfloor,\quad m,\quad A,B\bmod\operatorname{lcm}(4,2D),
 \qquad U\bmod R\operatorname{lcm}(2,D).
$$
The fixed-height base has even sum over $\operatorname{lcm}(4,2b)$ positions by pairing at half that distance. Increasing $U$ by its indicated modulus shifts $I$ by $2a\operatorname{lcm}(2,D)$, a multiple of the required period even for odd $ab$. In particular the initial modulus of $U$ is 240. Using 120 here can change a bit.

The [program](staged.cpp) matches on all integer tests first, then tries every lift of every surviving record before testing new denominators. The [output](staged.txt) ends with zero matches. Independently, Euclidean floor summation checks the words on auxiliary prefixes for six records per class and all 10,956 records at $D=12$.

## What Lean verifies

In [ThresholdBands.lean](ThresholdBands.lean), **simultaneous** constructs one replacement for $B$ preserving the normalized floor sums for **all** positive $a,b$ with $ab\mid L$ and the two coprimality conditions, for every $K$. It works for any positive even $L$, either sign, and the stated size and congruence conditions. **first_prefix** gives the corresponding assertion for $A$. The proof interchanges positions and crossings, proves cancellation on each frozen interval, then realizes all endpoint data at once. [Axiom report](threshold-bands-lean.txt).

These formal statements concern the floor sums in §§3–4 of the original draft. Selecting the odd representatives, the number-theoretic reduction and both finite enumerations remain outside these statements.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra staged.cpp -o /tmp/staged
/tmp/staged | diff - staged.txt
cd ../../lean
lake env lean ../lucas-frontier/sieve/ThresholdBands.lean | diff - ../lucas-frontier/sieve/threshold-bands-lean.txt
~~~

Draft for review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and checks.
