# Pairing the two fields removes the large prime from the test

**Computer-assisted proof draft.** Let $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$, with coprime nonzero integers $P,Q$, $Q\equiv2\bmod4$ and $P^2<4Q$. A witness is a prime outside the discriminant dividing $U_n$ to odd order and dividing no earlier positive-index term.

**Proposed theorem.** Let $11\le h\le2999$ be odd and let $q$ be a prime congruent to $1$ or $-1$ modulo $h$. Then both $hq$ and $2hq$ have witnesses. The exponents inside $h$ are unrestricted subject to the displayed bound. There is no upper bound on $q$.

* For **odd squarefree** $h$ in this range and every prime $q>h$, [the discriminant argument](sqfree.md) handles the other residue classes.
* For **all odd** $73\le h\le2999$ and any odd prime $q\nmid h$, the earlier [two-prefix computation](descent.md) handles the other residue classes, conditional on its proof and computation.
* In particular this eliminates the entire surviving set of the [smaller-field test at 105](projcount.md). That test still has the stated positive pass density. The new equations use the larger field too.

![Twelve multipliers leave no possible cutoff at cofactor 105 for either residue class](bridge.svg)

**Idea.** Pick a multiplier congruent to 1 modulo $q$. The inverse appearing in the target is now easy to write down. On the real side a floor changes at multiples of $q$. Each such boundary has a prescribed residue modulo $h$ since $q\equiv\pm1$. The resulting calculation uses only $h$ and two small integers. In contrast to [the fixed-list obstruction](adaptive.md), the multiplier itself depends on $q$.

## 1. A criterion for arbitrary odd cofactors

For any odd $h>1$ write $q\equiv e\bmod h$, $e=\pm1$. Then $q\equiv e\bmod 2h$ and $q>h$. Let $u$ be any odd positive unit modulo $h$. For $0\le a\le(h-1)/2$ put
$$
 W_u(y,a)=\sum_{\substack{1\le j\le y\\(j,h)=1}}
 \left(\left\lfloor\frac{(u-1)j+a}{h}\right\rfloor+
 \left\lfloor\frac{uj}{h}\right\rfloor+
 \left\lfloor\frac jh\right\rfloor\right)\pmod2.
$$
Write $\mathcal V=\{h/w:w\mid\operatorname{rad}h\}$. For $v=1$ take the residue in the next formula to be zero. A missing witness forces one pair $a,y$, $0\le y<2h$, to satisfy for **every** $u$
$$
 W_u(y,a)+W_u(a,a)
 =\sum_{v\in\mathcal V}
 [2(e(u^{-1}-1)\bmod v)>v]. \tag{1}
$$
All equalities of signs are modulo two. The right side uses the inverse modulo $v$.

### The target

Take $N=hq$ and choose $t=e(u-1)\bmod 2h$ least nonnegative, so $t$ is even. Put $r=1+tq$. Then $r\equiv u\bmod2h$ and $r\equiv1\bmod q$. It is an odd unit modulo $N$. Under failure the [paired comparison](compression.md#why-the-paired-equation-holds), with $M=h$, gives one integer $0\le k<N/2$ with
$$
 \sum_{\substack{1\le j\le k\\(j,h)=1}}
 \left(\left\lfloor\frac{rj}{hq}\right\rfloor+
       \left\lfloor\frac{rj}h\right\rfloor+
       \left\lfloor\frac jh\right\rfloor\right)
 =\sum_{v\in\mathcal V}[2(r^{-1}\bmod vq)>vq]. \tag{2}
$$
The sign from the lower field is periodic modulo $h$. At $j=qi$ it cancels the first sign because $q\equiv\pm1\bmod h$ and $i<h/2$. Thus we may keep the multiples of $q$. This is where the two fields interact.

Modulo $vq$ the least inverse is $1+qz$ with $z=e(u^{-1}-1)\bmod v$, by reduction modulo both factors. Since $v$ is odd and $q>2$, the upper-half test is exactly $2z>v$. This proves the right side of (1).

### The cutoff

Set $a=\lfloor k/q\rfloor$. In the first floor of (2) use
$$
 \left\lfloor\frac{rj}{hq}\right\rfloor
 =\left\lfloor\frac{tj}{h}\right\rfloor+
 \sum_{i=1}^{a}[j\ge iq]\,[tj\equiv-i\bmod h].
$$
Temporarily count each crossing over all $j\le k$. This replaces the first floor by $\lfloor(tj+a)/h\rfloor$. Together with the last two floors its parity is the summand of $W_u$ evaluated at $ej$. For $e=-1$ the last two floors each change parity under negation at a unit, so the two changes cancel. This summand, extended by zero at nonunits, is periodic modulo $h$ and sums to zero over $2h$. Hence we get $W_u(y,a)$, with $y=k\bmod 2h$ for $e=1$, or $y=(-k-1)\bmod2h$ for $e=-1$. In the latter case sum the negative positions $-k,\ldots,-1$ and take their complement in a full period, using the zero at 0.

We have to remove the initial part of each crossing up to $iq$. The endpoint cannot contribute since $tj+i=ir$ there and $1\le i\le a<h$. The number of solutions in one period of length $h$ may be odd, so **reduce the endpoint modulo $2h$**. For $e=1$ this leaves $1,\ldots,i$. For $e=-1$ use the complement from $-i$ through $-1$, with the same harmless endpoint and the zero at 0. In either case the correction counts $j=e l$ with $1\le l\le i$, $(l,h)=1$, and $(u-1)l\equiv-i\bmod h$.

Sum first over $l$. At $i=l$ the congruence is impossible since $ul$ is a unit. Thus for each $l\le a$ the count is
$$
 \left\lfloor\frac{(u-1)l+a}{h}\right\rfloor-
 \left\lfloor\frac{ul}{h}\right\rfloor .
$$
This is exactly the summand of $W_u(a,a)$ modulo two because $l<h$. This proves (1).

## 2. Finite checks

[The C++ program](bridge.cpp) packs the first at most 64 nonidentity odd units in increasing order into a binary word. For each $a$ and $0\le j<h$ the first floor of the summand changes at most once as $a$ increases. The program schedules those changes, recomputes the prefix words and checks both $j$ and $j+h$ as endpoints. It compares the complete words for both signs of $e$. An equality would leave that cofactor unresolved. The [output](bridge.txt) has none in the stated range.

At $h=105$ the first twelve tests suffice for both signs. The final multiplier label is $u=53$. The [independent check](audit_bridge.py) uses the original two sine signs, omitting multiples of $q$, and adds the two reference sums before cancellation. It compares every cutoff at selected actual primes against (1) and also searches the reduced pairs directly. All [4,576,563 comparisons](audit_bridge.txt) agree, including small cofactors outside the theorem where the reduced test can be inconclusive.

For the [51-digit prime example](adaptive.md) the label $u=9$ alone rejects the specific cutoff that passed 80 tests in the largest-prime projection. The [direct calculation](bridge_example.py) evaluates (2) by Euclidean floor sums, giving [real bit 0 and target bit 1](bridge_example.txt). This check eliminates one proposed cutoff, without deciding that entire cofactor.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra bridge.cpp -o /tmp/lucas-bridge
/tmp/lucas-bridge | diff - bridge.txt
python3 -B audit_bridge.py | diff - audit_bridge.txt
python3 -B bridge_example.py | diff - bridge_example.txt
~~~

Run in this directory with Python 3.10 or later. Only the last script needs SymPy.

## 3. What remains

The comparison has no size restriction on $h$. The unproved statement is that (1) has no common pair for every odd $h\ge11$ in the two indicated classes. A solution of (1) would show a limitation of this criterion only. A proof of impossibility, together with the discriminant argument, would settle the large-cofactor odd squarefree case and its doubles in this coefficient family.

There is an immediate obstacle to the analogous choice at $N=hq^2$ when $q\equiv1\bmod h$. In the [paired equation](compression.md#1-the-sign-equations), $M=hq$. For $r=1+tq^2$ with $t$ even and $r$ a unit, each reference bit at $vq^2$ cancels its partner at $vq$. Indeed the inverse is $1+zq^i$ at both levels $i=1,2$, with $z=r^{-1}-1\bmod v$ and the same half test. Thus $k=0$ passes this entire family. This explains why the present argument cannot replace the [square-level sign analysis](inverse.md).

The arithmetic input comes from the linked comparison draft. The finite checks and this reduction await external review. The [Lean comparison](even-comparison.md) covers part of the arithmetic, and the present reduction and enumeration are not Lean-verified. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and checks. No priority claim is made.
