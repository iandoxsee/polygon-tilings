# One height for every divisor

**Reduction for review.** Work in the [squarefree setting](sqfree.md) with $N=hq$ odd, $h>1$ odd squarefree and $q$ the largest prime. A missing witness at $N$ or $2N$ forces $q=ch+e$ with $e=\pm1$ and $c\equiv2\pmod4$. Let $k<N/2$ be the common nonnegative integral cutoff of the [projection to $q$](shifts.md#1-project-to-a-single-prime). Write $X=k/(hq)$.

Take a positive even $L$ divisible by 4 and $q>2L$. The tests below use $-1$ and reduced fractions $a/b$ with $ab\mid L$. For the reference bit and Legendre bit to depend only on $q\bmod 2L$, use quadratic reciprocity as in [the two-prime calculation](transport.md). The result here concerns the real contribution.

**Claim.** Put $R=2L$. For all these tests simultaneously the real contribution depends only on the sign $e$, a single height
$$
 U=\lfloor L(q-e)X\rfloor\pmod{LR}
$$
and the multiset taken modulo two of the following records, one per divisor $d\mid h$:
$$
 \left(d\bmod R,\quad t=ch/d\bmod R,\quad
 x=\lfloor LdX\rfloor\bmod LR,\quad
 J=\lfloor qdX\rfloor\bmod R\right).
$$
In particular at $h=mp$ with both primes variable, the four records use a single height. The number of different possible records is bounded in terms of $L$ alone for any number of factors.

The [limitation theorem](variable-obstruction.md) uses this reduction to show that the fixed tests can all succeed at one cutoff as the number of factors grows.

**Why the height is shared.** Expand the condition $(j,h)=1$ by inclusion–exclusion modulo two. The term for $d$ keeps multiples of $h/d$ through $k$. After division by $h/d$ its step is $d^{-1}\equiv-et\pmod q$, which we can replace by $t$ because simultaneous sign reversal of both floors changes no difference. Its endpoint is $J=\lfloor qdX\rfloor$, here and below using unreduced letters until reducing them explicitly. Positions at multiples of $q$ contribute zero to the difference. The key is to use the **real endpoint** $qdX$ without folding. It includes exactly the same positions. Hence the heights that may be counted through that endpoint are
$$
 1\le i\le I=\lfloor atdX\rfloor=\lfloor aU/L\rfloor.
$$
If the last heights are not reached at position $J$, the correction below removes them automatically.

## A direct formula

For the fraction $a/b$, write $K=(b-ta)q^{-1}\bmod 2b$. The odd representative $(ta+Kq)/b$ gives floors $\lfloor(Kj+atj/q)/b\rfloor$. The real bit for the fraction is this sum plus the same calculation for $a=b=1$, modulo two. Let
$$
 H_v(u)=\sum_{i=1}^u\ \sum_{\substack{0\le y<b\\ Ky+i\equiv0\bmod b}}
 \left(\left\lfloor\frac{id-ay+v}{ab}\right\rfloor+[y>0]\right).
$$
The requested sum of floors modulo two is
$$
 \sum_{j=1}^J\left\lfloor\frac{Kj+I}b\right\rfloor
 + H_{eW-\delta}(I)+\sum_{w=1}^W D_w,
 \qquad W=\lfloor ax/L\rfloor,\quad\delta=[e=-1],
$$
where
$$
 D_w=\#\{z\in\mathbb Z:\delta\le z<tw/b,\quad bdz\equiv qw\pmod a\}.
$$
The $-1$ test contributes $J-\lfloor x/L\rfloor$ modulo two, deleting multiples of $q$.

To verify the formula, first hold the height at $I$ in every floor. At height $i$ one must subtract the number of positions in the eligible classes $y$ with $j<iq/(at)$. This count uses precisely the summand in $H$ with $v=\lfloor(ei-1)/t\rfloor$, by $q=td+e$. The strict bound is essential even when $q\mid j$. The count includes no $j>J$ since $iq/(at)\le qdX$. At each multiple $tw$ the frozen value changes from $e(w-1)-\delta$ to $ew-\delta$, just after that multiple for $e=1$ and at it for $e=-1$. There are $W=\lfloor I/t\rfloor$ multiples. Correcting each change therefore costs
$$
 H_{e(w-1)-\delta}(tw-\delta)+H_{ew-\delta}(tw-\delta)\pmod2.
$$
A pair of floors here differs in parity exactly when $id-ay+ew\equiv0\bmod ab$. This requires $a\mid id+ew$ and then fixes $y=(id+ew)/a\bmod b$. Multiplying $Ky+i\equiv0\bmod b$ by $q$ now gives $e(i-tw)\equiv0\bmod b$. Write $i=tw-bz$. Then $1\le i\le tw-\delta$ becomes $\delta\le z<tw/b$ and $a\mid id+ew$ becomes $bdz\equiv qw\bmod a$. This proves the formula without requiring $(a,d)=1$.

## Why only residues are required

The base sum has zero parity over $R$ positions by pairing at distance $L$. For fixed $v$ the increments of $H_v$ have period $2ab$ modulo two, with total $ab\bmod2$ per period. Indeed shifting $i$ by $ab$ adds $d$ to each eligible floor, and each $y$ gives $a$ pairs. Thus $H_v(I)$ depends on $v\bmod 2ab$ and $I\bmod R$, since $L/(ab)$ is even when $ab$ is odd. Both the base and this correction only need $U\bmod LR$, $J\bmod R$, $x\bmod LR$, $t,d\bmod R$ and $e$.

Replacing $w$ by $w+ab$ in $D_w$ preserves the congruence and adds $ta$ consecutive candidates. Each block of $a$ candidates has the same number of solutions, and $t$ is even. Thus $D_w$ has period $ab$ modulo two and its sum requires only $W\bmod 2ab$. Likewise replacing $t$ by $t+2ab$ adds $2aw$ candidates at a fixed $w$, preserving parity. This also explains the simple treatment of a zero residue of $t$. For $\delta=1$ and $t\equiv0\bmod R$, interpret the residue formula as the difference of two signed floors for the progression count, or take $t=R$ instead.

**Limits.** This is an exact compression for the indicated tests. For variable $h$ it remains to exclude the simultaneous record patterns that come from a genuine common cutoff. The number of possible multisets modulo two, though independent of $h$, is large. No complete exclusion or end-to-end Lean verification is claimed.

[Audit](variable.py) compares the formula with direct Euclidean floor sums at individual positions and simultaneously at every divisor of selected squarefree products. Run with Python 3.10+ and assertions enabled.

~~~sh
python3 -B variable.py | diff - variable.txt
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
