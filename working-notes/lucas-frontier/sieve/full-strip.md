# Recovering divisibility from a complete strip

**Proof draft for review.** Use the [two-prime reduction](comparable.md#1-two-consequences-of-a-missing-witness) with the smaller-prime hypothesis and $q\not\equiv\pm1\pmod p$. Fix $0<\epsilon<1$. For all sufficiently large $p$, any surviving nonempty short list
$$
             0<x<K=eLp<q,\quad p\nmid x
$$
with $L\ge1$, either ordinary ($e=1$) or restricted to odd $x$ ($e=2$), must satisfy
$$
                     H=\lfloor q/K\rfloor>p^{2-\epsilon}.
$$
Here $H$ denotes a ratio, not the midpoint in the reduction. This improves the [linear threshold](clipped.md) without bounding $q$. The claim excludes intervals. It leaves the shorter ones open. We use only that all multiplicative overlaps of the list, viewed in the units modulo $pq$ up to sign, are even.

![A complete strip detects a small change of length](full-strip.svg)

**Idea.** In a line equation $hx-gy=q$ we can vary $g$ while keeping the entire range $-K<y<K$ available. If the length is close to a multiple of a complete cycle, a nonzero error has size at least $p$. A modular inverse estimate detects that error even when $h$ is much larger than $p$. Exact divisibility then lets us return to the clipped line segments of the earlier argument.

We may assume $H\ge p/200$ by [the previous bound](clipped.md). Suppose $H\le p^{2-\epsilon}$.

## 1. Selecting one residue

Take coprime positive integers $h,g\le 2H$ with $p\nmid g$ and
$$
                 H<h+g\le(1+e)H.
$$
Require opposite parity when $e=2$. Both integers are smaller than $q$. As in [the clipped calculation](clipped.md#1-what-an-even-overlap-would-say), count solutions of
$$
 hx-gy=q,\qquad |x|,|y|<K
$$
requiring both odd for $e=2$. The number with $x=a\bmod p$ is even for every $a$ with $a\ne0$ and $ha\ne q$ modulo $p$. Indeed use the multiplier $h/g$ at $q$ and $(h-q/a)/g$ at $p$. Signed hits have $hx-gy=zq$ with $|z|<1+e$. The multiplier at $p$ excludes zero and the parity restriction for $e=2$ makes $z$ odd. Exactly one simultaneous sign gives $z=1$. This works also when $p\mid h$.

Before deleting the at most two excluded classes, any progression of solutions so obtained has consecutive $x$ spaced by $eg$, a unit modulo $p$. Its length must be within two of a multiple of $2p$ since any full $2p$ terms contribute two per class.

## 2. Complete strips

We show that
$$
               h\mid L\quad\text{for all }\quad
               5H/4\le h\le7H/4,                         \tag{1}
$$
requiring $h$ even if $e=2$. Vary $g$ in $1\le g\le H/10$ coprime to $h$ and to $p$. Then $h-g>q/K$ for large $p$, so $|y|<K$ implies $|x|<K$ automatically. The progression for $y$ is
$$
               gy\equiv c\pmod n,\qquad n=eh,\quad
               c=\begin{cases}-q & e=1,\\ h-q & e=2.\end{cases}
$$
Indeed when $e=2$ this makes $x$ odd and forces $y$ odd as well. Both $c$ and $g$ are units modulo $n$.

The count for $g=1$ is within one of $2K/n$. Hence for some nonnegative integer $b$,
$$
        R=K-npb,\qquad |R|\le3n/2.
$$
If nonzero, $|R|\ge p$. We will find $g$ and an integer $1\le u\le |R|/2$ such that
$$
           gu\equiv c\pmod n,\qquad \gcd(gu\cdot ((q+gu)/h),p)=1.     \tag{2}
$$

To see why this suffices, compare the progression in $|y|<K$ with the one in $|y|<npb$. The latter contributes even counts to all classes of $x$ since it has $2pb$ terms, the endpoints being nonunits modulo $n$. For positive $R$ the positive end changes at $y=npb+u$. For negative $R$ use $y=-npb+u$ at the negative end instead. In either case $y\equiv u\pmod{np}$ and $x\equiv(q+gu)/h\pmod p$ where the division is made in the integers, so both are units at $p$ by (2). After translating each changed end by $\mp npb$ the changes form one progression inside $[-|R|,|R|]$ (with the endpoints included only for deletion). The translation preserves $x$ modulo $p$. This holds also for $b=0$, when the comparison list is empty. There are at most four such terms, with distinct $x$ modulo $p$. Thus the indicated term changes a permitted count to odd, a contradiction.

### The inverse estimate

We justify (2). For intervals of integers $I,J$ of lengths at most $n$, the number of pairs with $g\in I,u\in J$ and $gu=c\bmod n$ equals
$$
             |I||J|\varphi(n)/n^2+O(n^{1/2+o(1)}).
$$
Here and below the $o(1)$ is uniform in the unit $c$. This follows from the classical Weil bound for Kloosterman sums in its arbitrary-modulus form (Iwaniec and Kowalski, *Analytic Number Theory*, Chapter 11):
$$
 |S(a,bc;n)|\le \tau(n)\sqrt{n\gcd(a,b,n)} .
$$
Indeed expand both intervals in additive characters modulo $n$. The zero frequency pair gives the main term. For a nonzero frequency of least magnitude $j$ the normalized coefficient has magnitude at most $1/j$ by geometric summation. Bound the square root of the gcd by the sum of $\sqrt d$ over its divisors. At frequencies divisible by $d$, the sum of absolute coefficients excluding zero is $O(\log(2n)/d)$ for each interval. Removing the zero pair leaves at least one such factor, giving the stated error since $\tau(n)=n^{o(1)}$.

Take $I=[1,H/10]$ and $J=[1,|R|/2]$ on the integers. The main term is $\gg |R|n^{-o(1)}$ and dominates the error since $|R|\ge p$ and $n\ll p^{2-\epsilon}$. At most $O((1+|R|/p)n^{o(1)})$ pairs are lost to the exclusions in (2):

* For $p\mid u$ use uniqueness of $g$ modulo $n$.
* Write $gu=th-q$. The possible $t$ occupy an interval of length $O(|R|)$ even if $q$ is enormous. Exclude $p\mid t$. If $p\mid g$, then $p\nmid h$ by coprimality and $th=q\bmod p$, costing at most one more residue. Each fixed $t$ gives at most $n^{o(1)}$ factorizations since $1\le th-q\le n^2$.

This proves (2), so $R=0$ and (1) follows.

## 3. A small remainder of the prime

Let $w$ be the even member of $H,H+1$. We have $w\mid 2L$. For $e=1$, use $h=3w/2$ in (1). For $e=2$, use $h=2w$ by the same proof as (1) since $h-g>q/K$, $h+g\le3H$ and $h<q$ (the preliminary bound $h\le 2H$ can here be increased to $2H+2$). Also $L$ is even by (1).

For $|h-g|\le H$ the solutions in §1 are clipped. Put $i=K-x,j=K+y$. The equation becomes $hi+gj=(h+g)K-q$ with $i,j>0$, the upper bounds $2K$ automatic. Thus the count differs by at most one from $((h+g)K-q)/(egh)$ as in [the earlier argument](clipped.md). For some integer $b$,
$$
             |(h+g)K-q-2peghb|\le 3egh.                 \tag{3}
$$
Take $h=w,g=1$, and write
$$
          q=pA+\delta,\qquad A=(w+1)eL-2ewb.
$$
Then $A$ is even and $|\delta|\le3ew$. In fact $|\delta|\le(e+1)w$. Indeed $i$ ranges over positive integers below $2peb-\delta/w$, restricted to odd integers when $e=2$. Comparing with the threshold $2peb$ gives even counts in each nonzero class before the change. If $|\delta|>(e+1)w$, at least two distinct nonzero classes change once each since $|\delta|/w\le6$. Only one nonzero class could be excluded. This is impossible.

For any odd $g\le p/10000$ coprime to $w$, (1) gives $g\mid L$ by using a multiple of $2g$. With $h=w$, (3) shows
$$
              |(w+g)eL-A-2ewgb|\le(3ewg+|\delta|)/p<w.
$$
The expression is divisible by $w$, since $g$ is odd and $w\mid 2L$. Thus it vanishes and $g\mid A$.

## 4. Testing a prime divisor of the remainder

Since $\delta$ is odd and $q\not\equiv\pm1\bmod p$, take an odd prime $r\mid\delta$. If $r\mid w$ then $r\mid L,A$. If $r\le p/10000$ and $r\nmid w$, the last paragraph gives $r\mid A$. Either contradicts primality of $q$. Hence
$$
             p/10000<r\le(e+1)w.
$$
In particular $r\ne p$.

Choose $h=r$. We need a positive interval of choices for $g$ that lets us see a clipped line $hx-gy=zq$. The following ranges are open. Endpoints in the middle column are lengths in units of $H$. In the first row $g$ must be even for $e=2$ but can be taken odd for $e=1$.

| Range | $g/H$ | Required parity | Possible positive $z$ | Clipped $z$ used |
|---|---|---|---|---|
| $r\le H$ | $(1-r/(2H),1)$ | as above | 1 | 1 |
| $e=1$, $H<r\le1.25H$ | $(0.4,0.6)$ | odd | 1 | 1 |
| $e=1$, $r>1.25H$ | $(0.8,0.9)$ | odd | 1, 2 | 2 |
| $e=2$, $H<r\le2.4H$ | $(1.1,1.3)$ | odd | 2 | 2 |
| $e=2$, $r>2.4H$ | $(1.2,1.4)$ | even | 1, 3 | 3 |

Require $g$ coprime to $pr$. As in §1, now allowing these larger coefficients, the possible $z$ follow from $z<(h+g)K/q$ and for odd lists $z\equiv h-g\bmod2$. In the chosen column $|h-g|K<zq<(h+g)K$ for large $p$. Each line gives one progression of signed solutions of step $eg$ in $x$, including when $h,g$ are both odd and $z$ even, since half the solutions then have both coordinates odd.

For the multiplier at $p$ from §1 the selected class on each line is $x/z=a\bmod p$. Hence the sum of the progression counts as functions of $a$ vanishes outside at most two classes. On a line the parity is a constant plus an interval with step $eg/z$ modulo $p$, whose length is the count modulo $p$. For two lines take the difference under translation by $3eg$. This changes the sum in at most four positions and the first line in at most six. Thus the last interval changes in at most ten positions under translation by $3z$ of its own steps. An interval of length between $3z$ and $p-3z$ would change at $6z>10$ positions. Thus the count is within nine of a multiple of $p$. The same bound follows directly for a single line. Counting the clipped progression as before gives
$$
        |(r+g)eL-zA-e r g b|\le(10erg+z|\delta|)/p
$$
for some integer $b$.

## 5. Enough choices

In each selected interval the length is $\gg r$, with $g\le2H$. We can find $\gg r p^{-1+\epsilon/4}$ integers $g$ there of the required parity with $g\mid A,L$. Take an odd $B$ in $[p^{1-\epsilon/2},2p^{1-\epsilon/2}]$ coprime to $wr$. Write $g=fBj$ with $f=1$ or 2 for the prescribed parity and $j$ coprime to $2Bwr$. Both $B,j$ are below $p/10000$ for sufficiently large $p$, and both therefore divide $A,L$ by §3. As both $A,L$ are even, $g$ divides them too. Such choices of $B$ exist, and for any one there are at least $(r/B)p^{-o(1)}$ choices of $j$. Indeed the interval lengths for the two choices are respectively $\gg B$ and $\gg r/B\gg p^{\epsilon/2}$, and inclusion-exclusion for coprimality with an integer $D=p^{O(1)}$ has main density $\varphi(D)/D=p^{-o(1)}$ and error at most $\tau(D)=p^{o(1)}$.

Divide the last inequality in §4 by $g$. Thus the integer $zA/g$ lies modulo $r$ within $O(r/p)$ of $eL$, since $|\delta|\le3w$ and $g\gg H$. But all the choices of $g$ lie in an interval shorter than $r$, hence are distinct modulo $r$. If $r\nmid A$, so are the residues of $zA/g$. Only $O(1+r/p)$ can fit, a contradiction. Therefore $r\mid A$ and $r\mid q$, impossible.

The [direct check](audit_full_strip.py) compares the strip calculation with actual multiplicative overlaps and verifies the illustration. This is a paper argument dependent on the cited inputs. No end-to-end Lean verification or claim of priority is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted in the proof and checks.
