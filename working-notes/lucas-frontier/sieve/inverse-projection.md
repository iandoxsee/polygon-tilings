# Recovering the smaller prime from the large-prime test

**Computer-assisted proof draft.** Let $p<q$ be odd primes and $pq>15$. We ask whether the [inverse target](spacing.md#5-when-the-sieve-leaves-no-cells) at $pq$ can match any prefix. This is a question about the binary test. The corresponding [Lucas witness result](transport.md) has an earlier proof.

Once $q$ is fixed there is one linear system independent of $p$. The answer has to be a sum of two intervals. One of their directions is $1/p$. The main observation is that **a single solution modulo constants cannot accommodate two different smaller primes**. We also give a way to rule out every smaller prime at once, without enumerating pairs of endpoints.

For the numerical and algebraic criteria below, $h=(q-1)/2$, $W(x)=|x|_q\bmod2$, where $|x|_q$ denotes the magnitude of the least absolute residue. Take any primitive root $g$ modulo $q$. Over the binary field define
$$
 H=1+T+\cdots+T^{h-1},\qquad
 W=\sum_{i=0}^{h-1}W(g^i)T^i,\qquad G=\gcd(W,H),\qquad \delta=\deg G.
$$
Use $W^*$ for the polynomial obtained by reversing indices $i\mapsto-i\bmod h$. Let $t$ be the least positive integer with $(1+T)G\mid 1+T^t$, which exists since $t=h$ works.

* If $G\nmid W^*$ then no smaller prime works.
* Always, **at most $2^\delta$ smaller primes** can work. This bound can be vacuous.
* **At most one** works if $\delta=0$, or $(q-1)/t\ge512$. The same holds for sufficiently large $q$ if $\delta+1<c\sqrt q$ for an absolute $c>0$.
* The [affine test](#5-a-certificate-without-guessing-the-endpoints) can prove that none work even when these bounds are weak.

These are sufficient tests. A prime left over by an upper bound need not supply a matching prefix. We have no uniform estimate for $\delta$.

![The two possible interval scales are incompatible.](inverse-projection.svg)

## 1. A linear system depending only on q

At $q\le312$ use the [small check](short-directions.md#3-exact-comparison). Henceforth $q>312$. Put $f_X(y)=[|y|_q\le X]$ for $0\le X\le h$, including the origin. By [the projection](short-directions.md#1-one-projection-and-a-change-of-scale), a matching prefix requires two lengths $X,Z$ such that
$$
      Y(x)=f_X(px)+f_Z(x),\qquad
      \sum_{x=1}^h Y(x)W(ax)=W(1/a)+\text{constant},\qquad a\ne0\bmod q. \tag{1}
$$
Indeed in that calculation choose the test multiplier $b=a/p$, moving $p$ off the inverse term. Allow $X,Z$ to vary independently. Here $Y(0)=0$.

Encode $Y$ on the nonzero opposite pairs by the polynomial $\sum_{i=0}^{h-1}Y(g^{-i})T^i$. Multiplication by $W$ modulo $T^h-1$ has coefficient at $i$ equal to the left sum in (1) for $a=g^i$. Quotienting by constant vectors therefore gives
$$
                         WY=W^*\pmod H.              \tag{2}
$$
This has no solution unless $G\mid W^*$. Otherwise the number of solutions modulo $H$ is exactly $2^\delta$, by polynomial division. Each solution identifies vectors differing by a constant on the nonzero pairs.

We need two preliminary exclusions. By [short directions](short-directions.md), each of $p$ and $1/p$ has absolute residue greater than four, with $|p|_q>8$ and $|2p|_q>8$. Indeed $p\equiv\pm1$ is impossible, and every other excluded congruence is on the short list there. Also
$$
                      |2X+1|_q>8.                   \tag{3}
$$
Here is the small calculation for (3). If $X\le3$ the contribution with unknown direction in (1) has the form $\sum_{i\in I}W(a i z)$ for $I=\{1,\ldots,X\}$ and some $0<z\le h$. If $h-X\le4$ complement this interval, which only changes the constant, and double the positions to get the first $h-X$ positive odds, absorbing a factor of two in the unknown $z$.

Use the 45 fractions $a/b$ from the [transport calculation](short-directions.md#2-how-one-calculation-covers-arbitrarily-large-primes) at $L=60$. For each reduced $q\bmod4L$ store all possible step-one prefix words with the inverse term added. For the other word put $m=\operatorname{lcm}(I)$ if $I$ is nonempty, $j=z\bmod 2L$ and $s=\lfloor 2Lmz/q\rfloor$. For each $i\in I$ the bit at $a/b$ is
$$
 \left\lfloor \frac{2ikj+b+\lfloor sia/(mL)\rfloor}{2b}\right\rfloor\pmod2,
              \qquad k=-a/q\bmod 2b .
$$
This is the same even-lift calculation, using $ia\mid mL$. Thus $0\le s<mL$ suffices, and only $s$ divisible by some $m/i$ need be visited since these floors cannot change elsewhere. Subtract the $1/1$ bit as before. The [end test](short-ends.cpp) finds no matching word in any of the seven lists, including the empty one. This proves (3).

## 2. Why only a doubling could be ambiguous

For a binary function on the additive circle write $\Delta_u F(x)=F(x+u)+F(x)$ and let $\operatorname{wt}$ count the ones. A single interval has two ends, so a difference in its own step has weight at most two.

Suppose (1) gives the same solution of (2) at $p$ and $p'$ with lengths $X,Z$ and $X',Z'$. The two words agree up to a constant away from zero. Apply $\Delta_1\Delta_{1/p'}$ to their equality. Apart from the first interval, each of the three other intervals contributes at most four positions. A possible error at zero after absorbing the constant contributes at most four more. In the coordinate $y=px$ this gives
$$
                  \operatorname{wt}(\Delta_p\Delta_{p/p'} f_X)\le16. \tag{4}
$$

Sort $|2X+1|_q,|p|_q,|p/p'|_q$ as $a\le b\le c$. The exact weight in (4) is
$$
             4a-2(a+b-c)_+-2(a+b+c-q)_+ .           \tag{5}
$$
To see the symmetry in the three arguments, represent an interval of length $l$ by $1+T+\cdots+T^{l-1}$ up to translation in the additive circle algebra. Multiplying by the two difference factors gives the polynomial $(1+T^l)(1+T^u)(1+T^v)/(1+T)$, with division before reduction. One can complement the interval or reverse either step without changing the weight. Hence use length $a$ and steps $b,c$. The four copies begin at $0,b,c,b+c$ and the only overlaps are between the two middle copies and between the first and the wrapping last copy. This proves (5).

If the second overlap vanishes the weight is at least $2a$. Otherwise both overlaps occur and it equals $2(q-2b)$. By (3) and the short-direction exclusions, $p/p'$ must therefore be one of
$$
        1,2,3,4,5,6,7,8,\quad 1/2,3/2,5/2,7/2
$$
up to sign. Indeed in the second case $b,c\ge(q-8)/2$ and $|p|_q$ cannot be that large. Interchange $p,p'$. Since $q>312$, only $1,2,1/2$ have inverses in the list up to sign, by cross multiplication. The first forces equality since both primes are odd. Assume henceforth $p'\equiv\pm2p$. Then $|p/p'|_q=h$, so (4) is in the second case, forcing $|2X+1|_q\ge(q-8)/2$. In particular $\min(X,h-X)>10$.

## 3. The doubling cannot occur

In the variable $y=px$ the equality becomes, up to a constant off zero,
$$
 S(y)=f_X(y)+f_{X'}(2y)=B(y/p),\qquad B(x)=f_Z(x)+f_{Z'}(x).
$$
On $1\le y\le h$, the second term of $S$ occupies the first $\lfloor X'/2\rfloor$ and last $\lceil X'/2\rceil$ positions. Its values on opposite ends under $y\mapsto h+1-y$ therefore agree except in at most one pair. The first term disagrees on $\min(X,h-X)$ pairs. Thus the weight of $S$ on these positions and its complementary weight both exceed eight.

Yet $\operatorname{wt}(\Delta_1 S)\le 2+4=6$ on the full circle. Allowing the possible discrepancy at zero gives $\operatorname{wt}(\Delta_d B)\le8$ with $d=|1/p|_q$. Put $l=|Z-Z'|$ and $c=|Z+Z'+1|_q$. Since scaling permutes opposite pairs, $l$ and $h-l$ both exceed eight. The two arcs of $B$ have length $l$ and center distance $c\ge l$. Counting the two same-arc and two cross-arc overlaps shows
$$
 \tfrac12\operatorname{wt}(\Delta_d B)=2\min(l,d)
   -(l-|d-c|)_+-(l-|d+c|_q)_+ .
$$
Each subtracted term is at most $\min(l,d)$. As this minimum exceeds four, both must be positive for the displayed weight bound. Thus $d+c>q/2$, since otherwise $|d+c|_q\ge l$. Substitution gives $q-2l$ if $d\le l$, or $q-2\min(d,c)$ otherwise. The first exceeds four. The second being at most four would give $|2/p|_q\le4$, excluded by short directions ($pv\equiv\pm2$ for some $1\le v\le4$). This contradiction proves that each solution modulo constants admits at most one prime.

## 4. When there is at most one candidate altogether

The difference $F$ of two putative words from (1) is a sum of at most four intervals, and every multiplicative translate of $F$ solves the homogeneous version of (2). Hence their rank on nonzero residues is at most $\delta+1$. If this is less than $c\sqrt q$ for sufficiently large $q$, the [rank bound for intervals](rank-cover.md) forces $F$ constant off zero.

For an explicit alternative, (2) gives $H/G\mid F$ in the polynomial encoding. Since $(1+T)G\mid1+T^t$, multiplication by $T^t$ fixes $F$ modulo $T^h-1$. Thus the multiplicative symmetry group has size at least $(q-1)/t$, including both signs. Apply the [sparse array lemma](sparse-steps.md#1-a-sparse-array-lemma) with the additive difference operator $\Delta_1\Delta_{1/p}\Delta_{1/p'}$. It has at most eight terms. The result on $F$ has weight at most $4\cdot 2\cdot 4=32$, since each interval has its own step among the three differences. Thus $(q-1)/t\ge512$ suffices for constancy off zero by that lemma. In either case §§2–3 now apply.

## 5. A certificate without guessing the endpoints

The [affine verifier](projection.py) excludes every pair with $313\le q\le15001$ using only (1). Of the 1,690 primes in this range, 106 fail the gcd divisibility test and the remaining 1,584 fail the sparse test below. Together with the smaller direct check, the bound is on **the larger prime**, in contrast with the [original computation](spacing.md#5-when-the-sieve-leaves-no-cells) bounded by the product. This finite conclusion does not use a rank hypothesis.

Use Bézout to obtain $S$ with $SW\equiv G\pmod H$. If $G\mid W^*$, one solution of (2) is $Y_0=S(W^*/G)\bmod H$. Add binary multiples of
$$
        H,\qquad T^i(H/G)\quad (0\le i<\delta)
$$
to obtain all solutions including the choice of constant. Each coordinate $Y(x)$ is now an affine linear form, setting $Y(0)=0$.

Any prefix word in (1) has $\operatorname{wt}(\Delta_1\Delta_d Y)\le8$ at $d=|1/p|_q$ since each interval contributes at most four. For every $1\le d\le h$ scan the resulting affine forms by row elimination, storing the constant as the low bit. Whenever a row reduces to the constant one, some form in the current block is nonzero at every choice of parameters. Start a fresh block. Nine disjoint blocks certify impossibility. Reversing either difference just translates the support.

Run these commands in the directory containing [short-directions.cpp](short-directions.cpp), with SymPy installed.

~~~sh
g++ -O3 -std=c++17 -fopenmp short-ends.cpp -o ends
./ends
python3 projection.py
~~~

The [affine output](projection.txt) distinguishes a failed certificate from a proof of exclusion. The verifier is also a sufficient test at any additional fixed prime. The general deductions are on paper. The programs have not been formally verified. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, calculations and exposition.
