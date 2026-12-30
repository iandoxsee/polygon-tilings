# A finite test for an unbounded returning prime

**Proof draft with a finite check.** Take the complex-root family of [the aligned slopes](aligned-slopes.md), with $Q\equiv2\pmod4$. At $n=8Mq$, with $q$ a prime larger than every prime factor of $M$, there is a witness for every
$$
 1<M\le88,\qquad M\text{ odd and squarefree}.
$$
Here $M$ is fixed and squarefree, while $q$ has no upper bound or congruence restriction. In particular the conclusion holds at $24q$ for **every** prime $q>3$. The first step uses only the exclusion of a signed square from [aligned slopes](aligned-slopes.md), including [the multiple of 24](twenty-four.md). The next step handles the returning prime. The first test alone is inconclusive at $M=7$.

![Two full periods can be removed](returning-blocks.svg)

Put $H=8M$. If a witness is missing, only $q$ can account for odd valuation in the cyclotomic factor. The preceding signed-square exclusion forces $q\equiv e\pmod H$ with $e=1$ or $-1$, by the order argument. From the [paired sign equation](compression.md#why-the-paired-equation-holds), take slopes
$$
 r=1+aq,\qquad 0\le a<H,\quad a\text{ even},\quad (1+ae,H)=1.
$$
There is a single $0\le K<Hq/2$ such that for each slope
$$
 \sum_{\substack{0\le x\le K\\ (x,H)=1}}
 \left(\lfloor rx/(Hq)\rfloor+\lfloor rx/H\rfloor+\lfloor x/H\rfloor\right)
 =
 \sum_{\substack{m\mid H\\4\mid m}}[2(r^{-1}\bmod mq)>mq]\pmod2.
$$
Indeed $m=H/w$ with $w$ running over all divisors of $2M$.

The right side depends only on $q\bmod H$. The inverse modulo $mq$ is $1+cq$ with $0\le c<m$ and $c\equiv-a(1+aq)^{-1}\pmod m$. Since $m$ is even and $q>1$, the upper-half bit is $[2c\ge m]$.

In the block $iq\le x<(i+1)q$ the left summand is, on units,
$$
 \lfloor(ax+i)/H\rfloor+\lfloor(1+aq)x/H\rfloor+\lfloor x/H\rfloor.
$$
The first term depends modulo two only on $x\bmod H$ because $a$ is even. The last two together are periodic modulo $H$, and unchanged modulo two if $q$ is replaced by $q+H$.

**Each complete period sums to zero.** The last two terms cancel by pairing opposite units. For the first term pair $z$ with $z+H/2$ among units, giving the bit $a/2$ in each pair. There are $\varphi(H)/2$ pairs, an even number. This proves the claim for the vector of all slopes at once.

Consequently each complete block contributes exactly the same vector as for $q_0=2H+e$. Both endpoints shift by multiples of $H$, and adding or removing whole periods does nothing. In the last partial block only the length modulo $H$ matters. Every such length is available for the representative $q_0>H$. Thus it suffices to check the displayed equality at this representative, **without** imposing primality on it. Any solution at a true prime would give a solution in the same block at the representative.

## Refining the blocks

At $M=7$ the first comparison leaves 16 cutoffs for each sign at its representative. Use the stronger congruence $q\equiv e\bmod 2H$ from [the first two paragraphs of the residue calculation](returning-eight.md#1-the-residue-calculation). Those paragraphs only use $q$ at odd valuation and do not need $3\nmid M$. Take both families $r=t+aq$ for $t=1,2$, $0\le a<H$, $r$ prime to $H$. These are also prime to $q$.

For $t=2$ the inverse modulo $mq$ is $(1+cq)/2$ with $c$ the least residue of $-a/r\bmod 2m$. This $c$ is odd. Indeed $r(1+cq)-2=q(a+cr)$ is divisible by $2mq$. The inverse is strictly below $mq$ and its bit is $[c\ge m]$. Thus the target depends only on $q\bmod 2H$.

For both tests divide the range into half blocks
$$
 \lceil iq/2\rceil\le x<\lceil(i+1)q/2\rceil,\quad 0\le i<H .
$$
In the top floor replace $tx/q$ by $i$ for $t=2$ or $\lfloor i/2\rfloor$ for $t=1$. The summand on the block is now periodic modulo $2H$ and depends only on $q\bmod 2H$. Translating by $H$ changes the top bit by $a\bmod2$ and preserves the combined lower bits. A whole period of length $2H$ therefore contributes $a\varphi(H)=0\bmod2$.

For fixed $q\bmod 4H$ the endpoints move by multiples of $2H$. Use representatives $8H+e$ and $10H+e$. Each half block there has at least $2H$ positions, so it realizes every partial length modulo the period. This proves the same implication to a finite system even with both families imposed simultaneously.

## Reproduction and scope

Run `python3 audit_returning_blocks.py` with assertions enabled. The [certificate](audit_returning_blocks.py) stores one bit per cutoff. For each slope, doubling the shift at every step computes all inclusive prefix sums modulo two. It keeps the cutoffs with the required parity and checks that none remain. The first comparison suffices except at 7, where both residue classes for each sign pass the exclusion with the refinement.

**Corollary.** Every $30<n=8m\le10^6$ with $m$ odd squarefree has a witness under the stated coefficient hypotheses. If $m$ is prime use the [one-prime result](binary-prime.md). Otherwise failure requires $q\ge16M-1$. For $M\ge89$ this gives $n\ge8\cdot89(16\cdot89-1)>10^6$. The smaller cofactors were just checked. Real roots are covered separately by [Granville, Theorem 3](https://arxiv.org/abs/1212.6306).

The finite check does not show that the same slopes suffice at all cofactors. This is a computer-assisted paper draft with no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and computation.

## The same finite reduction at any fixed cofactor

Here is the part that works beyond stride four. Let $H>2$ be odd or divisible by four, let $q\nmid H$ be a larger prime than all factors of $H$, and suppose $q\equiv\pm1\bmod H$. Use the paired equation at $Hq$ (also at $2Hq$ when $H$ is odd). The filter is $(x,H)=1$, and the right side uses $mq$ for $m=H/w$, $w\mid\operatorname{rad} H$, including $m=1$ if it arises.

Choose **any finite list** of slopes $r=t+aq$ with positive $t$, nonnegative $a$, retaining those odd and prime to $Hq$. Put $D$ equal to the least common multiple of 2 and all the $t$. For $q$ prime to $D$, the following is a sufficient test. In each allowed residue class modulo $2HD$ take a single integer $q_0>2HD$ in that class and test the paired equations at $q_0$. If no cutoff survives, every actual prime in that class is excluded from failure. No primality assumption on $q_0$ is needed.

* For each retained slope and each $m$, the inverse modulo $mq$ has form $(1+cq)/t$, $0\le c<tm$. Write $c=c_0+tu$ with $0\le c_0<t$ and $1+c_0q\equiv0\bmod t$. Then $a+rc_0\equiv0\bmod t$. Solve $(a+rc_0)/t+ru\equiv0\bmod m$ for $0\le u<m$. This gives the claimed inverse by multiplication. Hence $c$ depends only on $q\bmod tm$, and its upper-half bit is $[2c\ge tm]$ since $q>2$.
* Split at $\lceil iq/D\rceil$, $0\le i\le HD/2$. In block $i$ the top floor becomes $\lfloor(ax+\lfloor ti/D\rfloor)/H\rfloor$. The unit filter and all the signs for that block depend only on $x,q$ modulo $2H$. Every complete period has zero bit, since shifting the first half by $H$ changes the top by $a$, changes the lower pair by $r+1$ and $\varphi(H)$ is even.
* The block endpoints are now fixed modulo $2H$. All complete blocks agree in parity with those at $q_0$, and every partial length modulo $2H$ is available there. This gives the same block and a single common cutoff for every retained slope.

This lemma replaces an infinite search over one moving prime by finitely many necessary tests at each fixed cofactor. It does not ensure that any list of slopes suffices. In particular a surviving cutoff at the representative need not arise from any Lucas sequence.

[BlockSlope.lean](BlockSlope.lean) checks the upper floor decomposition, nested division (apply it with $D/t$ and $tx$) and the change of the combined summand after shifting by $H$. Run `bash verify_aligned_slopes.sh` for the three Lean files. The inverse formula, period summation, mapping between representatives and finite search are outside these Lean lemmas.
