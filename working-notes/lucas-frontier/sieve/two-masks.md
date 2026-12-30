# Two sign tests detect every proper prefix

**Proof draft for independent review.** Let $p\ge5$ be prime, $d=(p-1)/2$. Write $|x|_p$ for the magnitude of the least absolute residue of $x$. At each real embedding $j=1,\ldots,d$ of $\mathbb Q(\zeta_p)^+$, write
$$
 B_m(j)=|mj|_p\bmod2 .
$$
This is the negative-sign bit of $\eta_{m/2}=\zeta_p^{m/2}+\zeta_p^{-m/2}$, with subscripts taken modulo $p$. Indeed at $r=|mj|_p$ the value is $2(-1)^r\cos(\pi r/p)$. The trace is a unit since $1+\zeta_p^m$ is one for $p\nmid m$.

**Theorem.** Let $0<t<d$ and let $I$ be either $[1,t]$ or $[t+1,d]$ in the integers. With $D$ chosen below,
$$
  \sum_{j\in I}\big(B_{1/D}(j)+B_{3/D}(j)\big)=1\pmod2 .
$$

| Cutoff | Length to use | $D$ |
|---|---|---|
| $3t<p$ | $a=t+(t\bmod2)$ | largest power of two dividing $a$ |
| $3t>p$ | $s=d-t$ | twice the largest power of two dividing $s$ |

The two parities must differ. This detects a prefix up to complementation using the single unit $\eta_{1/(2D)}\eta_{3/(2D)}$ of positive norm. No assumption on the order of two, the unit signatures or the class number enters.

![The two masks at 23 with cutoffs in the two ranges](two-masks.svg)

## 1. Why inverse powers of two help

Replace an interval by its complement at will since the two multipliers permute the folded residues. Below one third, the entire prefix stays below $p$ even when tripled. Above one third, double the suffix and fold it to obtain the odd integers through $2s-1$. These too stay below $p$ when tripled.

For $M$ a power of two at least two, $0\le n<p$ and $c p\equiv1\bmod 2M$, we have
$$
 B_{1/M}(n)=\left\lfloor\frac{cn+M/2-1}{M}\right\rfloor\bmod2. \tag{1}
$$
Here the left hand side is extended to arbitrary indices by the same folding rule. Indeed $(n-pcn)/M$ is an even representative of $n/M$ modulo $p$. To reduce to the least absolute residue add the nearest integer to $(cn-n/p)/M$ times $p$. As $0\le n/p<1$, this integer is exactly the floor in (1), including $n=0$. Taking the absolute value preserves parity.

## 2. The lower cutoffs

Use $M=D$ in (1). If $t$ is odd include the harmless index zero. The resulting list consists of an odd number of consecutive blocks of length $D$. For odd $b$ and any integer $u$,
$$
 \sum_{j=u}^{u+D-1}\left\lfloor\frac{bj+D/2-1}{D}\right\rfloor
 =bu+(b-1)(D-1)/2+D/2-1,
$$
by subtracting the sum of the complete residue system. The change from $b=c$ to $b=3c$ is $2cu+c(D-1)$, always odd. Apply (1) to $j$ and $3j$ in every block. This proves the result. The same argument detects **every even-length interval** contained in $[1,\lfloor p/3\rfloor]$ by taking the largest power of two dividing its length.

## 3. The upper cutoffs

Use the suffix and write $L=D/2$, so $s/L$ is odd. Substituting $a=p-2j$ turns $B_{x/D}(j)$ into $B_{1/(4L)}(xa)$ for $x=1,3$ and $a=1,3,\ldots,2s-1$. By (1) this is
$$
 H(cx a),\qquad H(y)=\left[\ 2L < (y\bmod 8L)<6L\ \right],
$$
with $cp\equiv1\bmod8L$. We only apply $H$ to odd integers. Each block of $2L$ consecutive odd numbers gives even total for $H(ca)+H(3ca)$, since reflection $a\mapsto4L-a$ pairs the first half with the second in reverse order, complementing each individual bit. The combined bits repeat after the block, leaving the first $L$ odd numbers to test.

For any positive integer $L$ and $b$ coprime to $4L$,
$$
 \sum_{a=1,3,\ldots,2L-1}H(ba)\equiv (b^2-1)/8\pmod2 . \tag{2}
$$
To see this, write $ba=\pm r_a+4Lk_a$ with $1\le r_a<2L$. Here we need $b$ coprime to $4L$, automatic for our power of two $L$. The $r_a$ then permute the same odd representatives, and $H(ba)$ is the parity of $k_a$. Squaring and summing modulo $16L$ yields
$$
 (b^2-1)L(4L^2-1)/3\equiv 8L\sum_a k_a\bmod 16L.
$$
Multiply by three and divide by $8L$ to get (2). With $b=c,3c$ the two parities differ by $c^2$, which is odd. This completes the proof.

## 4. Implications for Lucas sequences

Fix nonzero coprime integers $P,Q$, suppose $X^2-PX+Q$ has distinct roots of nontorsion ratio, and write $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. A witness is a prime outside $P^2-4Q$ first dividing at the indicated index to odd order.

Suppose $p\ge17$ and **either $P$ is even or $4\mid Q$**. Use $s=1$ at $p$, $s=-1$ at $2p$,
$$
 z=s(P^2/Q-2),\quad D_i=P^2-2Q-sQ\eta_i=sQ(z-\eta_i).
$$
Then failure forces **all $D_i$ to have the same sign**, without any class-number condition. In particular
$$
 z< -2\cos(\pi/p)\quad\text{or}\quad z>2\cos(2\pi/p).
$$
This is a pointwise exclusion of the intervening angles even for nonreal roots. Equality is ruled out by nondegeneracy.

Indeed by [the norm argument](half.md#the-field-and-the-initial-test) all valuations of $D_1$ are even except possibly at the unique place over $p$. Multiply by $(2-\eta_1)^e$ for its parity $e$. This generator is totally positive and is minus a square modulo four since $2+\eta_1$ is square. The element $D_1$ itself is one modulo four for $4\mid Q$, and for even $P$ is $-Q(2+s\eta_1)$ modulo four, also a signed square. Thus a choice of overall sign makes the adjusted element a square modulo four. At the dyadic places it defines an unramified or split quadratic algebra. Pair with the test unit by quadratic Hilbert reciprocity. At odd finite places even valuation against a unit suffices. At two an unramified character vanishes on units. At infinity the resulting sum of sign products must therefore vanish. Yet a nonconstant sign gives exactly the prefix or suffix excluded above.

**Application to the shallow case.** If $4\parallel Q$, then for both real and nonreal roots, **odd ordinary class number of $K=\mathbb Q(\zeta_p)^+$ suffices** for a witness at both indices. Indeed $D_i/D_1$ has even valuations, is a square modulo four and is now totally positive. Its square root defines an everywhere unramified extension split at infinity. By the ordinary Hilbert class field theorem the ratio is square, contradicting the [unrestricted ratio obstruction](shallow.md). The full digit rank, joint rank and rank deficiency tests are unnecessary for this application.

For a fixed sequence with nonreal roots and either of the coefficient conditions above, let $\theta=\arccos(|P|/(2\sqrt Q))$ and $\lambda=\theta/\pi$ at $p$, $1/2-\theta/\pi$ at $2p$. Here $z=2\cos(2\pi\lambda)$. A witness follows whenever
$$
 p>\max\{1/\lambda,1/(1-2\lambda)\}.
$$
There is no class-number or rank condition in this last assertion. Since both $\sin\theta$ and $\cos\theta$ are at least $1/(2\sqrt Q)$, the simpler sufficient bound $p>2\pi\sqrt Q$ works for both indices. The bound depends on the recurrence. It does not establish a universal starting index.

## 5. Odd coefficients and moving the cutoff

The same tests work on **every nonempty interval** $[l+1,r]$ with $3r<p$. For even length §2 applies. For odd length, include the reflected indices $-l,\ldots,0$ in the prefix through $r$, cancelling the first $l$ entries modulo two. This represents the desired sum on $[-l,r]$, whose length $l+r+1$ is even. To justify the block calculation on negative indices, note that the combined floor parity for $c,3c$ in (1) is invariant under reflection. Indeed for $b=c,3c$ the floors at $j$ and $-j$ sum to zero unless $bj\equiv D/2\bmod D$, when they sum to $-1$. That exception is identical for both multipliers. Thus use the largest power of two dividing $l+r+1$.

Set $n=\lfloor p/3\rfloor$. Every interval $[n+1,t]$ with $p/3<t<4p/9$ is detected too.

* If the length is odd use $B_1+B_3$. On this interval $3j$ is closer to $p$ than to any other multiple of $p$, so each summand is one.
* If the length is even take $D$ the largest power of two dividing it and use $B_{3/D}+B_{9/D}$. Apply §2 to the progression $3j-p$ with step three. It is positive and its triple is below $p$. A complete block still gives a residue permutation. For a progression starting at $a$ of odd step $h$, the difference of the two floor sums on a block of length $D$ is $2ca+ch(D-1)$, odd.

Here are consequences for odd $P,Q$. Put $c=\pm1$ congruent to $sQ\bmod4$ and $n_c=\lfloor p/3\rfloor$ for $c=1$, $\lfloor p/6\rfloor$ for $c=-1$. Use $t$ for the number of $j$ with $\eta_j>z$. At failure the negative signs of
$$
 V_1=D_1/(1+c\eta_1)
$$
are, up to complement, the interval between cutoffs $t$ and $n_c$. The denominator is a unit. The same argument as §4 applies to $V_1$ since $D_1\equiv-(1+c\eta_1)\bmod4$. The exceptional prime adjustment is again totally positive. Consequently
$$
 \begin{array}{lll}
 c=1: & t<4p/9 &\Longrightarrow t=\lfloor p/3\rfloor,\\
 c=-1: & t<p/3 &\Longrightarrow t=\lfloor p/6\rfloor .
 \end{array}
$$
In particular $t=0,d$ are both excluded for either twist, the latter by the proper prefix theorem for $n_c$.

When the ordinary class number is odd, equality of cutoffs makes every $V_i/V_1$ square as in §4. Thus for $Q\equiv5,7\bmod8$, at the [minus-one center](paired.md) there is a witness throughout $t<4p/9$. At the [plus-one center](plus.md), in its stated residue classes, there is a witness throughout $t<p/3$. These applications require no condition on splitting at two or on digit rank. The bounds on $t$ are sufficient conditions.


See the [finite check](audit_two_masks.py) and [Lean scope](mask-lean.md). The proof above is elementary through §3. The Lucas applications rely on the prior norm and descent results and on classical reciprocity. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, testing and writing.
