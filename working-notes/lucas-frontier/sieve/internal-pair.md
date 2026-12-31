# Two comparisons from a single missing prime

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively for the mathematics, formalization, tests and exposition. [Three implications in Lean](InternalPair.lean) cover algebraic steps. The arithmetic and interval argument below remain written mathematics. No novelty claim is made.

## What changes in the proof map?

In the [real-root proof](https://github.com/iandoxsee/lucas-primitive-divisors/blob/main/docs/signed-cutoffs.md), two factors have the same sign at every real embedding. This allows us to ignore the signs in a comparison of quadratic forms. For nonreal roots the signs can differ. The two factors still have **the same first binary digit after normalization**. Pairing each against the same factor and subtracting leaves only the sign of their product. A second pairing forces that sign to be constant. Only now do we need the argument for constant signs.

![The two halves give identical binary readings and leave a single interval of different signs.](internal-pair.svg)

## Statement

Take coprime integers $P,Q$ with $Q=4c$ for a nonzero odd integer $c$, and set $\Delta=P^2-4Q$. Let
$$
 W=\begin{cases}P^2& c>0,\\ \Delta& c<0,\end{cases}
 \qquad D=\text{squarefree part of }|cW|.
$$
Here the squarefree part keeps exactly the primes of odd valuation. Take **any odd $N\ge9$ with $D\mid N$**. Use $n=N$ if $c\equiv1\pmod4$, and $n=2N$ if $c\equiv3\pmod4$.

**Claim.** In $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-Q U_j$, a prime outside $\Delta$ first divides the sequence at positive index $n$ and occurs to odd order there. No bound on the number, sizes or exponents of the primes in $N$ is required. Since $|Q|>1$, the root ratio has nonintegral rational trace $P^2/Q-2$ and cannot be torsion.

* For $Q=4u^2$ with $u$ odd, **every odd $n\ge9$** is covered, even with nonreal roots. For $(P,Q)=(1,4)$, $U_9=-171=-3^2\cdot19$. The prime 3 already divides $U_3$ and 19 is new.
* For $Q=12u^2$ with $u$ odd, every $2N$ with odd $N\ge9$ divisible by 3 is covered.
* For $Q=-4$ the discriminant matters. At $P=1$ we have $D=17$. Omitting this condition would incorrectly include $n=18$, whose new part is $19^2$. The [Lean example](https://github.com/iandoxsee/lucas-primitive-divisors/blob/main/docs/signed-cutoffs.md) records this failure.

This leaves [Granville's §7 question](https://arxiv.org/abs/1212.6306) open. It does not cover the other index parity or remove the requirement that the radical occur in the field.

## 1. Put both halves in the original field

Let $s=1$ at $n=N$ and $s=-1$ at $n=2N$. Put $z=\exp(2\pi i/N)$, $K=\mathbb Q(z+z^{-1})$, $G=(\mathbb Z/N)^\times/\{\pm1\}$, and $\eta_j=z^j+z^{-j}$. The root $sz^2$ has order $n$. Put $\epsilon=s\,\mathrm{sign}(c)$ and
$$
 T=\sqrt{sc/W}\,(z+\epsilon z^{-1}),\quad A_\pm=1\pm 2T,\qquad
 B=P^2-2Q-sQ\eta_2=W A_+A_- .
$$
The last identity follows by squaring. Since $W\equiv1\pmod4$, the signed squarefree part of $scW$ is $1\bmod4$ and has absolute value $D$. The associated quadratic Gauss sum places the radical in $\mathbb Q(z)$. Its conjugation sign is $\epsilon$, so $T\in K$. By inverse pairing $N_{K/\mathbb Q}(B)$ is the final homogeneous cyclotomic factor $C_n$.

Suppose the claim fails. Let $q$ be the largest prime of $N$, $M=N/q^{v_q(N)}$. Take $J=G$ if $M>q+1$, and otherwise take the image in $G$ of inertia at $q$ (multipliers equal to 1 modulo $M$). For every $h\in J$ both $hA_\pm/A_\pm$ have even valuations at every odd place. Here are the details.

* Away from $W$ the factors are integral locally and cannot both vanish at an odd place since they sum to 2. Any rational prime $\ell$ dividing $C_n$ misses $Q$. The reduced value of $\eta_2$ is then fixed by $B=0$, so at most one prime of $K$ above $\ell$ divides $B$, with residue degree one, by $\mathcal O_K=\mathbb Z[\eta_2]$. Its valuation equals the rational norm valuation.
* The [order argument](twin-norm.md#1-a-criterion-independent-of-the-signs) gives reduced root-ratio order $n/\ell^{v_\ell(n)}$ dividing $\ell\pm1$. Away from the index the valuation must be even by failure. An odd prime dividing the index that occurs in $C_n$ must be $q$ and requires $M\le q+1$. Inertia fixes every prime above $q$ by abelianity, so quotients cancel its valuations.
* At odd primes over $W$, coprimality gives $\ell\nmid c$. The factor $z+\epsilon z^{-1}$ is a unit there except possibly in the minus case $N=\ell^a$, by the order of the reduced root. In that case it has valuation one in the full cyclotomic field, whereas $W$ has valuation at least $\varphi(N)>2$. Thus $T$ has negative valuation uniform above each such prime, as do both $A_\pm$. This also explains why rational denominators in the normalization cause no problem.

## 2. The unknown sign cancels

At two the field is unramified. For a local unit $u$ write $L(u)$ for the residue of $(u/v^2-1)/2$ after choosing $v$ with $v^2\equiv u\bmod2$. This is independent of the lift and additive on products. The local quadratic Hilbert symbol bit for two units is the residue-field trace of the product of their digits, by the [unramified dyadic formula](one-unit.md#2-the-forced-zero). Since the radical reduces to 1, both $A_\pm$ have digit $\eta_1$. Let $F,H$ be their negative-sign bits indexed by the embeddings, in the binary group ring on $G$. Star inverts indices. Set
$$
 R(j)=\operatorname{Tr}_{K/\mathbb Q}(\eta_1\eta_j)\bmod2,\qquad V=F+H.
$$
Pair the conjugate quotients of $A_+$ against one another, then replace the first input by the quotient of $A_-$. Odd-place symbols vanish, real bits give correlations, and the same dyadic term appears twice. Hilbert reciprocity for every relative translation gives, with $D_h=(1+h)^2$,
$$
 D_h(FF^*+R)=D_h(HF^*+R)=0 .
$$
Here $(1+h)(1+h^{-1})$ was multiplied by $h$. Add the equations and eliminate $F^*$ without division, obtaining
$$
 (1+h^2)EV=0,\qquad E=R^2 .
$$
This is [InternalPair.internal](InternalPair.lean). The [earlier comparison](common-failure.md#2-the-trace-selects-all-repeated-primes-at-once) used two different failures. Both inputs here come from one.

For $p^2\mid N$ let $S_p$ sum over the order-$p$ kernel of reduction modulo $N/p$. Then $E=\prod_{p^2\mid N}(1+S_p)$, since $R$ is the folded sum of the two Ramanujan sums at $1\pm j$. More explicitly, before folding, the parity of the Ramanujan sum at $1-j$ is the product over $p^a\parallel N$ of $[p^{a-1}\mid1-j]+[p^a\mid1-j]$. Squaring this convolution drops the singleton primes because the corresponding kernel has even size, and preserves the other factors. Thus $E$ is a self-adjoint projection.

## 3. A single interval must be constant

The word $V$ is the sign bit of $B$ since $W>0$. After relabeling by multiplication by two, it is a prefix of the folded units, possibly complemented, by monotonicity of cosine. The comparison is invariant under translation and complementation. Use the prefix. Put $d=\prod_{p^2\mid N}p$.

For $d>1$, consider each grid of positions $j+kN/d$, $k\bmod d$, starting at a unit $j$. All are units. On this grid $S_p$ adds the translations by multiples of $d/p$ in the $k$ coordinate. If $EV=0$ then the polynomial of the word in $k$ vanishes at a primitive $d$th root over characteristic two, because each $S_p$ vanishes there. The cyclic first difference also vanishes there. A nonconstant prefix on a circle has exactly two boundary changes on the grid, giving the sum of two distinct powers, impossible. Each grid is constant. A full grid of ones forces the prefix to extend at least to $1/2-1/(2d)$ in normalized distance, and every grid comes within $1/(2d)$ of zero, so all grids agree.

If $d>1$ and either $J=G$ or $q^2\mid N$, the squares in $J$ contain one of the order-$p$ kernels. Invariance under this kernel gives $S_p EV=EV$, yet $S_p E=0$. This proves constancy in this case.

In the remaining cases $N=Mq$. We may always use inertia at $q$. Assume $q-1>4d$ and $q\ge7$, saving small cases for §5. Along a progression $a+tM$ for $t\bmod q$, $(a,M)=1$, omit the one nonunit. The value of $EV$ depends at most on the quadratic character modulo $q$ by invariance under squares. If the two values differ then exactly $(q-1)/2$ adjacent pairs of units change, by the quadratic character sum for $x(x+M)$, which is $-1$ by completing the square. But $EV$ is a sum of at most $d$ translates by multiples of $N/d$ of the same circular prefix, each with at most two changes along the progression, even when extended across the omitted point. Thus $EV$ is constant along each progression.

For $d=1$, a progression of ones reaches at least $1/2-2/q$ and every progression comes within $2/q$ of zero. This proves the claim for $q\ge11$; the smaller cases are checked below. For $d>1$, let $b$ be nearest to $q/d$. The shifts $N/d$ and $bM$ differ by at most $M/2$. Choose a position $j$ on each progression such that $j,j+bM$ are units and $EV(j+N/d)=EV(j+bM)$. Two positions are forbidden by nonunits and each of at most $2d$ boundaries forbids at most one position, since the spacing is $M$. Hence $EV$ is invariant also under $N/d$, so $EV=0$ by the kernel argument. This finishes the interval step.

## 4. Even a constant sign cannot survive

If $V=0$ then $A_+$ is everywhere positive since $A_++A_-=2$. If $V=1$ then $A_+$ has the sign of $T$. In the first case put $Y=A_+$ and in the second put $Y=A_+/T$. In either case $Y$ is totally positive. The quotients $hT/T$ are units since the radical changes only by a sign and the cyclotomic factors differ by units. Thus $hY/Y$ retains even valuations at the odd places.

Write $x=z$ in the residue algebra of the **full** cyclotomic field at two, and $\eta=x+x^{-1}$. Define
$$
 w=\eta+f(x),\qquad
 f(x)=\begin{cases}
 0& V=0,\\
 1/(x+x^{-1})&V=1,\ \epsilon=1,\\
 1/(1+x)&V=1,\ \epsilon=-1 .
 \end{cases}
$$
Then $L(hY/Y)=(1+h)w$ up to a constant bit, where we lift $h$ to any unit representative. Indeed the square of the digit of a unit $u$ is $(\sigma_2u-u^2)/(2u^2)\bmod2$, with $\sigma_2$ doubling exponents. Applied to $z+z^{-1}$ and $z-z^{-1}$ this gives $1/\eta^2$ and $1/(1+x)^2$. The radical quotient contributes only a sign. Replacing $x$ by $x^{-1}$ in the last row changes $f$ by 1, so the differenced digit belongs to the real algebra.

Pair $hY/Y$ with every translate of $hA_+/A_+$. The real symbols vanish by positivity. The constant bit disappears against a difference of traces. Writing the resulting residue trace in the full field by relative trace of $x^j$, we get
$$
 \operatorname{Tr}_{\rm full}\big((1+h)w\,(1+h)x^j\big)=0
       \qquad ((j,N)=1).
$$
Here and below the trace is the sum of residue traces. Use the same kernel product $E$ on the full field before folding. The span of $x^j$ for unit $j$ is precisely its image. Indeed $E$ fixes those powers by geometric summation. When $p^2\mid N$ and $p\mid j$, the $p$ factor kills $x^j$. At a singleton $p\mid j$, insert $1=\sum_{i=1}^{p-1}x^{iN/p}$ to rewrite the power with exponents prime to $p$, preserving the other unit conditions. This proves the span assertion. The trace pairing is perfect by separability, and $E$ is self-adjoint. Moving $h$ across the pairing as $h^{-1}$ and multiplying by $h$ gives
$$
                         (1+h^2)Ew=0 .
$$
The abstract implication is [InternalPair.fixed](InternalPair.lean). In the presence of a repeated kernel inside $J$ this forces $Ew=0$ as before.

The crucial size saving is that $Ew$ is a rational function of very low degree. Indeed
$$
 Ew=g(x),\qquad g(X)=X+X^{-1}+\sum_{s\mid d}f(X^s).
$$
For the last row of $f$, summing over the $p$ lifts replaces $1/(1+x)$ by $1/(1+x^p)$ by the logarithmic derivative or geometric sum. The middle row is the sum of that last function and its square. Apply the lifts at distinct primes successively. All denominators divide $X(1+X^{2d})$. With that common denominator the numerator has degree **exactly** $2d+2$, since the reciprocal terms vanish at infinity. Therefore any fixed value occurs on at most $2d+2$ distinct primitive roots by [InternalPair.level](InternalPair.lean).

* When $Ew=0$, there are $\varphi(N)$ such roots. This exceeds $2d+2$ for $d>1$ except possibly $N=9$. Indeed $\varphi(N)\ge d\varphi(\operatorname{rad}N)$, with the pure powers of three checked directly.
* Otherwise we are in the singleton case at $q$. A primitive root has at least $(q-1)/2$ distinct translates by the squares of the **unfolded** inertia group. They all give the same value of $g$. This is impossible if $q-1>4d+4$.

## 5. The short end of the proof

The residual list is $9,15,21,35,99,105,117,153$. Indeed for $d=1$ only $q\le7$ remains, and for $d>1$ in the singleton case $d^2\mid M\le q+1$. Combining this with $q-1\le4d+4$ gives $q\le25$, leaving $M=9$ with $q=11,13,17$ after checking odd divisors and the largest-prime condition. The repeated case adds 9.

[Exact finite check](audit_internal.py) uses only inertia, even if the full group is allowed. For each proper nonempty prefix it finds a disagreement between $EV(j)$ and $EV(h^2j)$. Separately it checks $g(X^{h^2})\ne g(X)$ modulo the binary cyclotomic polynomial for **each** of the three rational functions. The following single $h$ works for all three in each column.

| $N$ | 9 | 15 | 21 | 35 | 99 | 105 | 117 | 153 |
|---|---|---|---|---|---|---|---|---|
| $h$ | 2 | 7 | 4 | 11 | 19 | 16 | 10 | 10 |

The script also checks the recurrence directly by stripping every prime dividing the discriminant or some $U_{n/p}$ for primes $p\mid n$. Among 25,095 eligible triples there were 10,126 with nonreal roots and 793 with the largest prime returning from the complementary rank. No stripped part was a square. These larger samples are diagnostic only.

Run the Python script without optimization using SymPy and the adjacent audit_twin_norm.py. For the Lean lemmas, from the [clean project](https://github.com/iandoxsee/lucas-primitive-divisors/tree/0d142e6cf3626fc67875929f382d84b9d30c654e) with the pinned Mathlib cache, run **lake env lean -DwarningAsError=true /absolute/path/to/InternalPair.lean**. The printed dependencies for all three lemmas were propext, Classical.choice and Quot.sound. The Lean proofs assume the input equations and do not construct the factors or prove the Lucas claim.

## 6. Why simply adjoining the radical can erase the proof

Consider the basic case $c>0$, $c\equiv1\pmod4$, $N$ odd, $D\nmid N$. Then $L=K(\sqrt c)$ is quadratic over $K$ by the conductor of the quadratic field and is unramified above two. The factors $A_\pm$ are defined over $L$. Their digits and those of their conjugates are still pulled back from $K$, because the odd radical reduces to 1. But every product of two such digits now has total binary trace zero. Its relative trace is twice the original product. Thus the self-pairing loses the nonzero term $R$ of §2. This is a limitation of that pairing, not an example of a missing prime.

A different pairing has a precise target. For a unit $u$ of $L$ and a digit $a$ from $K$, the binary trace of $aL(u)$ upstairs equals the trace of $aL(N_{L/K}u)$ downstairs, by additivity and compatibility with conjugation. In this sentence $L(u)$ denotes the digit map of §2. One would need units whose **norms** retain enough digits and whose signs on the two extensions of each real embedding can be controlled. No such general construction is supplied here. At higher valuations of $Q$ there is also the distinct [local square obstruction](https://github.com/iandoxsee/lucas-primitive-divisors/blob/main/docs/high-digit.md).
