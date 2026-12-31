# One sample window for the eventual Lucas problem

**Research note for independent review.** For $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$ fix coprime nonzero integers $P,Q$ such that the roots $\alpha,\beta$ of $X^2-PX+Q$ have nontorsion ratio. A witness first divides the sequence at the positive index in question, misses $\Delta=P^2-4Q$, and occurs to odd order. The target from [Granville §7](https://arxiv.org/abs/1212.6306) is a witness for every sufficiently large index of each fixed sequence. The threshold may depend on the sequence. This is separate from a universal threshold of 30.

## 1. A bounded range with the right quantifiers

Write $m=\operatorname{rad}(n)$, $t=n/m$, $q=P^+(n)$. Let $V_s=\alpha^s+\beta^s$. By [sampling](index-reduction.md#what-changes-under-sampling) a witness at $n$ is exactly a witness at $m$ for $(V_t,Q^t)$. All primes of $t$ divide $m$. Repetitions can be arbitrary here.

Assuming the paper [height estimate](fourth-full.md) $t/\varphi(m)\ll_{P,Q} q^2/\log^2 q$ at failures, the target is **equivalent** to the following statement.

> There is a cutoff depending only on $P,Q$ beyond which every squarefree $m$ has a witness for the sampled coefficients $(V_t,Q^t)$ simultaneously for every positive $t$ supported on $m$ with
> $$
>                 t\le\left\lfloor m^2\varphi(m)/\log m\right\rfloor .
> $$

One can also use $t\le m^3$. Indeed $q/\log q\ll m/\log m$, so at a late failure $t\le C m^2\varphi(m)/\log^2 m$. A bound in terms of $m$ alone forces $m$ to grow along unbounded failures. This absorbs $C$ and proves sufficiency of the window. Conversely every failure in the window is a failure at $mt\ge m$. For real roots the [stronger paper input](squareful-real.md) reduces the window to $t<\varphi(m)$. A separate cutoff for each stride would not suffice. Even these bounded windows include $t=1$ at every large squarefree $m$.

[PolynomialWindow.lean](PolynomialWindow.lean) checks the reductions with the height inputs explicit, using $C=-Q$ in the recurrence. The polynomial window is a sufficient **range of strides**, with no polynomial runtime guarantee.

## 2. What happens at every intermediate level

Suppose now $\Delta<0$, $\theta=\arccos(|P|/(2\sqrt Q))/\pi$. At a failure consider **all** levels $L$ with $m\mid L\mid n$, $4\nmid L$, and $Q^s\not\equiv2\bmod4$, where $s=n/L$. Write $L=N$ or $2N$ with $N$ odd. The sampled sequence fails at $L$. Form the sign word of its factor divided by its reference as in [the comparison §1](common-failure.md#1-pair-the-hypothetical-failures-at-two). Its variable cutoff is $\|s\theta\|$ or $1/2-\|s\theta\|$, with an optional fixed cutoff at $1/3$ or $1/6$. There are two possibilities.

**A. The word is nonconstant.** Put $K_N=\mathbb Q(\zeta_N)^+$ and let $U$ be the binary space of signs of its units. The [Hilbert pairing](first-jumps.md#1-sign-vectors-supplied-by-a-failure) puts all translates of the $J$-differences of the word in $U^\perp$. This step is pointwise in the sampled coefficients. By [the simultaneous projection](every-repeat.md), $U^\perp$ contains at least $N^{1/2-o(1)}$ independent vectors in the image of the projector $E$ for **all** repeated primes. Equivalently, these signs are missing even after all patterns from levels $N/p$, $p^2\mid N$, have been supplied. The same lower bound holds for the narrow class-group 2-rank by the sign quotient. There is no restriction on the support or the size of $s$.

There is a further statement for bounded $\omega(N)$. Use [projected rank §1](projected-rank.md#1-the-lucas-consequence) with $G=O\times T$ the odd and 2-parts, $r$ the 2-rank, $D=T[u]$ for the least power of two $u\ge\max(1,r/\epsilon)$, $0<\epsilon\le1/2$. Write $d_\chi$ for unit-sign codimension on the character $\chi$ of $O$ over the algebraic closure of the binary field. Choose any bounded number of odd local filters as in [all strides](all-strides.md), including $(p,p)$ for every repeated prime if desired. Then
$$
 \frac{|T|}{|D|}\#\left\{\chi:
 \begin{array}{l}
 \chi\text{ nontrivial on each chosen subgroup},\\
 \chi^{-1}\notin\{\chi^{2^j}:j\ge0\},\\
 d_{\chi^{-1}}>(1-\epsilon)|T|
 \end{array}\right\}\ \gg\ \sqrt N.
$$
Each surviving character is nontrivial on the chosen subgroups by the difference operators. The other two restrictions follow from the [leading monomial proof](partial-characters.md#1-a-surviving-component-needs-many-missing-signs) applied to an unfiltered difference surviving the $D$ sum. Each contributes at most $|T|/|D|$ dimensions after projection. The sign estimate is uniform even for cutoffs approaching one another.

**B. The word is constant.** Then
$$
                  |6n\theta-j_L L|\le E_0,\qquad
                  E_0=100\cdot4^{\omega(n)},\quad j_L\in\mathbb Z .
$$
Indeed the gap between consecutive folded units divided by $N$, including end gaps, is at most $2^{\omega(N)+1}/\varphi(N)$ by inclusion-exclusion. The variable cutoff is within that distance of an end or the rational reference. For the reference case a full symmetric difference is impossible for large $N$ since units occur on both sides of the fixed interior reference. Multiply by $6L$ and use $N/\varphi(N)\le2^{\omega(N)}$.

![Two matching levels require a common multiple](stride-window.svg)

The common divisor $m$ exceeds $2E_0$ eventually, since $m\ge\omega(n)!$ and $m$ grows. Thus every matching level picks the **same integer** $j_L L$. If their set is nonempty its lcm $A$ divides this integer and $n$. The [linear form in logarithms estimate](reflected-grids.md#5-returning-to-a-fixed-lucas-sequence) gives $|6t\theta-j|\ge c t^{-C}$ for positive integers $t$ and integers $j$, with fixed $c,C>0$. Apply this at $t=n/A$ to obtain
$$
                    c A^{C+1}\le E_0 n^C .
$$
In particular $A\le n^{1-\delta}$ eventually for some $\delta>0$ depending on the sequence. Every eligible level not dividing $A$ must therefore have a **nonconstant** sign word. Here divisibility of the lcm is only a necessary test for matching. [CommonGrid.lean](CommonGrid.lean) verifies the common-multiple and power-bound argument under the displayed distance hypotheses. It also works if the levels are connected through pairs sharing sufficiently large divisors.

## 3. What this says for one sequence

For **every** fixed nonreal recurrence a sufficiently late failure at $n$ requires unit-signature deficiency and narrow class-group 2-rank in $K_n$ at least
$$
                    n^{1/4-o(1)}.
$$
For $Q\not\equiv2\bmod4$ the [fixed-angle theorem](first-jumps.md) already gives $n^{1/2-o(1)}$. For the remaining family the [squarefree draft](squarefree-complete.md) ensures there is a least repeated prime $p$. Sample at $p$. When $p=2$ the sampled coefficients are fixed, so the fixed-angle result applies at $n/2$. Otherwise $4\nmid n$, and the sampled coefficient $Q^p$ is divisible by four. The word at $L=n/p$ cannot be constant at sufficiently late failures. For bounded $p$ this follows by irrationality and unit density. Along $p\to\infty$ a constant prefix gives the grid of [reflected grids §5](reflected-grids.md#5-returning-to-a-fixed-lucas-sequence) directly, with the old bit excluded by [the lower-level test](moving-cutoffs.md#lucas-consequence). Use the cited reflection argument when a singleton is present, [four slopes](crossings.md) without singletons and [the one-odd-prime result](mixed-binary.md) for that remaining possibility. The bounded-signature assumption used upstream in those notes to obtain a constant prefix is unnecessary once constancy is assumed.

Apply alternative A and push the bound back to $K_n$. Summation over embeddings above each real embedding of the smaller field is onto on ambient sign spaces and takes unit signs into unit signs by the norm. Thus codimension cannot decrease on passing to the larger field. Since $L=n/p\ge\sqrt n$, the asserted bound follows. With at least $k$ distinct repeated primes for fixed $k\ge1$, $p\le n^{1/(2k)}$ improves the exponent to $1/2-1/(4k)$.

This result needs the linked arithmetic drafts. We have no general upper bound on deficiency that contradicts it. Real-root failures in the open coefficient classes have constant signs, so this argument does not exclude them.

**Verification.** Run `bash verify_polynomial_window.sh` with the Lean project dependencies available. The [combined output](polynomial-window-lean.txt) checks the reductions and the [comparison algebra](DyadicComparison.lean). The analytic height bound, the argument supplying sign vectors, the interval rank bounds and the arithmetic input to the common grid are paper arguments. Ian Doxsee used Astra 6.3 extensively.

