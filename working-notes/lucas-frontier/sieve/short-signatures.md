# A square-root bound after arbitrary short sums of symmetries

**Proof draft for independent review.** Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted. This adapts [projected rank §§2–6](projected-rank.md) to **any** short list of distinct folded multipliers. There is no bound on the number of primes dividing the conductor. The target remains [Granville §7](https://arxiv.org/abs/1212.6306).

Take $U_0=0$, $U_1=1$, $U_{k+2}=P U_{k+1}-Q U_k$ with nonzero coprime integers $P,Q$, $P^2<4Q$ and nontorsion root ratio. A failure at $n$ means that no prime outside $P^2-4Q$ first divides the sequence at $n$ to odd order.

Let $G=(\mathbb Z/n)^\times/\{\pm1\}$. Write $U$ for the binary unit signatures in the real cyclotomic field and $V$ for the binary characters of the narrow class group. Assume $Q\not\equiv2\bmod4$. Write $\sigma_a$ for the automorphism indexed by $a\in G$, acting on sign words by $f(X)\mapsto f(aX)$. Fix the sequence. At a sufficiently late failure, for $1\le r\le(\log\log n)/(100\log\log\log n)$ and any distinct $g_1,\ldots,g_r\in G$, put $T=\sum_j \sigma_{g_j}$. Then
$$
          \min\{\dim T V,\dim T U^\perp\}\ \ge\ n^{1/2-o(1)}.       \tag{1}
$$
In particular it suffices to exhibit any such sum acting with rank at most $n^{1/2-\epsilon}$ on either space to exclude failure for sufficiently large $n$ and fixed $\epsilon>0$.

The [previous comparison bound](sparse-frobenius.md) gave order $(\log n)^2$ for a fixed number of terms. The stronger estimate uses a feature of nonreal roots. The signs change at an irrational angle determined by the sequence. Moving this angle to an arbitrary rational endpoint can destroy the result, as the illustration shows. The example compares the sums modulo two on the unit positions, before any assumption of failure.

![Three translates of a rational cutoff cancel at 27, while the Lucas cutoff for P=1 and Q=4 leaves six ones.](short-signatures.svg)

Indeed take the sign function $F$ in [first jumps §1](first-jumps.md), viewed as an even step function evaluated at $j/n$. It has jumps at $\pm\theta$, where $\theta=\arccos(|P|/(2\sqrt Q))/\pi$ is irrational, and possibly at fixed rational positions of denominator dividing six. [The unramified calculation](class-growth.md#1-from-failure-to-unramified-classes) gives $h\in J$ differences $(1+\sigma_h)F$ as signs of classes in $V$, lying in $U^\perp$ by Hilbert reciprocity. Here $J$ is the full group or inertia at the possible old prime. Concretely, in the notation of that calculation the class of $(B_h/R_h)/(B_1/R_1)$ lifts the difference. Taking signs gives a linear equivariant map on these square classes. We use only that the indicated differences lift, without assuming every element of $U^\perp$ lifts. Since $|J|\gg\sqrt n$, choose $h$ avoiding the $r^2$ ratios $g_i/g_j$. It suffices to lower-bound the translated span of
$$
                   H(X)=\sum_{a\in S} F(a X/n)
$$
for any $d=2r$ distinct folded units $S$. The same interval assertion holds for any $d$ up to twice the stated limit, with no parity requirement. By translating normalize $1\in S$.

## 1. Group all rationally related directions

The idea is to make the rows sparse by additive differences in the columns. A single step can serve several multipliers if their ratios satisfy short congruences. Distinct groups of multipliers need separate steps. The fixed irrational jump is what allows short rational relations within a group.

For two multipliers set
$$
 L(a,b)=\min\{\max(|u|,|v|):ua\equiv vb\pmod n,\quad(u,v)\ne(0,0)\}.
$$
Start at $M=\exp((\log n)^{1/4})$. Use connected components of the graph joining pairs with $L\le M$. While a pair in different components has $L\le M^{1000(d+1)^2}$, replace $M$ by that power and recompute. Each replacement reduces the number of components. Hence
$$
       \log M\le(\log n)^{1/4}(1000(d+1)^2)^d\le(\log n)^{1/2}
$$
eventually. Thus every fixed power of $M^{(d+1)^2}$ is $n^{o(1)}$. Indeed the growth factor in $\log M$ has logarithm at most $(0.04+o(1))\log\log n$ by the bound on $d$. For each component choose a representative $b$, using $1$ in the first. For each $a$ in it fix nonzero signed integers $u_a,v_a$ of magnitude at most $M^d$ such that $u_a a\equiv v_a b$. Multiply congruences along a simple path for this, with no modular division.

All ratios of unit residues below are computed modulo $n$, and $|t|_n$ is the magnitude of the least absolute residue. Set $D_0=(d+1)^2$, $K=M^{50D_0}$. Take $R$ the product of all $|u_a|$ and all primes up to $2^d$. Then $R\le M^{D_0}$ for large $n$, by $2^d=(\log n)^{o(1)}$. Call $z$ good if $|lz|_n>K$ for $1\le l\le K$, using least absolute residues. Each $a$ outside the first component is good. Choose one shift per component,
$$
                    R,\qquad k_b R/b\quad (b\ne1),\qquad 1\le k_b\le M,
$$
so every nonempty subset sum excluding the first shift is good. For any previously chosen subset sum (including zero), at most one candidate for $k_b$ can fail. Two failures after clearing both testing integers and subtracting would give $l R(k_b-k'_b)\equiv c b$ with $1\le l\le K^2$, $|c|\le2K^2$. The left coefficient is nonzero and both are below $M^{1000D_0}$ in magnitude, contradicting the separation of $b$ from 1. There are fewer than $M-1$ forbidden candidates.

## 2. Few collisions, even when a ratio is not a unit

Put $B=\lfloor\sqrt n/(100R)\rfloor$. For good $z$ and a nonzero $v$ with $|v|\le M^d$, at most $O(1+B M^{-30D_0})$ integers $i$ in any interval of length $2B$ have $vzi\bmod n$ in a given interval of length $M^{5D_0} B$. Indeed the lattice $s\equiv vz l\bmod n$ has determinant $n$ and shortest sup norm $\lambda>K/M^d$ by goodness. For a box of side $W=M^{5D_0}B$ the [parallel-line estimate](growing-signs.md#3-no-other-coordinate-can-cover-this-strip) gives $O(1+W/\lambda+W^2/n)$ points. The same proof applies to nonunit $z$, and $M^{10D_0}=n^{o(1)}$ is absorbed by $B M^{-30D_0}$.

Take the matrix $H(iX)$ on unit rows $B<i\le2B$ and unit columns. Difference columns in every chosen direction, retaining only columns where every corner is a unit. These column operations cannot increase the rank. We may work on the unfolded grid, since duplicating input columns indexed by opposite units does not change the original rank. Each row has at most $O(d2^d M^{d+1}RB)=n^{1/2+o(1)}$ nonzero entries. Indeed take each multiplier's own difference first. Multiplying its shift by $a$ gives the integer $v_a k_b R/u_a$ modulo $n$, since $u_a$ divides $R$ (use $k_1=1$). There is no cancellation of $u_a$ modulo $n$ here since we multiply the defining congruence by $k_b(R/u_a)$ as an integer. Thus a jump must lie within $O(M^{d+1}RB/n)$ of its starting argument. Each starting argument, as $X$ ranges through all residues at a fixed translated copy, runs through the full grid because $ia$ is a unit.

For each row seek $Y=iX\bmod n$ in $n\theta-i<Y<n\theta$. We choose the lift in this interval. The first difference crosses $\theta$ in the identity term because $R\ge1$ and the shift is $iR/n=o(1)$. There are at least $B/M$ unit rows, and at least $B/M$ such $Y$ with every corner a unit per row, for large $n$. Indeed each prime divisor forbids at most $2^d$ residues, just one at primes $\le 2^d$ since all shifts are multiples of $R$ modulo $n$. In fact for any corner offset $z$ the condition is $(Y+iz,n)=1$, which forbids a single residue per prime. The product of allowed proportions is at least $\exp(-O(2^d(1+\log\log n)))=M^{-o(1)}$ by the reciprocal prime sum (split at $2^{d+1}$). Inclusion-exclusion has error at most $(1+2^d)^{\omega(n)}=n^{o(1)}$.

For $a$ in the first component consider first its own unshifted pair. A crossing at any jump $y$ would imply
$$
           \|v_a\theta-u_a y\|\le M^{5D_0}B/n=n^{-1/2+o(1)} .
$$
The [fixed-angle linear-forms bound](growing-signs.md#1-the-quantitative-interval-statement) rules this out unless $v_a=\pm u_a$ and $y=\pm\theta$ with matching signs, since all coefficients are $n^{o(1)}$. In that case $(a\mp1)Y/n$ has denominator dividing $|u_a|$ and is within $n^{-1/2+o(1)}$ of zero modulo one. Thus it is zero. Since $Y$ is a unit this forces the identity folded multiplier.

At any translated copy of that pair, say by a nonempty subset sum $z$ of the other shifts, a crossing requires $v_a iz$ modulo $n$ within $O(M^{2d+2}RB)$ of $n(u_a y-v_a\theta)$. The good-direction bound discards $o(B/M)$ rows over all these cases. For any $a$ outside the first component, take its own difference first. At any translated copy a crossing requires $aY$ modulo $n$ in a specified interval of length $O(M^{d+1}RB)$ for that row. Goodness of $a$ discards $o(B/M)$ choices of $Y$ per row over all these cases. Thus at least $n^{1-o(1)}$ incidences survive with exactly one crossing.

For these incidences $|Y-n\theta|\le 2B$. The [composite column count](projected-rank.md#5-counting-columns-at-a-composite-modulus) gives $O(B^2/T)$ hits on columns of multiplicity greater than $T$. Taking $T=n^\epsilon$ for any small fixed $\epsilon>0$ leaves at least $n^{1-\epsilon-o(1)}$ occupied columns. A row basis covers them all. The row weight bound proves the asserted rank after letting $\epsilon$ tend to zero.

## Scope

The same proof applies to an angle $\|s\theta\|$ or $1/2-\|s\theta\|$ in a sampled recurrence when $s\le n^{1/(4C)}$ and $\|k\theta\|\gg k^{-C}$, taking $C\ge1$. Multiply by six to clear rational endpoints. The nonzero gap is then $\gg n^{-1/4-o(1)}$, larger than every crossing width. For varying arbitrary cutoffs the result can fail even for three multipliers. At $n=3^a$ with $a\ge2$, the orbit under $1+n/3$ translates every unit input by all three thirds of the circle. Exactly two positions satisfy $\|X/n\|<1/3$, so the sum is identically zero.


## Finite checks

Run [audit_short_signatures.py](audit_short_signatures.py) with standard Python 3. The program computes the irrational cutoffs without floating-point rounding. With $P>0$ the sign of $U_k$ is the sign of $\sin(\pi k\theta)$, so the number of sign changes from $U_1$ through $U_n$ is $\lfloor n\theta\rfloor$. For the four pairs $(1,4),(2,5),(1,3),(1,5)$ and $13\le n\le45$, the script compares two constructions of every sum of one to three distinct folded translates normalized to contain the identity. Among 6,104 tests there are 38 zero ranks, underscoring the asymptotic qualification. It checks 72 further sums on six composite conductors from 231 to 1,155, including short rational relations, inverse multipliers and additive column operations. The minimum original rank there was 38. It verifies the exact three-term cancellation at $1/3$ for $3^2$ through $3^9$. These computations concern interval matrices, not the arithmetic lifts or asymptotic lower bound. The proof remains on paper.
