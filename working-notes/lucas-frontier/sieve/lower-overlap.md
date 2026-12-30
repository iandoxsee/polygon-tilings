# Recovering every overlap at a returning prime

**Proof draft for independent review.** Adopt [the inertia overlap hypotheses](inertia-overlap.md) with $m=Mq$, $M\ge5$ odd, $q$ the largest prime. Assume a witness is absent and the old valuation parity $E$ is **one**. Then $q\equiv\pm1\pmod M$ by reduced order. For odd $d>1$, set
$$
 A_d(T,u)=\#\{1\le x\le T:(x,d)=1,\quad |ux|_d\le T\}\pmod2,
 \qquad 0\le T<d/2,
$$
where $|x|_d$ is distance to the nearest multiple of $d$ and $u$ is a unit modulo $d$. For the folded prefix $K$ put
$$
 D=\min(K\bmod M,M-1-(K\bmod M)),\qquad J=\lfloor K/q\rfloor.
$$
Let $I$ denote the multipliers congruent to $\pm1\pmod M$. On $I$ let $\chi(u)$ be the Legendre bit at $q$ after choosing the sign giving $+1\bmod M$.

**Claim.** For every unit $u$ modulo $m$,
$$
 A_m(K,u)=A_M(D,u)+A_M(J,u)+[u\in I]\chi(u). \tag{1}
$$
In particular, restoring the multiples of $q$ gives
$$
 \sum_{\substack{1\le x\le K\\(x,M)=1}}[|ux|_m\le K]
        = A_M(D,u)+[u\in I]\chi(u)\pmod2. \tag{2}
$$
A previous comparison showed constancy in each nonspecial residue class. Here we find the constant. The key is a pair of global units whose signs record the order of two points on each circle. Their local characters cancel.

![The three directed edges inside a prefix of length four](lower-overlap.svg)

## 1. A paired test that records the order of two positions

Take $u\notin I$ and $v=u^{-1}\bmod m$. For a primitive $d$th root $z$, $d=m$ or $M$, put $c_j(z)=z^j+z^{-j}$ and
$$
 L(z)=\frac{c_1(z)-c_u(z)}{c_1(z)-c_v(z)}.
$$
Neither difference vanishes since $u\not\equiv\pm1\bmod M$. This is a **global unit** even when $u-1$ or $u+1$ shares factors with $d$. Indeed $c_1(z)-c_u(z)=z^{-1}(1-z^{1+u})(1-z^{1-u})$. The corresponding denominator factors are obtained by powering the roots by $v$ and $-v$, respectively. The ratios and their inverses are algebraic integers by geometric sums.

The sign bit of $L(\exp(2\pi i x/d))$ is
$$
 B_{d,u}(x)=[|ux|_d<|x|_d]+[|vx|_d<|x|_d]
$$
by strict decrease of cosine on the half circle. On positive representatives of units modulo sign, $x\mapsto|ux|_d$ is a permutation without fixed points. Its directed edges with both endpoints at most $T$ are counted by this sign sum through $T$, at the larger endpoint. For a two-cycle both directed edges are counted there. Thus
$$
             \sum_{1\le x\le T,\ (x,d)=1} B_{d,u}(x)=A_d(T,u).
$$

## 2. The two levels have equal total sign bits

Take $Z$ in $K_m=\mathbb Q(\zeta_m+\zeta_m^{-1})$ from [the sign reduction](separated-signs.md#1-just-one-possible-old-prime). Its signs give the folded prefix through $K$ up to complement and common rescaling. It is one modulo four with just one odd valuation, over $q$.

Use $z=\zeta_m$ and $w=z^q$. Pair $Z$ with $L(z)L(w)$ by Hilbert reciprocity. At the exceptional place over $q$ the reduction of $z$ has order $M$, so the two denominators remain nonzero. The second unit reduces to the $q$th power of the first, so the product is a square in the residue field. All other odd places give trivial symbols by even valuation, and the dyadic symbols vanish since $Z$ is one modulo four. This is the same cancellation as in [the paired slope argument](compression.md#why-the-paired-equation-holds). We may conjugate both units simultaneously to account for the common rescaling. A complement of the signs of $Z$ is harmless. Indeed $L(z)$ has full sign bit $\varphi(m)/2=0\pmod2$ by §1, and each sign of $L(w)$ occurs $q-1$ times.

The real comparison therefore reads
$$
               A_m(K,u)=\sum_{1\le x\le K,\ (x,m)=1} B_{M,u}(x).
$$

## 3. Remove the multiples of the returning prime

Every full block of length $M$ contributes zero to the preceding sign sum by pairing opposite residues. Reflection of the last partial block gives $A_M(D,u)$. Deleting multiples of $q$ adds $A_M(J,u)$ since $q\equiv\pm1\pmod M$. This proves (1) outside $I$.

Inside $I$, apply [the inertia formula](inertia-overlap.md) at the identity. The weight of the original prefix is the sum of the two smaller weights by the same deletion and reflection. This proves (1) there. Finally each restored multiple $qx$ with $1\le x\le J$ contributes precisely $[|ux|_M\le J]$ to (2).



## 4. A uniform consequence at both ends

Write $h=(m-1)/2$, $X=\min(K,2(h-K)-1)$ and assume $0<K<h$. For every fixed $\varepsilon>0$ and all sufficiently large $m$, failure with $E=1$ requires
$$
                 X\ge q\quad\text{or}\quad X>m^{2/3-\varepsilon}. \tag{3}
$$
In particular one can drop the factor $M^{-1/3}$ in the earlier bound whenever $q\ge m^{2/3}$. With a bounded number of prime factors we can replace $2/3$ by $1$ in (3). This is still an endpoint restriction, not exclusion for arbitrary cutoffs.

Indeed if $X<q$, we have either $J=0$ or $J=(M-1)/2$. The projection $Y$ of the big prefix on opposite classes at $M$ is then the small prefix through $D$ or its complement. By [the projection law](inertia-overlap.md#5-a-test-at-the-smaller-primes-alone), its autocorrelation is zero away from the identity. For a complement, autocorrelation changes by $\varphi(M)/2$ modulo two, exactly the second term in (1). Thus
$$
                      A_m(K,u)=0\quad (u\notin I).
$$

Use [the short list and jump argument](inertia-overlap.md#4-place-the-jump-at-a-unit) with the parameter $B=1$. The preceding first lower bound gives $X>\sqrt m/10$. We need only check that both small multipliers can be chosen outside $I$. Put $T=2^{\omega(2m)}$ and $R=64T^2$. In each jump interval of length $Y_0\ge R/6$ there are at least $Y_0/T-T$ odd units. If $M\ge8T$, the two forbidden classes cost at most $2Y_0/M+2$ and leave at least one for large $m$ (here $T\ge8$). If $M<8T$, use the odd progression $2\bmod M$ of step $2M$, avoiding the multiples of $q$. The jump intervals then have length at least $4M$ since $T\ge8$. The constant change in $R$ does not affect any asymptotic estimate. Two consecutive terms cannot both be multiples of $q$. The resulting two overlap counts differ by one, proving (3).

For the bounded-prime assertion apply [the counting lemma](power-gap.md#reciprocal-phases) on the no-wrap interval $N\le u\le 2N$ with $N=\lfloor m^{\min(1/4,\varepsilon/2)}\rfloor$ and $X\le m^{1-\varepsilon}$. Its proof works with the additional restriction $u\not\equiv\pm1\pmod M$. To check this along a hypothetical unbounded counterexample sequence, pass to a subsequence on which $M$ tends to infinity or is constant. In the first case the two forbidden progressions remove a vanishing fraction on the fixed progression in that proof. The proof realizes each parity on a set of positive limiting proportion there. In the second case the fixed part of the coprimality filter contains $M$, and one chooses a single odd class $2\bmod M$ on that fixed progression instead of $1\bmod M$. It is still prime to the fixed part, which here divides $2M$. The reciprocal-phase estimate holds on any fixed progression. Hence an odd overlap outside $I$ exists, a contradiction.

## 5. Simultaneous separation of two endpoints

For boundedly many prime factors we can say more. Fix $0<\eta<1$. For all sufficiently large $m$ a failure with $E=1$ and $0<K<h$ cannot satisfy both
$$
 X\le m^{1-\eta},\qquad
 \min(D,(M-1)/2-D)\le M m^{-\eta}.
$$
This does not exclude a large interior value of $D$.

Suppose otherwise along an unbounded sequence. By §4 we may assume $X\ge q$. Consequently $M\ge m^\eta$. Write $h_M=(M-1)/2$. For $T=D,J$ use either $T$ itself or $2(h_M-T)-1$ according as the prefix or the odd list is shorter, writing $0$ for an empty list. Denote these lengths by $Y_T$. We have $Y_D\le2M m^{-\eta}$ and $Y_J\le2M m^{-\eta}$ eventually. Indeed, on the prefix side $J\le X/q$, and on the other side
$$
 h_M-J\le (h-K)/q+1/2=(X+1)/(2q)+1/2 .
$$
The sharper identity $2(h_M-J)-1\le(X+1)/q$ suffices.

Take $N=\lfloor m^{\min(1/4,\eta/2)}\rfloor$. For every odd unit $N\le u\le2N$ all three lists satisfy the no-wrap condition and $1<u<M-1$. Equation (1) now equates the parity of the count through $X/u$ to the sum of the parities through $Y_D/u,Y_J/u$, up to a constant independent of $u$. The constant allows for complementation on the smaller group. Each count uses the coprimality filter for its own ordinary or odd list.

Apply the [coprimality-filter argument](power-gap.md#the-coprimality-filter) to all three counts at once. For clarity, pass to a subsequence fixing the list types, the numbers of prime factors and the bounded primes. The fixed factors of each of the three filters divide a single fixed integer $b_0$, the product of the bounded primes including two. Use $u\equiv1\bmod 2b_0$, discarding the vanishing fraction failing coprimality. Expand each count by inclusion-exclusion over its growing primes. Each term is a fixed periodic bit evaluated at $L/(au)$, where $L$ is the relevant length and $a$ a product of growing primes, possibly empty. A common period is $2b_0$.

The term $L=X,a=1$ has $X/N\to\infty$, and its periodic bit has both values on intervals of positive length. Every other argument has $L/a=o(X)$ since $Y_D,Y_J=o(M)$ and $M<q\le X$. After taking subsequences, terms with bounded $L/(aN)$ become constant on a common smaller open interval of $u/N$ away from jumps. If a limit is zero use the constant value immediately to the right of zero, which here is also the value at zero. For the remaining terms the joint distribution modulo the common period has uniform individual coordinates, and the coordinate for $X/u$ is independent of the others. Indeed in any fixed Fourier combination involving that coordinate with nonzero coefficient the reciprocal phase has numerator asymptotic to a nonzero constant times $X$. The reciprocal estimate in the cited proof applies since $X/N$ is bounded by a fixed power of $N$. Passing to a weak limit and excluding the discontinuities as there, both parities of the sum of the three counts have positive limiting probability. This contradicts the constant parity required above.

[OverlapDescent.lean](OverlapDescent.lean) verifies the directed edge count and finite group projection identities. Run `python3 audit_lower_overlap.py` for finite checks of the edge identity, projection, and local character simplification, including both signs of the return and composite $M$. These checks do not establish the reciprocity argument or the asymptotic estimates. Draft developed with substantial assistance from Astra 6.3.
