# Bounding the whole index in one calculation

[Lean interpolation](JointBound.lean) · [Cutoff table](joint-table.txt) · [Independent audit](audit_joint.py) · [How to read the table](joint-audit.md)

**Research draft for independent review.** Fix coprime nonzero integers $P,Q$ with $\Delta=P^2-4Q>0$. A witness is a prime outside $\Delta$ first dividing the Lucas recurrence at $n$ and occurring there to odd order. Use one of the following rows, with $v>0$ in the third row.

| Hypothesis | Tested order $b$ | $T$ | Normalized coefficient $c^2$ |
|---|---:|---:|---:|
| $Q>0,\ v_2(Q)=2,3$ | $n$ | $Q$ | $Q/(4P^2)$ |
| $Q<0,\ v_2(Q)=2,3$ | $n$ | $-Q\Delta$ | $Q/(4\Delta)$ |
| $Q=v^2,\ v_2(v)=2,3$ | $2n$ | $v(\lvert P\rvert+2v)$ | $v/(4(\lvert P\rvert+2v))$ |

Let $D_0$ be the product of odd primes with odd exponent in $T$. Put
$$
 b=2^a N,\quad N\ \text{odd},\qquad D=D_0/\gcd(D_0,N),\qquad
 J=\{p:p^2\mid N,\ p\text{ prime}\},\quad m=2^{|J|}.
$$

**Proposed theorem.** At any failure with $n>3$ and $b>24$ the following restrictions hold.

* For $N=1$ we retain the earlier $b<36D_0$.
* For $N>1$ one must have $D>1$ and
  $$                 2^a\varphi(N)\ \le\ 8mD.                         \tag{1}$$

This bound charges the odd part and the power of two together. For every fixed $\epsilon>0$ it gives **$b\ll_\epsilon D_0^{1+\epsilon}$** at failure. This improves the exponent 3 in [Runs](../sieve/runs.md) in these families. The earlier end-to-end [signed theorem](../sieve/signed-cutoffs.md) already gives a consecutive tail. No new root type or valuation of $Q$ is claimed here.

For an explicit version, set $K_r$ as in [Four families](../sieve/four-families.md). The proved inequality $N^r m^{r+1}\le K_r\varphi(N)^{r+1}$ yields
$$
          2^a b^r\le K_r (8D)^{r+1}\quad(N>1),\qquad
          K_1,\ldots,K_5=1,3,18,216,3240.
$$
In particular $b^2\le3(8D)^3$ for $N>1$. The general estimate follows by taking any integer $r\ge1/\epsilon$. The elementary reason such a constant exists is that on an odd prime power $p^j$, the ratio $N^r m^{r+1}/\varphi(N)^{r+1}$ is maximal at $j=1$ or 2, and at most one for sufficiently large $p$.

## 1. A unit that removes one term of the trace

We detail the arithmetic input since changing the unit matters. Use [Split four §§1–4](../sieve/split-four.md), the [signed construction](../sieve/signed-cutoffs.md) and the [earlier repository's square criterion](https://github.com/iandoxsee/lucas-primitive-divisors/blob/0d142e6cf3626fc67875929f382d84b9d30c654e/docs/square-criterion.md). At failure $C_n$ is a square up to sign and coprime to $n$. We may take $P>0$ by reflection.

For $N>1$ write $M=ND$, $e=\max(4,2^a)$, $S=\zeta_{2e}$, $t=\zeta_M$, $z=t^D$. In $\mathbb Q(S,t)$ use $Z=S^l z^j$, with $j$ a unit modulo $N$ and $l=0$ if $a=0$, $l=2$ if $a=1$, any odd $l$ otherwise. Then $Z^2$ has order $b$. The coefficient $c$ belongs to this field by the quadratic conductor formula. The normalized factors
$$
             A_{l,j}=1+2c(Z+\epsilon Z^{-1}),\qquad
             \epsilon=\operatorname{sign}(c^2)
$$
are totally positive in the real subfield and ratios have even valuations. For the first two rows this is exactly the calculation of Split four. In row three the two stages are
$$
 P^2-v^2(Z^2+Z^{-2})^2,\qquad
 P-v(Z^2+Z^{-2})=(P+2v) A_{l,j}(2-A_{l,j}).
$$
Here $P>2v$, so $4|c|<1$ at all embeddings. To check the valuation step directly, the first blocks, one per inverse pair of primitive $n$th roots $Z^4$, multiply to $C_n$. At a prime above an odd divisor of $C_n$ they are pairwise coprime since the reductions of distinct $n$th roots are distinct. Inside a block the two first factors cannot both vanish since $Z^2+Z^{-2}$ cannot vanish and $v$ is a unit there. At the second stage $P+2v$ is a unit there as it divides $\Delta$, and the normalized companions sum to 2. Thus valuations in $A_{l,j}$ above these primes are even. At any other odd prime where $c$ is integral, a positive valuation of $A_{l,j}$ would imply one of the block, impossible. If $c$ has negative valuation, the two normalized companions have equal negative valuation independent of $l,j$, by the product formula and their sum. At two they are units.

For $D=1,\ N>1$ the earlier exclusions at odd level $N$ in [Split four §§5–7](../sieve/split-four.md) give $b\le24$. They need only $D=1$ for this part, even if $D_0$ divides $N$ and exceeds one. For $N=1$ use their alternate unit and bound at the tested order, with the normalized factors just described. Henceforth take $N,D>1$.

Replace the earlier test unit by
$$
              V=t^{(1-D)/2}\frac{1-St^D}{1-St}.
$$
The two binomials are units since the respective orders $2eN,2eM$ have at least two distinct prime factors. Inversion fixes $V$. Pairing ratios of the $A_{l,j}$ with $V$ by Hilbert reciprocity gives a common bit for all $l,j$. As in Split four, $A_{l,j}$ agrees with the relative norm of $1+2cZ$ modulo four. The power of $t$ is a square. For either binomial $1-St^h$ the calculation (3)–(5) there reads the coefficient at $S^{e/2}$ of
$$
             c S^l z^j\,\frac{St^h}{1+St^h}
$$
modulo two, summed over primitive $M$th roots. This applies also to $h=D$, as $t^D$ remains nontrivial modulo two. **Its entire contribution vanishes.** Each primitive $N$th root has $\varphi(D)$ primitive lifts, an even number. The reduction of $c$ is independent of the lift.

More explicitly, modulo two $c$ is $S^{\delta e/2}$ for odd dyadic $c^2$, where $\delta=[c^2\equiv3\bmod4]$, or $S^{e/4}+S^{-e/4}$ when $v_2(c^2)=1$. In the first case put $E=e$, $k=e/2-l-\delta e/2\bmod E$. In the second put $E=e/2$, $k=e/2-l-e/4\bmod E$, combining the two terms by $(1+t^E)/(1+t^{2E})=1/(1+t^E)$. Use representatives in $[0,E)$. The extra constant in extracting exponent zero cancels between the two binomials. We get one bit $C$ with
$$
       \sum_{t\ \mathrm{primitive}\ M}\frac{t^{k+Dj}}{1+t^E}=C.       \tag{2}
$$
This is an identity over the algebraic closure of the binary field. For $a\ge3$, and also $a=2$ in the first case, $k$ runs through all odd residues below $E$ and $4\mid E$.

## 2. Filtering on the odd part

For primitive $N$th roots $x$ set
$$
             B_k(x)=\sum_{\rho\ \mathrm{primitive}\ D}
                       \frac{(x\rho)^k}{1+(x\rho)^E}.
$$
Writing $t=x\rho$ and varying $j$ shows that the sums of $x^j B_k(x)$ over primitive $x$ are constant $C$ at all unit frequencies. Choose a primitive $N$th root $\xi$. On indices $i\bmod N$ set the word to $B_k(\xi^i)$ at units, to $C$ at zero and to zero elsewhere. This insertion at zero makes the Fourier coefficients at the unit frequencies vanish.

Now apply the [Fourier filter](../sieve/split-four.md) using one difference of step a nonzero multiple of $N/p$ for each $p\mid N$. Each surviving Fourier mode is killed by one difference. At a unit input choose each singleton step to set its own coordinate to zero modulo $p$. For repeated primes use the fixed step $N/p$. If any prime is repeated, none of the corners can hit zero modulo $N$. If $N$ is squarefree the full corner hits zero. With $\mathcal H$ the $m$ subset products of $\xi^{N/p}$ for $p\in J$, we obtain
$$
     \sum_{\eta\in\mathcal H} B_k(x\eta)
       =\begin{cases}0&J\ne\varnothing,\\ C&J=\varnothing.\end{cases}       \tag{3}
$$
The same offsets work for every primitive $x$ and every available $k$. This last uniformity is essential.

## 3. Wrapping the dyadic index

First suppose all odd $k<E$ occur with $4\mid E$ and the right hand side of (3) is zero. Put
$$
  k_i=1-2Di+s_iE,\quad 1\le k_i<E,\qquad i=0,\ldots,m .
$$
Then $s_0=0$, $s_i=\lceil(2Di-1)/E\rceil>0$ for $i>0$. The increment $2D$ is chosen to remove the $D$th roots from one part of the formula. For any $y$ of order $N$, a finite geometric expansion gives
$$
 B_{k_i}(y)=y^{-2Di}\left(
 B_1(y)+\sum_{j=0}^{s_i-1} y^{1+Ej} [\gcd(1+Ej,D)=1]\right).           \tag{4}
$$
Indeed $((y\rho)^E)^{s_i}/(1+(y\rho)^E)$ differs from $1/(1+(y\rho)^E)$ by the first $s_i$ powers. Summing $\rho^{1+Ej}$ gives the stated indicator by the Ramanujan sum for squarefree $D$ reduced modulo two.

Multiply (3) by $x^{2Di-1}$ and set $X=x^E$, $\lambda_\eta=\eta^{-2D}$. We find
$$
 F_i(X):=\sum_{j<s_i}X^j[\gcd(1+Ej,D)=1]
     \sum_{\eta\in\mathcal H}\eta^{1+Ej}\lambda_\eta^i
    =\sum_{\eta\in\mathcal H} \lambda_\eta^i B_1(x\eta)/x .             \tag{5}
$$
Across the $m+1$ rows the right hand side is a sum of $m$ geometric sequences with fixed nonzero ratios. Apply the polynomial $\prod_\eta(T-\lambda_\eta)$ in the forward shift $T$ at row zero. The right hand side vanishes. The left hand side yields a polynomial in $X$ of degree at most $s_m-1$.

**Why this polynomial is nonzero.** At zero the left rows for $i>0$ are exactly $\sum_\eta\eta\lambda_\eta^i$, another sum with the same ratios. But row zero is empty, whereas the geometric sum there would be
$$
                    \sum_\eta\eta=\prod_{p\in J}(1+\xi^{N/p})\ne0.
$$
The shift polynomial has nonzero constant coefficient, so this single discrepancy survives. Since $x^E$ visits all $\varphi(N)$ primitive roots,
$$
                    E\varphi(N)\le E(s_m-1)<2mD.                      \tag{6}
$$

## 4. The remaining constant and the short lists

If $N$ is squarefree and $C=1$, then $B_k(x)=1$ for every available $k$. Take $u=1,1+E/2$, both odd. Comparing the two rows $u$ and $u-2D+sE$ by the same expansion gives
$$
    1+x^{2D}=x^u P_u(x^E),\qquad
    P_u(X)=\sum_{0\le j<\lceil(2D-u)/E\rceil}
                   [\gcd(u+Ej,D)=1] X^j .
$$
An empty or zero polynomial is impossible since $N>1$ is odd and coprime to $D$. Thus $\deg P_u<(2D-u)/E$. Squaring to eliminate $x^{E/2}$ gives
$$
                  P_1(X)^2+X P_{1+E/2}(X)^2=0
$$
on all primitive roots. The polynomial has constant term one and degree below $4D/E$. This gives $E\varphi(N)<4D$. Together with (6) and $2^a\le2E$ this proves (1) whenever the full list is available.

For $a=0,1$, and for $a=2$ with $v_2(c^2)=1$, keep just one row of (3). Each $B_k(x\eta)$ has common denominator $1+(x\eta)^{ED}$ within its lift sum, with numerator degree at most $ED-1$. Clearing the $m$ denominators gives degree at most $mED$. The rational function after subtracting the constant is nonzero as one sees by taking $x$ a primitive $D$th root. Only the term with $\eta=1$ and $\rho=x^{-1}$ has a pole, with nonzero numerator. All original inputs avoid every pole. Thus $\varphi(N)\le mED$, and $2^a E\le8$ in these cases.

## 5. Scope of the formal check

[JointBound.lean](JointBound.lean) uses Lean 4.24 Std's field interface. It proves the root bound by divided differences, constructs degree bounds via Horner evaluation and multiplication, eliminates arbitrary lists of geometric sequences, and proves that a discrepancy in just row zero gives the strict size bound. In JointBound.joint the list has length $m$, its entries are the $\lambda_\eta$, the sample points are $x^E$, and the natural parameter $s$ is $s_m-1$. JointBound.twoRows handles the squared elimination in §4 given the degree bounds and evaluation identities.

The passage from Lucas terms to Hilbert symbols, the changed test unit, Fourier projection, the geometric expansion and its instantiation in this field remain paper steps. The new proof has not been checked end to end in Lean. The interpolation step was checked separately from the finite cutoff enumeration. Neither estimate addresses the families with no such real split.
