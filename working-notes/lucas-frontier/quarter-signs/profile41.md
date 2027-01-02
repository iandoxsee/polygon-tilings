# A candidate completion of the 840-index calculation

**Draft for adversarial review.** The argument below, with [the arithmetic step](moving41.md), would give an odd prime of odd multiplicity at first occurrence outside the discriminant for every admissible integer Lucas pair at every index above 30. This conclusion depends on multiple paper arguments and computer-assisted steps. It is **not an end-to-end Lean result**. The last unconditional cutoff on this branch with that status is in [scale39](scale39.md).

Take nonzero coprime $P,Q\in\mathbb Z$, $D=P^2-4Q\ne0$, $U_0=0$, $U_1=1$, $U_{n+2}=PU_{n+1}-QU_n$, with every positive-index term nonzero. A witness at $n$ is an odd prime outside $QD$ first dividing at $n$ with odd valuation. Write $\alpha,\beta$ for the roots, $a=\alpha/\beta$ and $h=h(a)=\log\max(|\alpha|,|\beta|)$.

## Dependency ledger

1. [MinimalIndices](MinimalIndices.lean) reduces failure to squarefree indices or 28 repeated bases below 1,000. Use [arch40](arch40.md) for the tail starting at 1,500,000, and [parity40](parity40.md) for the intervening squarefree scan. The earlier [census](index-census.md) supplies the indices through 1,000. This leaves the 840 rows of [residual40.csv](residual40.csv) above 1,000. In 645 of them only nonreal roots remain. The other 195 need both signs of the discriminant.
2. [small41.cpp](small41.cpp) covers $h<4$ on all 840 rows. Since $e^4<55$, keep $0<P\le110$ by symmetry, $0<|Q|<3025$, $Q>55P-3025$. Use the same signed-square rejection as in [parity40](parity40.md#reproducing-the-scan). The candidate prime is unique, and reduction at an auxiliary prime congruent to one modulo four tests both signs. There were **169,834,560** successful index-pair checks, using primes through 457.
3. For $h\ge4$ the mixed-order comparison below works at **830 of 840** nonreal rows. The single-embedding comparison works at **175 of 195** outstanding real rows. Their unresolved sets have union of size **20**. [ledger41.csv](ledger41.csv) records the actual divisor $m$ for each success. A prior real proof is explicitly marked. In total 820 indices close here using those inputs.
4. Of the 20 rows, eight even indices through 2,000 already occur in the earlier census by its odd-support tables. For the other twelve use the [moving square-class calculation](moving41.md) at $N$ and $2N$ for six odd $N$. This exhausts the ledger. No density extrapolation or inference from one index to an index with an extra prime is used.

[Profile41.assemble](Profile41.lean) proves the final implication with the earlier coverage, tail, squarefree scan outside the 20, and six pairs as hypotheses. It uses the actual recurrence and minimal-index descent. That statement does not certify those four hypotheses. [Checks](profile41-checks.txt) include kernel replay and two computational implementations of the local tests.

## 1. One selected embedding

Use [OpenAI, Absolute spectral height inequalities](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) §10, especially (10.7), Theorems 10.2 and 10.9, Remark 10.8 and Corollary 10.10. Here is the precise specialization used in both comparisons. This is a proposed application of the preprint, which we take as input.

Let $F$ be a coefficient field of degree $f$ inside a totally imaginary Galois field $E$. Select the identity embedding of $F$ alone. Use a single mark $P_*$ with order profile $b(x)$ taking values 0,1,2, and finite flags defined over $F$. Write $R(I)=\int_I dx/x^2$, $R(b)=\int b(x)dx/x^2$. The stability test assigns $n_v w_v$ to each flag and spreads $R(b)/f$ over the $F$-conjugates of the mark. Here $n_v$ is local degree divided by global degree. Multiply (10.14) by $f$. The flag costs are then $f w_v h(\text{flag})$. The right side is bounded by
$$
 R(b)h(P_*)+\tfrac12 C_{P_*}(b)+\tfrac12\epsilon D_+(b)
 +\tfrac14 D_F R(b^2)+\tfrac12\sum_v n_v C_v^F,\qquad
 D_F=\log|\operatorname{disc}F|/f .                             \tag{1}
$$
Here $\epsilon=0$ for one embedding of an imaginary quadratic field and $1$ for a totally real field. The last two terms move the different and scalar contacts out of the local gains. The height in the mark term means the average for the selected conjugates. In the totally real calculation below we use the embedding-dependent metrics in Theorem 10.2 and Remark 10.8. More explicitly, in the proof of 10.9 retain the heights of $g^{-1}P_*$ for $g$ fixing $F$ instead of identifying them using a common real metric. The archimedean form bound in that proof is independent of those metrics. The resulting average has the stated split bound because the metric at each embedding depends only on its restriction to $F$.

We lower-bound the volume on the left by testing each frequency separately. Earlier conditions only restrict the kernel, as in (2.7). Write $\nu(p)=\log p$. In an integral flag coordinate with contact at least $c$ and first coefficient of valuation at least $d\le c$, the isolated contributions at $x$ are
$$
 I_1=\min(xw/2,c-xw/2),\qquad I_2=\min(xw,d,2c-xw).
$$
These are Lemma 2.4 in the selected component. For the relative frame the same elimination works using the component parameter $\xi_\tau$ and brackets from $A$. The ratios of the two brackets in the elimination belong to the component in the required orientation. Its evaluation ring is still $\mathcal O_{\mathbb C_p}$. The absolute first coefficient transfers with an extra nonnegative valuation $\nu(\mathfrak D_{F_v/\mathbb Q_p})$ by the parameter comparison (10.9) from the rational frame to $F$. Indeed the algebraic lift maps to the unique relative lift, and the discrepancy divided by $\xi_\tau$ acquires the factor $\xi_s/\xi_\tau$. We may therefore also use absolute lower bounds. Integral unramified coefficients over the completion of $F$ have integral relative lifts.

By (6.3), (6.17) and §10.2, for residual degree $f_p$ and ramification $e_p$ in the two Galois coefficient fields, the half-contact at a rational prime is
$$
 \frac{\log p}{2e_p}\sum_{j\ge1}\int b(x)b(x/p^{jf_p})\,dx/x^2.
$$
Only shifts agreeing on the residue embedding align. With one mark all cross terms in (2.3) are nonpositive. Thus $\tfrac12 C$ is at most the sum of $b_I^2 R(I)(\mathcal H(T_I)-2.414)/4$ over constant pieces, where $\mathcal H(T)=[T\log T-(T-1)\log(T-1)]/(T-1)$ and $T_I$ is the endpoint ratio.

## 2. Nonreal roots, both orientations over the primes of Q

Put $k=n/m\ge30$, $X=a^k/\zeta_m$ for a primitive label, $H=kh$. Use squarefree $n$ and $D<0$, hence $2h=\log Q$. As in [the quadratic change of variable](parity40.md), choose
$$
 r^2=1-X,\qquad w=(r-1)/(r+1),\qquad z^6=w,\qquad X=-4w/(1-w)^2 .
$$
Use $F=\mathbb Q(\zeta_6)$ and the mark $[z:1]$. The key change is to test both the six roots of unity and the two coordinate axes. The first set costs $\log2$ per unit of weight after multiplication by $f=2$. The axes are free. To limit the loss at inherited primes, use order one on the outer part of the band and order two only in the middle:
$$
 I=[0.225,1.55],\quad B=[0.53,1.24],\quad b=\mathbf1_I+\mathbf1_B,\quad
 R_2=R(B),\quad R_*=R(I)+R_2 .
$$

**Height.** We have $h_2(z)\le H/12+0.4$. Compare $[z:1]$ with $[-4w:(1-w)^2]$ pointwise. At infinity $t=|z|$ satisfies $|t^3-t^{-3}|\le2$, hence $1/1.35<t<1.35$. The excess log norm is $\frac12\log(t+t^{-1})-\log(2)/6$. At odd primes the excess is zero, and at 2 it is at most $\log(2)/6$, by comparing max norms separately for a unit and a nonunit.

**Active contacts.** For $p\mid Q$ put $u=k v_p(Q)$. At each of the two orientations of total weight $1/2$ we have $V(X)=\pm u$, with $V=\nu/\log p$.

* At a pole, $V(w-1)=u/2+V(2)$. Hensel at 1 for the sixth power map gives a sixth root near 1. Multiplication by the six roots of unity gives a target $\tau$ for $z$ with $V(z-\tau)=u/2-V(3)$. Set $c=(u/2-V(3))\log p$ and take weight $c$.
* At a zero, $z$ or its inverse has valuation $(u-2V(2))/6$. Take the corresponding axis, $c=(u-2V(2))\log p/6$ and weight $1.4c$.

Stability holds even if the mark has small degree. The sum of flag weights is at least $H/2+1.4H/6-\log(3)/2-1.4\log(2)/6$. Each axis receives at most $1.4H/6$. A single sixth root receives at most $h_2(z)+\log(2)/2$ by the determinant product formula. The mark differs from every flag and has mass at most $R_*/2<2.5$. Each bound is below half the total for $H\ge120$.

For $t=1,1.4$ put
$$
 M(t)=\int b(x)\min(tx/2,1-tx/2)\,dx/x^2,\qquad
 U=M(1)-\log2,\quad V_0=M(1.4).
$$
With perfect first coefficient the net contribution is $Uc$ or $V_0 c$. For $p\ge5$ the local extensions are tame and the derivative loss is at most $\log p$ by [the local different bound](audit40.md). If $\delta=\log p/c$, the loss after integration is bounded by
$$
 c\int_0^\infty(\delta-|1-tx|)_+\,dx/x^2
 = -ct\log(1-\delta^2)\le ct\delta^2/(1-\delta^2).
$$
Only the second layer loses anything. Using $\delta=2/u,6/u$ respectively and $\sum_{p\mid Q}v_p(Q)\log p=2h$, the sum after division by $R_2$ is at most $11h/k$. This uses $u\ge k\ge30$ and $1/v_p(Q)\le v_p(Q)$.

**Other costs.** At 2 the local ramification index has 2-part at most 8 from $a,r,z$, since $m$ is squarefree and the sixth roots of unity are unramified there. At 3 the 3-part is at most 3. Use only these local fields. Thus the absolute first-coefficient losses at 2 and 3 are at most $4\log2,2\log3$, also on the inactive charts. These allowances still cover the contact reductions at active places. Indeed at a pole the sixth root near 1 is already in the field of $r,\zeta_m$ over $\mathbb Q_p$ and $a$ is locally rational. The extra roots of unity give at most tame ramification at 3, so the loss there is at most $\log3$, leaving room for $U\log3/R_2$. At the zero over 2 one can instead charge the full $4\log2$ plus $V_0\log2/(3R_2)$, since the opposite pole over 2 has ramification index of 2-part at most two and loses at most $2\log2$. Average the two orientations.

Outside $6Q$, inactive places cost only on the second layer. For $p\mid m$ pay at most $\log p$. For $p\mid D$ away from $m$ pay $\frac12\log p$ if $m>1$, since $a$ reduces to 1 and $1-X$ is a unit. For $m=1$ allow $\frac34\log p$ as in parity40. At other primes $1-X$ has integral valuation. If even, the square root is unramified and the unit $w$ has an unramified sixth root. If odd, the different costs at most $\frac12\log p$. Write $J$ for the weighted log support of these odd valuations, excluding $6mQD$. This is where the evenness assumption enters.

**Constants.** Only shifts by 4 and 3 enter the contact sum, with $e_p=1,2$ respectively. The different cost is $(R(I)+3R_2)\log(3)/8$. The [rational calculation](profile41.py) gives
$$
 \frac{U/2+V_0/6-R_*/12}{R_2}>0.119274,\qquad
 \frac{0.4R_*+\tfrac12 C+\text{different}+\text{half-contact}}{R_2}<1.4 .
$$
Using $|D|\le4Q$ in (1), $m'=m/\gcd(m,6)$ and $\Delta=1$ for $m>1$, $1.5$ otherwise, gives
$$
 0.119kh \le J/2+\Delta h+\log m'+8+11h/k .                 \tag{2}
$$
At failure [the order argument](parity40.md#what-remains-of-the-odd-support-under-failure) bounds $J$ by $\sum_{q\mid k,\ q\ {\rm prime}}(kh/q+\log2)$ since $\gcd(m,k)=1$. The ledger tests strict contradiction at $h=4$, which persists at larger heights by linearity. There is no angular lower bound in this calculation.

## 3. Real roots with individual cyclotomic labels

Use $m\mid\gcd(n,30)$ and $k=n/m\ge30$. For each primitive label write $X=a^k/\zeta_m$ and $z^{30}=X$. Use $K=\mathbb Q(\zeta_{30})$, $F=K^+$ and the flag coordinates of [cover40](cover40.md). This time the cost has no term growing with the degree of the large field and no rotation condition. Put
$$ P_0=\begin{pmatrix}1&\zeta_{30}\\1&\zeta_{30}^{-1}\end{pmatrix}. $$
The mark is $(z,1)P_0$ and the flags are $(t,1)P_0$ for $t\in\mu_{30}$, defined projectively over $F$. At each archimedean embedding use the norm obtained by right multiplication by the embedded $P_0^{-1}$ scaled by $|\det P_0|^{1/2}$ at that embedding. The Gram matrix is real and independent of the lift of the embedding of $F$, since conjugation exchanges the two rows. The determinant has absolute norm one. Thus the mark height averaged in (1) is at most $kh/30+\log(2)/2$ and each flag height is $\log(2)/2$. At finite places the determinant is a unit.

For this label let $C$ count the weighted log valuations of $X-1$ at primitive primes of rank $n$ occurring at least twice. At such places $p\nmid30mQD$, choose weight equal to that valuation. The flag reducing to the mark has this contact, and the relative derivative allowance is half the contact by unramifiedness. At inactive places the total possible first-coefficient loss is bounded by
$$ D_0\le h+\tfrac32\log2+\log30 . $$
Indeed the local proof in [cover40](cover40.md#local-estimates) applies with a small change. Recover the integral orientation of $z$ by the **thirtieth** power equation from the corresponding orientation of $a^k/\zeta_m$. The root of unity already belongs to $K$, unramified over $F$ at all finite primes. It has an integral relative lift. At $p\mid Q$ the selected $a$ is locally rational and $V(z)\ge k/30$. Here the local field generated by $K$ and $z$ has $v_p(e)\le v_p(30)$ because $K$ is tame and the Kummer extension over it has degree dividing 30. Consequently the absolute jet bound $V(\partial z)\ge V(z)-1-v_p(e)$ suffices. This replaces the old $\log(30m)$ by $\log30$.

Take order two on $[a_0,b_0]$, $b_0=1.9$, $a_0b_0=3/16$, $R=1/a_0-1/b_0$, $Y=2-2/b_0$. Each flag receives at most $kh/30+\log2$ by the determinant bound, and any mark line at most $2R/4$. The mark cannot coincide with a flag. If either bound exceeds half the total mass, $C$ is already smaller than the claimed bound below. Otherwise (1) applies. At the active places the isolated integral less the flag fee $4\log(2)/2$ per unit weight is $Y$ per unit weight, by integrating $\min(x,1/2,2-x)$.

Write $q=a_0/b_0$, $T=1/q$, and $F_0(t)=t\log t$. After dividing (1) by $R$, the archimedean contribution beyond the mark height is at most
$$
 \mathcal H(T)-2.414+
 \frac{F_0(2)-2F_0(1+q)+F_0(2q)}{2(1-q)} .
$$
The different adds $\log(1125)/4$. The contact terms add $2(\log p)(1/l-q)/(e_p(1-q))$ for $(p,e_p,l)=(2,1,16),(3,2,9),(5,4,5)$. These are all the aligned shifts smaller than $T$ by the residue orders modulo 15 up to sign away from 15 and the local factors at 3 and 5. Including the constant part of $D_0$ and the mark norm gives less than $5.5$. Thus
$$ C\le (R/Y)(kh/15+h+5.5)\le 0.6761kh+10.15(h+5.5). $$
This comparison also covers the case where the chosen thirtieth root is already in the small field.

At failure, sum over all primitive labels as in [arch40 §2](arch40.md). Exactly one label counts each primitive valuation at each place. Put $W=2^{\omega(n)-1}$ and $p_0$ the smallest prime of $n$. The resulting necessary inequality on the real rows tested here is
$$
 \varphi(n)h-W\log p_0-\log n
 \le \varphi(m)(0.6761kh+10.15(h+5.5)).                     \tag{3}
$$
For clarity, invert the real ratio to modulus below one. For positive ratio pair the Möbius product on the smallest prime, so each paired geometric sum lies between 1 and $p_0$ and at most $W/2$ appear as denominators. For negative ratio change the conductor to $2n$ for odd $n$, $n/2$ for even $n$. For odd $n$ the resulting loss is at most $W\log2$. For even $n$ it is at most $(W/4)\log p_1$, with $p_1$ the smallest odd factor. Every even row using (3) here has $p_1\le7$, checked in the script. The old-prime factor costs at most $\log n$ as in [arch40 §1](arch40.md). The strict reverse of (3) at height 4 persists at all greater heights.

## 4. How to check and how to try to break the argument

Run from the quarter-signs directory with the sibling sieve sources present. The programs use Python 3, SymPy and a C++17 compiler.

~~~sh
python3 profile41.py
python3 audit-profile41.py
g++ -O3 -std=c++17 small41.cpp -o /tmp/lucas-small41
/tmp/lucas-small41
python3 central41.py
sh check-moving41.sh
~~~

The first program writes the ledger from rational intervals. The audit uses quadrature as a diagnostic, checks the indicated divisors using separate formulas and calls the earlier inventory. The modular calculation is a separate exhaustive signed-square rejection on a finite box. For the Lean replay use the project environment with MinimalIndices on the search path.

~~~sh
out=$(mktemp -d)
lean -o "$out/Profile41.olean" Profile41.lean
LEAN_PATH="$out:$LEAN_PATH" leanchecker -v Profile41
~~~

The highest priority checks are the use of a single embedding with the relative jets and the split metrics, the regulator comparison in [moving41](moving41.md), and the starting and global division arguments in the previous geometric work. The two local computations share that mathematics. The old tail and earlier census also need independent verification before treating the assembled claim as established.
