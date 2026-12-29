# An angle test at every repeated level of a returning prime

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers, $\Delta=P^2-4Q<0$, and assume the quotient of the roots $\alpha,\beta$ of $X^2-PX+Q$ is nontorsion. Take $P>0$ by alternating signs. Put
$$
 U_j=(\alpha^j-\beta^j)/(\alpha-\beta),\qquad V_j=\alpha^j+\beta^j .
$$
A witness is a prime which first divides the sequence $U$ at the stated index, avoids $\Delta$, and occurs there to odd order.

**Proposed theorem.** Write $n=N$ or $2N$ for $N$ odd, and $n=N$ for $4\mid N$. Suppose
$$
 N=hq^e,\quad q\text{ the largest prime},\quad q\text{ odd},\quad
 e=v_q(N)\ge2,\quad h>1 .
$$
Assume $PQ$ is even **or** $9\mid N$ (see §6 for a further alternative). Suppose $q$ occurs to odd valuation in the homogeneous factor $C_n=\Phi_n(\alpha,\beta)$. This is the returning-prime case. Let $a$ be the product of the distinct odd primes of $h$ (possibly 1), and set
$$
 L=\begin{cases}a&N\text{ odd},\\4a&4\mid N.\end{cases}
$$
If a witness is missing, then **for every positive divisor** $v\mid N/(Lq^2)$,
$$
 \operatorname{sgn}(U_{qv}/U_v)=\epsilon,\qquad
 \operatorname{sgn}(V_{qv}/V_v)=1,\qquad
 \epsilon=(-1)^{(q-1)/2}. \tag{1}
$$

In particular this holds along all $v=1,q,\ldots,q^{e-2}$. Write $\theta=\arccos(P/(2\sqrt Q))$. When $\epsilon=1$, the angles $qv\theta$ and $v\theta$ must be in the same quadrant. When $\epsilon=-1$, reflect $v\theta$ in the horizontal axis first. At $v=1$ this already fixes the quadrant of $q\theta$. There is no bound on the number or multiplicities of the other primes.

**Example.** For $P=147,Q=63338,q=101161$, the first zero modulo $q$ is at 9. The primes of $P,Q,-\Delta,U_3,V_3$ are all squares modulo $q$. But $U_q,V_q$ are both negative and $q\equiv1\bmod4$. The test gives a witness at $9q^2=92101931289$. Indeed $q$ divides $C_{9q^2}$ exactly once. In an unramified completion at $q$, the ratio has order 9 on reduction. Raising its ninth power to $q$ increases the valuation of its difference from one by exactly one each time, by binomial expansion. Taking the quotient of successive terms and removing the unit factors of smaller order gives the assertion. The [integer check](audit_return.py) uses repeated squaring for the signs.

![The example lies in the third quadrant although a failure requires the first.](return-quarters.svg)

The observation complements the [earlier residue argument](two-routes.md). In particular when $q\equiv1\bmod4$, a Legendre symbol at $q$ alone cannot distinguish the two signs of an integer. We extract the signs by adding crossing counts over a half set of multipliers. We do not assume that the unit signatures span the entire sign space. The hypothesis on $C_n$ is essential to the proof. Only the case $PQ$ even is used through §4.

## 1. A projection that kills every even function

Use bits in $\mathbb F_2$. Put $G=\mathbb F_q^\times$, $b=(q-1)/2$, $H(x)=[x\bmod q>b]$ and let $\lambda$ be the Legendre bit. Choose a nonsquare $d\in G$. Define
$$
 \mathcal P f(x)=\sum_{u\in G}H(u)f(ux),\qquad
 \mathcal C f(x)=\mathcal P f(dx)+\mathcal P f(x).
$$
If $f(-x)=f(x)$, the sum $\mathcal P f$ is constant. Its arguments take exactly one member of each opposite pair, so $\mathcal C f=0$. Also $\mathcal C\lambda=b\bmod2$.

For any table $A$ with $\mathcal P A(x)=\lambda(x)+\text{constant}$ we have $\mathcal C A=1$. Thus if a sum of translates $A(ix)$ agrees with an even function, the number of translates must be even. If it agrees with $\lambda(x)$ plus an even function, their number has parity $b$. Repetitions count. This is the entire projection argument.

## 2. Arithmetic inputs and the table

Let $\xi_m=\zeta_m+\zeta_m^{-1}$ for compatible roots of unity $\zeta_m=e^{2\pi i/m}$. In $K_N=\mathbb Q(\xi_N)$ take $B=P^2-2Q\mp Q\xi_N$ with minus for $n=N$. Its norm is $C_n$ by pairing inverse roots. Write $\rho=\theta/\pi$ for $n=N$ and $\rho=1/2-\theta/\pi$ for $n=2N$. Set $k=\lfloor N\rho\rfloor$. The negative real embeddings give a prefix through $k$ or its complementary suffix, respectively.

We use the [cyclotomic comparison](comparison.md), the [order argument](compression.md#arithmetic-inputs) and the [projection to smaller fields](descent.md#2-what-removing-a-prime-does). Here are the details of their scope. At a divisor prime $\ell$ of $C_n$, the reduced ratio has exact order $n/\ell^{v_\ell(n)}$, dividing $\ell\pm1$ by Frobenius. Primes of $Q$ are excluded by reduction of the homogeneous polynomial. Two cannot occur since the odd part of $n$ is divisible by $q^2$. Only $q$ can occur among index primes. Every other divisor prime is new with the same valuation in the term by the exact order, and avoids $\Delta$. There is only one place over any divisor prime at which $B$ vanishes, of residue degree one since $\xi_N$ generates the full ring of integers and its reduction is specified. Hence at failure the only odd valuation of $B$ is at a single place over $q$.

For positive odd $r$ prime to $m\mid N$ test the unit $E_r(\zeta_m)=\zeta_m^{(1-r)/2}(1-\zeta_m^r)/(1-\zeta_m)$. At the old place its symbol depends only on $r\bmod 2(m/q^{v_q(m)})$ when that cofactor is greater than one, since $\zeta_m$ reduces to that order. At $m=q$ the symbol has bit $\lambda(r)$. To handle the dyadic places choose a reference congruent to $B$ modulo four. First let $PQ$ be even. These references are totally positive.

* For $P$ even use $2+\xi_N$ or $2-\xi_N$ with the matching coefficient. Both are units, by $\Phi_N(1)=\Phi_N(-1)=1$ in these mixed conductors. For $4\mid Q$ use 1. There is no reference bit in these cases.
* For $Q\equiv2\bmod4$ use $5-2\xi_N$. At $m=N$ the [inverse formula](compression.md#arithmetic-inputs) gives reference bit
$$
 J(r)=\sum_{w\mid\operatorname{rad}N}
 [2(r^{-1}\bmod (N/w))>N/w].
$$
Here $N/w>2$. At the proper levels below the reference bit is zero. Removing a copy of a repeated prime with a copy still present makes the relative trace of $\xi_N$ zero, so the relative norm of the reference is 1 modulo four. This holds also on removing a 2 while the lower conductor is still divisible by four, since the two lifts have opposite cosines. The relative norm is totally positive, so reciprocity gives zero reference bit against lower units.

In each case the quotient by the reference is 1 modulo four at two. Its local symbol against units is trivial there by the unramified quadratic criterion. Thus for $m=N/v$ as in (1), and also for $m=q$, the real sum
$$
 \sum_{j\in\mathcal J}
 \left(\lfloor rj/m\rfloor+\lfloor j/m\rfloor\right),\qquad
 \mathcal J=\{1\le j\le k:(j,N)=1\},
$$
equals the old bit plus the indicated reference. For $m=q$ first remove a repeated $q$, if needed for the reference. In the suffix case the full sum vanishes at mixed odd levels by the [permutation sign argument](descent.md#4-an-endpoint-is-impossible-with-two-repeated-primes), and at level $q$ by the even relative degree $\varphi(h)q^{e-1}$.

Put $A(z)=\#\{j\in\mathcal J:j\equiv z\bmod q\}\bmod2$. The lower equation at $q$ gives
$$
 \mathcal P A(x)=\lambda(x)+\text{constant}. \tag{2}
$$
Indeed $H(y/2)$ is the parity of the least positive residue of $y$. The lower summand at odd $r$ has parity $H(rj/2)+H(j/2)$. Reindexing $u x=z$ in $\mathcal P$ gives (2).

## 3. Two lists of crossings at every level

Fix $v$ in (1) and put $m=N/v$, $M=m/q$. Thus $M$ is a multiple of $aq$ at odd $N$, and of $4aq$ otherwise. Set $R=1+tM$ for positive even lifts $t$ of units modulo $q$, and $x=-1/t\bmod q$. Use also
$$
 R'=\begin{cases}
 2R+m & N\text{ odd},\\
 R+m/2 & 4\mid N .
 \end{cases}
$$
These are odd units modulo $m$. At the old place each family has a constant bit because the cofactor of $q$ in $m$ divides $M$ and the steps are even multiples of that cofactor.

Both reference functions are even in $x$. Only $m=N$, $Q\equiv2\bmod4$ needs a check. Since $N\mid M^2$, the inverse of $R$ is $1-tM$. The summands of $J$ with $q\mid w$ are constant. For $q\nmid w$ the upper-half bit is $H(-wt)$ since $M/w\ge q$ and the offset one cannot cross the midpoint. Negating $t$ flips each such bit. The number of them is even because there is another prime besides $q$. For odd $N$, the inverse of $R'$ is the modular half of that of $R$. Its bit is the parity of the previous inverse residue. For $q\nmid w$ the residue is $1+(-wt\bmod q)M/w$ with $M/w$ odd, so negation again flips every such bit. For even $N$, the inverse is $R^{-1}+N/2$. This flips precisely the bits with $w$ odd, independently of $t$.

The $R$ equation now says, up to an even function of $x$,
$$
 \sum_{\substack{1\le i\le qv\rho\\ q\nmid i}} A(ix)=\lambda(x). \tag{3}
$$
Indeed $\lfloor Rj/m\rfloor$ starts with $\lfloor tj/q\rfloor$, whose total is $\lambda(x)$ up to a constant by (2). Each height $i$ adds the class $j\equiv ix\bmod q$ from $iM$ through $k$. At a complete block of length $aq$ for odd $N$, or $2aq$ for even $N$, each nonzero class has the same number of allowed positions. Thus the starting point changes each count only by a constant. We take the real upper endpoint $N\rho$ throughout.

Add the two slope equations for odd $N$. For even $N$ take the $R'$ equation alone. In both cases, up to terms independent of $t$, the varying floors are
$$
 \lfloor Rj/m\rfloor+\lfloor 2Rj/m\rfloor.
$$
For even $N$ use $j$ odd and $\lfloor z+1/2\rfloor=\lfloor2z\rfloor-\lfloor z\rfloor$. The two base sums involving $t,2t$ cancel up to a constant by (2). Even heights in the second floor cancel those in the first. Hence up to an even function,
$$
 \sum_{\substack{i\text{ odd},\ 1\le i\le 2qv\rho\\ q\nmid i}} A(ix/2)=0. \tag{4}
$$
For even $N$ each start $iM/2$ is a block boundary. For odd $N$ it is a block midpoint. In that case the correction table for nonzero classes counts units through the first half of a block. Opposite entries sum to the full count $\varphi(a)$ by reflection. This is even since $a>1$ for odd $N$. So every midpoint correction is even as a function of $x$. If a half-integral start lies strictly between $k$ and $N\rho$, the contribution is empty. Counting through $k$ and subtracting the positions before that start still gives zero. This explains the use of real endpoints in (4).

## 4. Reading the signs

Apply §1 to (3) and (4). The two list lengths are
$$
 \lfloor qv\rho\rfloor-\lfloor v\rho\rfloor,\qquad
 \lfloor qv\rho+1/2\rfloor-\lfloor v\rho+1/2\rfloor.
$$
Their parities are $b$ and zero. These are exactly the sign comparisons for the sine and cosine, respectively. At $n=2N$, $v$ is odd and replacing $\theta$ by $\pi/2-\theta$ interchanges sine and cosine with a relative sign $(-1)^{v(q-1)/2}=\epsilon$ in each quotient. This gives (1) in both conventions.

## 5. Both coefficients odd when $9\mid N$

Here $B$ is a dyadic unit because the odd part of $N$ exceeds 3. In the sign comparison take $R_0=-1\pm\xi_N$ with coefficient matching $B$ modulo four. This is a unit. At a prime above $\ell$ dividing it, a primitive $N$th root would reduce to a root of $X^2\pm X+1$, hence have order dividing 6. For $\ell\ne3$ that is impossible since $9\mid N$. For $\ell=3$ it requires the part of $N$ prime to 3 to divide 2, impossible with our mixed support and $4\mid N$ in the even case.

Thus at all levels the only added bits come from negative real signs of $R_0$. These signs are a prefix through $N/3$ or a suffix beyond $N/6$, since they compare $2\cos(2\pi j/N)$ with $1$ or $-1$. Write the suffix as a sum of prefixes, including the full prefix through $N/2$. Each such endpoint is a block boundary or midpoint for odd $N$, and a block boundary for even $N$. Indeed $N/(aq)$ is divisible by 3, and also by 4 for even $N$. Endpoints at integers never contribute a unit there.

For any of these prefixes the associated table $A_0$ is even by the block and midpoint calculations of §3. Thus $\mathcal P A_0$ is constant, leaving (2) unchanged. In §3 the base sums coming from this prefix are constant by the same observation. The additional translated tables and midpoint corrections are all even. Therefore the two equations modulo even functions and the conclusion (1) are unchanged. This extension does not assert that the reference signatures vanish at arbitrary slopes.

**A consequence at three.** At $N=4\cdot3^e$, $e\ge2$, the returning-prime case is impossible under failure for *all* the coefficient classes above. Indeed (1) would put $3\theta$ in the fourth quadrant, while $0<3\theta<3\pi/2$. This conclusion uses the odd valuation hypothesis. It leaves the case without that local contribution open by this argument.

## 6. More odd coefficients by averaging over odd order

We may replace the condition on $PQ$ and $9\mid N$ with
$$
 \sum_{\substack{s\mid h\\ s\text{ prime},\ s>3}}
 \frac{1}{2^{v_2(\operatorname{ord}_q(s))}}\ \ge\ \frac12. \tag{5}
$$
In particular when $q\equiv3\bmod4$ just one other prime greater than three suffices. We need only discuss $PQ$ odd. The reference $R_0$ from §5 is again a unit, since at least one of two distinct primes greater than three survives removal of any single characteristic from $N$.

Let $W$ be the 2-part of $q-1$, let $U\subset G$ be the subgroup of odd order $(q-1)/W$ and write $\mathcal T f(x)=\sum_{u\in U} f(ux)$. This commutes with all translations, $\mathcal P$ and $\mathcal C$. It preserves constants and $\lambda$ since $U$ has odd size and consists of squares. We show that $\mathcal T A_0$ is even for each of the reference prefixes in §5. The full prefix is already even by the block calculation.

For the other endpoints $N/c$, $c=3,6$, put $S=\{s:s\mid h,\ s>3,\ s\text{ prime}\}$ and remove all their powers to obtain $N_0$. Let $F(z)$ be the residue-count table up to $N_0/c$, filtering for coprimality to $N_0$. Use strict upper endpoints here. If the endpoint is integral, it is a multiple of $q$, so nothing changes. Inclusion-exclusion for the primes in $S$ gives one term for each $w\mid\prod_{s\in S}s$ with argument $z/w$ and endpoint $N/(wc)$. Its length is $N_0/c$ multiplied by an integer prime to 6. Complete blocks of $N_0$ give constants independent of the nonzero residue. The remaining cutoff is either $N_0/c$ or its reflection, giving $F(z/w)$ or $F(-z/w)$ up to constants. Consequently with $T_s f(x)=f(sx)$,
$$
 (1+T_{-1})\mathcal T A_0
 =\left(\prod_{s\in S}(1+T_{1/s})\right)
 (1+T_{-1})\mathcal T F.
$$

The rightmost symmetrized function lives on the cyclic quotient $G/\langle U,-1\rangle$ of order $W/2$. For a generator shift $T$ there, $(1+T)^{W/2}=0$ in characteristic two. If the 2-part of the order of $s$ is $d_s\le2$, its factor already vanishes. Otherwise the shift has order $d_s/2$ on the quotient, hence its exponent with respect to $T$ is divisible by $W/d_s$. Its difference from the identity is divisible by $(1+T)^{W/d_s}$ by repeated squaring. Condition (5) makes the product zero.

Apply $\mathcal T$ to the sign equations **after expanding the crossings**. The reference prefixes can have nonconstant base sums before averaging. After averaging their tables are even, so their projected base sums are constant by §1 and their other contributions are even by §3. Equation (2) now holds with $\mathcal T A$ in place of $A$, and the same replacement in (3) and (4) proves (1). This argument does not require the reference signs to vanish individually.

[The reference audit](audit_reference.py) checks 702 projected cutoffs, including 38 where no single prime supplies (5). All 702 input tables fail evenness before averaging.

## Checks

[HalfProjection.lean](HalfProjection.lean) verifies the half-set argument, including the parity conclusion given the table contrast and evenness of the residual function. It does not verify the number-field comparison or the crossing formulas. With the project dependencies installed, run from this directory

~~~sh
set -o pipefail
(cd ../../lean && lake env lean ../lucas-frontier/sieve/HalfProjection.lean) | diff - half-projection-lean.txt
~~~

[Recorded axiom output](half-projection-lean.txt). The [Python audit](audit_return.py) checks both crossing identities with the actual base sums, so it still tests the counting step when the lower law is false. It compares 2,241 cases, including 1,327 proper levels and 504 that pass a whole period. It checks both parity conclusions in the 230 cases meeting the lower law after projecting the real sums. It also verifies the signs and first occurrence in the example. These are finite checks.

The inputs are quadratic Hilbert reciprocity and standard cyclotomic facts as in the linked comparison papers, and the [Lenstra–Granville inverse computation](seven.md#an-existing-inverse-formula). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, formalization and checks. External review is pending.
