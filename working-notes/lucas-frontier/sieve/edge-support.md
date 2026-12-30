# Keeping the collisions in the edge test

**Proof draft.** Take a composite squarefree $N>30$ prime to six. We extend the [four-edge argument](edge-cycle.md) to the full support, at dyadic depth exactly three. Two trace labels can now coincide after reduction at a conductor prime. We keep one unknown bit for that prime. The same bit governs every collision there.

A second change is to allow a larger step than doubling. This makes a weaker sign computation useful, even when the sign vectors do not distinguish adjacent powers of two. Both ideas apply to the centers $2,-2,1,-1,\infty$.

![The first four steps at 655 force an inconsistent overlap row.](edge-support.svg)

## 1. The obstruction

Let $K=\mathbb Q(\zeta_N)^+$, $\eta_i=\zeta_N^i+\zeta_N^{-i}$ and $\sigma(\eta_i)=\eta_{2i}$. Write $\operatorname{ord}_D(x)$ for order **modulo signs** at $D$, and $r=\operatorname{ord}_N(2)$. Fix $z\in\mathbb Q$. For a finite center $z_0\in\{2,-2,1,-1\}$ put $A_i=1/(z_0-\eta_i)$ and $w=z-z_0$. At infinity put $A_i=-\eta_i$, $w=1/z$. In every case put $T_i=1+w A_i$ and assume $v_2(w)=3$.

Fix $b\ge1$, $\rho=\sigma^b$, $\tau=\rho^2$, $s=\operatorname{ord}_N(4^b)$. Write
$$
 g_j=\operatorname{Tr}(A_1\tau^j A_1\bmod2),\qquad 1\le j<s,
$$
with trace from the full algebra $\mathcal O_K/2$ to $\mathbb F_2$.

**Theorem.** If $\rho T_1/T_1$ is square in $K$, then for some bits $C,D,\epsilon_\ell$,
$$
 g_j=C+jD+
       \sum_{\ell\ {\rm retained},\ d_\ell\mid j}
                  (j/d_\ell)\epsilon_\ell,\qquad sD=0.                 \tag{1}
$$
Here for each prime $\ell\mid N$ write $M_\ell=N/\ell$ and
$$
 t_\ell=\operatorname{ord}_{M_\ell}(2^b),\qquad
 d_\ell=\operatorname{ord}_{M_\ell}(4^b).
$$
Retain $\ell$ only when it satisfies the following four conditions.
$$
 \ell\equiv3,5\bmod8,\qquad \operatorname{ord}_{M_\ell}(\ell)\text{ odd},
 \qquad t_\ell\text{ even},\qquad s/d_\ell\text{ even}.
$$
In particular an inconsistent binary system rules out the square ratio without any other field hypothesis. One can use just $1\le j\le s/2$ since both sides are symmetric under $j\mapsto s-j$.

## 2. Why one extra column per prime suffices

Choose $v^2=\rho T_1/T_1$ in $K$ and put
$$
 u_i=\prod_{h=0}^{2i-1}\rho^h v,\qquad u_0=1.
$$
Use $i$ as an exponent in $\mathbb Z/s$, so the associated trace label is $4^{bi}$. Then $u_i^2=\tau^i T_1/T_1$ and $u_i\equiv1\bmod4$ at every dyadic place. Indeed $v$ is $1$ or $-1$ modulo four at each place and $\rho$ fixes each such place. Thus $u_s=1$ and $u_{i+j}=u_i\tau^i u_j$.

On a closed walk of even length with no step zero, multiply $(u_i+u_{i+j})/2$ over all edges $i\longrightarrow i+j$, and call the product $U$. The [binary expansion of the edge product](edge-cycle.md#the-binary-trace) gives
$$
              N_{K/\mathbb Q}(U)\equiv1+4\sum_{\rm steps} g_j\bmod8. \tag{2}
$$
For clarity, $u_i=1+4x_i$ locally, $x_i\equiv \tau^i A_1 + A_1\bmod2$. Each visit contributes $x_i+x_i^2$ of trace zero, each edge contributes $x_i x_{i+j}$, and the common translation by $A_1$ disappears for a closed walk of even length. Repeated visits are allowed.

All $A_i$ are units. For the finite centers this follows by factoring $2\pm\eta_i$ and $1\pm\eta_i$ into cyclotomic factors, using $\Phi_N(1)=1$ and $(N,6)=1$. At infinity use $1+\zeta_N^{2i}$. At odd places away from $N$ all pairwise differences are units as well. There $U$ has even valuation by the [cut argument](edge-cycle.md#odd-valuations). In detail, for $\nu(w)>0$ the $u_i$ reduce to signs, with each change contributing $\nu(w)$ and other edges zero. For $\nu(w)\le0$, put $c=\nu(w)-\nu(T_1)$. Both the sum and difference on each edge have valuation at least $c/2$, and their product has valuation $c$, so every edge contributes the same integer.

Now fix $\ell\mid N$ and a place $\mathfrak l$ above it, with integer valuation $\nu$. The difference of the two $A$'s on a step $j$ has valuation one if $d_\ell\mid j$, zero otherwise. Indeed the difference of traces factors up to a unit as $(1-\zeta_N^{i_1-i_2})(1-\zeta_N^{i_1+i_2})$ for the two labels. The reduced root has exact order $M_\ell$, so at most one factor vanishes, and if so its root has order $\ell$. The full field has ramification index one over $K$ there since inversion acts nontrivially on the other roots of unity.

All the $u_i$ are units at $\mathfrak l$. Only $\nu(w)=0$ needs care. In that case positive valuation of $T_i$ requires $z$ congruent to $\eta_i$, and its valuation is then exactly one. To see this, write $\zeta_N^i=\xi\lambda$ where $\xi$ has order $M_\ell$ and $\lambda$ order $\ell$. The difference
$$
 \eta_i-(\xi+\xi^{-1})=(\lambda-1)(\xi-\lambda^{-1}\xi^{-1})
$$
has valuation one, whereas $z-(\xi+\xi^{-1})$ lies in an unramified field and has valuation a multiple of $\ell-1$ or infinity. This proves the assertion at every center. The numerator and denominator of $u_i^2$ have the same valuation parity, so their values in $\{0,1\}$ must agree.

Consequently a collision edge contributes an extra one to its valuation precisely if $u_{i+j}/u_i$ reduces to $-1$. For $\nu(w)>0$ the baseline is $\nu(w)$ at every sign change, summing to even parity. For $\nu(w)\le0$ the baseline is zero. In fact, at a place where all the relevant $T$'s have valuation one, every step is a collision and the product of sum and difference has valuation $1-1=0$, so both are units. Exclude such places from the sign count below. This subset of places is stable under $\tau$. At the remaining places with $\nu(w)\le0$ the product of sum and difference has valuation exactly the collision indicator.

At the places still being counted, for a collision write $j=md_\ell$. The automorphism $\tau^{d_\ell}$ lies in inertia at $\ell$ because it fixes the other prime components up to a common sign. Thus $u_j$ reduces to the $m$-th power of the sign of $u_{d_\ell}$ there. For an edge starting at $i$, the quotient $\tau^i u_j$ merely permutes places over $\ell$. The contribution to the **rational norm** is therefore $m$ times a fixed bit, obtained by summing the negative signs weighted by residue degrees. It is zero when those degrees $\operatorname{ord}_{M_\ell}(\ell)$ are even. If $s/d_\ell$ is odd the sign itself is positive by $u_s=1$. If $t_\ell$ is odd, then $d_\ell=t_\ell$ and $u_{d_\ell}=V\rho^{t_\ell}V$ with $V=\prod_{h=0}^{t_\ell-1}\rho^h v$. Here $V$ is a unit reducing to a sign since $V^2=\rho^{t_\ell} T_1/T_1$ and $\rho^{t_\ell}$ acts by inertia. Thus this contribution also vanishes.

Apply the quadratic character of two on odd rationals to (2). Signs and squares disappear, and only primes $3,5\bmod8$ contribute. It follows that the sum of the corrected $g_j$ vanishes on every even-length relation of steps. All odd-length relations, if any, must have the same sum by concatenation. Subtract this common bit $C$, or zero if there are none. Now every relation sums to zero, so the resulting function of a step is a homomorphism on $\mathbb Z/s$. This proves (1).


## 3. Three unbounded families

Write $|x|_N$ for the folded residue in $[0,N/2]$. At the finite centers $g_j$ is the parity of the number of units $x$ modulo signs such that both $|x|_N$ and $|4^{bj}x|_N$ lie in the indicated mask.

* For $\pm1$ use $(N/3,N/2)$.
* For $\pm2$ use the odd folded residues.

This is the [unit pairing](gram.md#2-two-descriptions-of-the-matrix), using $1+\eta_1$ and $\eta_{1/2}$ respectively. Halving is modulo $N$. Their digits are $A_1$ modulo two and their signs are exactly the masks. At infinity the product of traces gives
$$
 g_j=[(4^{bj}-1,N)=1]+[(4^{bj}+1,N)=1]\pmod2
$$
by the Ramanujan sum formula, since nonunit indices have even trace for squarefree odd $N$.

Here are sufficient conditions for **nonsquareness at $b=1$**, without a sign or class number assumption.

* **Infinity.** All primes of $N$ are three modulo four and the orders of four modulo them are not all equal. Indeed four has odd order at every prime and never takes the value $-1$. Thus $s$ is odd and (1) would be constant. Yet $g_1=0$ and $g_j=1$ at the smallest of those orders, which is strictly less than $s$. This works with arbitrarily many primes, since any bounded list of orders accounts for only finitely many primes.
* **Odd centers.** Take $2^{k-2}$ distinct primes $11\bmod24$ for any $k\ge3$.
* **Even centers.** Take $2^{k-1}+1$ distinct primes $3\bmod8$, excluding three, for any $k\ge3$.

To prove the last two assertions, doubling has odd order modulo signs. Indeed at each prime two has order twice an odd number and the least common multiple of the odd parts sends two to minus one at all the primes. Thus the powers of four exhaust that same orbit and (1) forces a constant overlap on all nonidentity doubling steps.

For the step $2^k$ the overlap is $\sum_{d\mid N}H_k(d)$ modulo two, by inclusion-exclusion of nonunit positions. The functions for the respective centers are exactly the [two floor sums](depth-three.md#3-even-centers), since counting all folded positions for $d$ uses no primality. Both $2^k$ and $2^2$ are nonidentity since $N>2^k+1$ here.

For the odd centers put $m=2^k$ and $L=m/4$. The odd-center function is even, has period $6m$ on units and flips on translation by $3m$. Normalize the primes by sign to be $1\bmod12$. Each acts by multiplication by an odd power of $13$ modulo $6m$, since every normalized prime is five modulo eight and $13$ generates the classes one modulo twelve by $v_2(13^{2^j}-1)=2+j$. Let $U$ act by multiplication by $13$ on arguments and $\delta=1+U$. Then $\delta^L H_k=1$ as $13^L\equiv1+3m\bmod6m$, and $\delta^{L+1}H_k=0$. The product of the $L$ operators $1+U^a$ for the prime exponents $a$ starts with $\delta^L$. Applied at one it gives exactly the divisor sum, equal to one. The step $2^2$ gives zero since $H_2$ has period 24 and $\delta^2$ kills it.

For the even centers take modulus $4m$, use the action $U$ of 5, and $L=m/2$. Negate each prime to be five modulo eight. Again each acts by an odd power of $U$, and $5^L\equiv1+2m\bmod4m$. The [even-center lift identity](depth-three.md#3-even-centers) gives
$$
                  \delta^L H_k(x)=[x\equiv3,5\bmod8].
$$
Consequently $\delta^{L+1}H_k=1$, $\delta^{L+2}H_k=0$. With $L+1$ primes this again gives one, whereas $\delta^4$ kills $H_2$ by its period 16. This proves both contradictions. In the last two cases the power-of-two valuation formula follows at once by repeated squaring.

## 4. Obtaining a square ratio using a longer step

Take the [Lucas hypotheses and witness convention](paired-support.md#1-statement). Use $q=\max\{\ell:\ell\mid N\}$, $M=N/q$ and let
$$
 L=\begin{cases}\operatorname{ord}_M(2)&M\mid q-1\text{ or }M\mid q+1,\\1&\text{otherwise}.\end{cases}
$$
For base index $N$ or $2N$ write $s_0=1,-1$ respectively, $z=s_0(P^2/Q-2)$ and choose the center as in the following table. The stated conditions give depth exactly three.

| Center | Coefficient condition |
|---|---|
| $2s_0$ | $P\equiv2\bmod4$, $Q\equiv3\bmod4$ |
| $-c$, $c=\pm1$ congruent to $s_0Q\bmod4$ | $P,Q$ odd and $v_2(P^2-Q)=3$ for $Q\equiv1\bmod4$, or $v_2(P^2-3Q)=3$ for $Q\equiv3\bmod4$ |
| $\infty$ | $v_2(Q)=3$ |

Choose $a\mid r$ such that the circular sign rows in [the earlier sign test](paired-support.md#1-statement) contain $e_1+e_{2^a}$ in their span. Put $t=\operatorname{lcm}(a,L)$.

**Without matching signs.** If (1) is inconsistent at $b=\gcd(8t,r)$ for the relevant center, there is a witness at the base index. No matching-sign test is required.

Indeed put $y=[T_1]$ in additive square classes, $\delta=1+\sigma^t$. At failure $x=\delta y$ has even valuations everywhere. At odd places the only possible exception for $P^2-2Q-s_0Q\eta_1$ is above $q$, and if that occurs then $M\mid q\pm1$ by the [order argument](block-dichotomy.md#1-the-dichotomy). In that case $\sigma^t$ is in inertia at $q$. The center factors are units, and rational factors cancel. All the $T_i$ are one modulo eight at two. Thus $x$ gives a quadratic character unramified at finite places.

The sign span contains $e_1+e_{2^t}$ by telescoping and Galois stability. Pairing $x$ and its conjugates against units by Hilbert reciprocity now gives $\delta x$ totally positive. Thus $\delta^2 y$ belongs to the space $C$ of ordinary unramified characters. By [polarization, as in equation (2) of the earlier proof](paired-support.md#4-recovering-a-square-ratio-from-failure),
$$
                    (1+g)^3\delta C=0\qquad(g\in G).
$$
Only the sign row is used here, with $\sigma^t$ replacing doubling. Taking $g=\sigma^t$ gives $\delta^6 y=0$, hence $(1+\sigma^{8t})y=0$. This is the required square ratio since $\sigma^{8t}$ generates the subgroup of $\sigma^b$.

**With matching signs.** If [the prefix test](spacing.md#4-testing-complete-coverage) is injective, a failure gives matching signs and even valuations of the adjusted factor by [the returning-prime lemma](matched.md#1-the-parity-of-a-returning-prime). Then $(1+g)y\in C$ for every $g$. Indeed the adjustments differ from $T_i$ by a common scalar and factors with totally positive square ratios. We may take $t=a$ throughout. Furthermore if the [inertia wedge test](paired-support.md#5-a-local-sufficient-condition-for-the-fixed-space-to-vanish) passes, $C^G=0$, so $\delta C=0$ by the same argument as there. Then $(1+g)\delta y=\delta(1+g)y=0$ for every $g$ and $\delta y\in C$, so $\delta y=0$. In this case use $b=a$.

**Exponents.** At the finite centers this gives both $NJ$ and $2NJ$ for every positive $J$ supported on primes of $N$, provided the indicated test is inconsistent. Indeed the sampled trace parameter is obtained by applying $C_J$ with $C_J(u+u^{-1})=u^J+u^{-J}$, since $J$ is odd. It fixes $\pm2,\pm1$ since $J$ is prime to six, and the derivatives there are odd ($J^2$ or $\pm J$). Hence the depth is preserved by Taylor expansion. The odd-center test also gives $4NJ$ for odd $P,Q$ with $Q\equiv5,7\bmod8$. Sample first by two. The new coefficients are $P^2-2Q,Q^2$, with
$$
                 (P^2-2Q)^2-Q^2=(P^2-Q)(P^2-3Q)
$$
of valuation three. Apply the preceding conclusion at $2NJ$ and [transfer the witness back](index-reduction.md). No arbitrary exponent claim is made at infinity.


## 5. Computations and limits

At $655=5\cdot131$ the required adjacent sign difference is outside the computed span, but $a=2$ works and so does the wedge test. With matching signs we may take $b=2$. The order of $16$ is 65 modulo signs, hence (1) would be constant. Every step identifies two traces above 131 since $16\equiv1\bmod5$. The first four overlap counts are $66,64,66,63$ at the even centers and $30,27,28,28$ at the odd centers. Both violate constancy.

The [audit](audit_edge_support.py) gives the following counts for this method. The first row only tests a square ratio. The others give sufficient conditions for a Lucas witness in the corresponding coefficient class.

| Scope | Supports tested | $\pm2$ | $\pm1$ | $\infty$ |
|---|---:|---:|---:|---:|
| Ratio only, $b=1$, through 5000 | 851 | 839 | 835 | 772 |
| Without the prefix test, through 1200 | 170 | 117 | 123 | 51 |
| Matched, keeping only cases with $b=1$ | 170 | 71 | 69 | 64 |
| Matched, allowing all chosen $b$ | 170 | 130 | 132 | 88 |

Take the least divisor $a$ satisfying the sign condition. The second row uses $\gcd(8t,r)$. For the last two rows the program verifies prefix injectivity, then uses $b=a$ if the wedge test succeeds and $b=\gcd(8a,r)$ otherwise. The wedge calculation includes relations given by wedging the sign of $-1$ with the individual coordinate vectors before descent to the quotient. No assertion is made about the total coverage of other methods, nor about an increase in the range of consecutive universal positions.

Run **python3 audit_edge_support.py** and **python3 verify_edge_support.py** with Python 3.10+ and SymPy. The former also compares the divisor sums and mask counts through $k=8$ on all 170 smaller supports. The [second check](verify_edge_support.py) takes the same chosen strides for the matched cases. It recomputes the edge tests at those strides and at one by expanding the full cyclic polynomials, taking Ramanujan sums and enumerating every allowed output row. Indeed for $x$ of order $N$ in characteristic two, $1/(1+x^j)$ is the sum of the odd powers of $x^j$ for $j=2,3$. This supplies $x/(1+x^2)$ and $x(1+x)/(1+x^3)$ directly. The constant term has trace zero since $\varphi(N)/2$ is even.

These computations do not verify the local field arguments or the polarization theorem. The obstruction remains conditional on reaching the stated dyadic depth. In particular the row for $\pm1$ does not remove the restriction at the shallow center $+1$. No Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

## 6. Shortening the stride with the square orbit

We can combine the matched comparison with [the square orbit calculation](square-orbits.md#2-recover-an-orbit-even-with-unknown-class-group). In §4 we proved that every conjugate ratio belongs to the ordinary unramified character space under the matched hypothesis. This is exactly the input to that calculation, independent of the dyadic depth.

If $b$ is the step already certified, let $h$ be the gcd of $b$ with every divisor $j$ of $r$ for which the orbit calculation certifies label $2^j$. Then $\sigma^h T_1/T_1$ is square by multiplying translates and inverses. We can retain a success at $b$ or use a contradiction at $h$. This gives the following counts on the same 170 supports.

| Allowed tests | Even centers | Odd centers | Infinity |
|---|---:|---:|---:|
| Original matched steps | 130 | 132 | 88 |
| Including the orbit calculation | 144 | 146 | 112 |

Run **python3 audit_combined_stride.py** for the [comparison](audit_combined_stride.py). It takes up to six auxiliary primes as specified in the square orbit note and rechecks the new stride by the independent edge computation. The two edge implementations use the same stride choices. This extension still requires exact depth three.
