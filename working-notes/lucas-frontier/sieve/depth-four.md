# One more halving even when two splits

**Update.** The [two-coordinate argument](torsion-signs.md) shows why the extra field hypothesis in the final iteration fails whenever two has several places and the narrow class number is odd. It gives a replacement that works at all depths under explicit binary rank tests. The depth-four tests below are independent of that extra hypothesis.

**Proof draft.** In a quartet formed by two pairs related by the same power of doubling, the first half can be chosen close to the identity at *every* place above two. The next half can differ from the desired one by two-torsion at each place. We either remove the correction in a single Kummer coordinate locally or show the relevant choices agree globally.

![Two local halves may differ by torsion without affecting the norm test.](depth-four.svg)

## Scope

Let $p\ge17$ be prime, $K=\mathbb Q(\zeta_p)^+$, $\eta_i=\zeta_p^i+\zeta_p^{-i}$, $\sigma(\eta_i)=\eta_{2i}$ and $r_2=\operatorname{ord}_{\mathbb F_p^\times/\{\pm1\}}(2)$. Use a rational $z$ and center $z_0=2,-2,1,-1$, with $h=z-z_0$ of **exact** dyadic valuation four. Set
$$
 A_i=1/(z_0-\eta_i),\qquad T_i=1+hA_i,\qquad
 g_j=\operatorname{Tr}(A_1 A_{2^j}\bmod2),
$$
where the trace uses the full algebra $\mathcal O_K/2$.

Write $\mathcal H=\langle2\rangle$ in the group modulo signs. For $0<j<r_2$, let $C_j$ record the two cosets of $1+2^j,1-2^j$ modulo $\pm\mathcal H$, counting modulo two. In particular $C_j=0$ if both numbers are in the same coset.

**Proposition.** Suppose all $T_i/T_1$ are squares in $K$ and the narrow class number of $K$ is odd. For $0<j'<j<r_2$ of the same parity put $l=(j-j')/2$, $n=(j+j')/2$. Then
$$
                g_j=g_{j'}
$$
under **either** of the following conditions.

1. $C_j=C_{j'}$.
2. A subgroup $J\le\mathcal H$ of odd order contains $2^l,2^n$, and for $F=K^J$ the ordinary class number of $F(i)$ is odd, $i^2=-1$.

Odd narrow class number is only used to produce a second global half. It can be replaced by existence of that half for the first half constructed below. No inertness or rank test on the choices of local torsion is required. Condition 2 only needs $F(i)$ to have no nontrivial unramified quadratic extension split at all its places over two.

In particular, for $p\equiv3\bmod8$ take $J=\mathcal H$, which has odd order. Under the two class-number assumptions, the recurrence $g_j=g_{j-2}$ holds for $3\le j<r_2$. For other primes one can still use test 1 or a smaller odd subgroup. Unlike the [depth-three proof](depth-three.md), this does **not** give that recurrence without extra conditions.

Consequently in the [Lucas setup at prime or twice-prime indices](depth-three.md#1-what-this-gives-for-lucas-sequences), for $p\equiv3\bmod8$ under both class-number hypotheses with $J=\mathcal H$:

* At the matching even center $z_0=\pm2$ with $v_2(z-z_0)=4$, there is a witness.
* At the matching odd center $z_0=-c$ with $v_2(z+c)=4$, there is a witness unless $p=2^{r_2}+(-1)^{r_2}$ or $5p=2^{r_2}+1$ with $r_2\equiv2\bmod4$.

Indeed the [square ratio argument](depth-three.md#2-from-a-missing-witness-to-a-periodic-overlap) works unchanged since $T_i\equiv1\bmod8$, and §§3–4 there give the stated exclusions using just this recurrence. The additional cross-orbit test of that paper is not used. For even $P$ the even-center valuation condition is equivalent to $v_2(P)=2$ or $v_2(P)=1$ and $Q\equiv5\bmod8$, since the two distances have valuations $2v_2(P)$ and $v_2(P^2-4Q)$ in some order. This persists on sampling at any odd stride $l$: $V_l/P$ is odd for even $P$ and odd $Q$ (the recurrence gives $V_{2i+1}/P\equiv1\bmod2$ by induction using $V_{2i}$ even), and $Q^l\equiv Q\bmod8$. Thus the even case gives all $p^b,2p^b$, $b\ge1$.

## First half with matching signs

Fix $j,j'$ as above, and write
$$
       (a,b,k,f)=(\eta_1,\eta_{2^l},\eta_{2^n},\eta_{2^j}).
$$
All are distinct. In subscripts we identify traces with their labels. Use the [quartic and cubic](half.md#the-curve-and-its-centers) with twist $u=1$ at even centers and $u=\prod_{v=a,b,k,f}(1-z_0v)$ at odd centers. The center lifts to a point $C=(x_0,y_0)$ on
$$
 E:\ Y^2=X(X-r)(X-t),\quad
 r=u(a-b)(f-k),\quad t=u(a-k)(f-b),\quad
 X=u(f-b)(f-k)(z-a)/(z-f).
$$
The numbers $r,t,r-t$, $y_0$ and $D=dX/dz$ at the center are dyadic units.

By [alignment on the doubling orbit](edge-cycle.md#align-the-roots-at-every-dyadic-place), we have $w_i^2=T_i/T_1$ with $w_i\equiv1\bmod4$ simultaneously at all dyadic places on this orbit. In fact $w_i\equiv1\bmod8$ since their squares are one modulo 16. For the point $A=(x,y)$ over $z$, the ratios $(x-e)/(x_0-e)$ at $e=0,r,t$ are $T_i/T_f$ for $i=a,b,k$ respectively. Set $q_e=w_i/w_f$ and take $y=y_0\prod_e q_e$.

The difference $S=A-C$ is formal of depth three at each dyadic place. Indeed the slope $(y+y_0)/(x-x_0)$ has valuation $-3$ and the parameter $w=-X/Y$ at $S$ satisfies
$$
                     w(S)/8\equiv D/y_0\bmod2.
$$
This follows from the leading terms of $X,Y$ being the square and negative cube of the slope. The following roots are global:
$$
           u_e=\frac{y+y_0 q_e^2}{(x-x_0)q_e},\qquad
           u_e^2=X(S)-e .
$$
For the identity substitute $X(S)=((y+y_0)/(x-x_0))^2+r+t-x-x_0$ and the curve equations. The three roots have valuation $-3$ and pairwise ratios one modulo four, since the numerators agree modulo eight and have valuation one. A simultaneous negation gives product $-Y(S)$ if required. The [half formula](half.md#the-one-digit-calculation) gives a global $B$ with $2B=S$ and $X(B)=(u_0+u_r)(u_0+u_t)$ of valuation $-4$. Hence $B$ is formal of depth two everywhere.

## Second half with arbitrary local torsion

All Kummer coordinates $X(B)-e$ have even valuations everywhere by the [root separation argument](half.md#the-curve-and-its-centers). At two they are local squares since
$$
  w^2(X-e)=1+(r+t-e)w^2+O(w^4),\qquad w=w(B),
$$
by the curve equation. Their square roots therefore define extensions unramified at all finite places. Odd narrow class number rules out nontrivial such quadratic extensions, allowing ramification at infinity. By the same half formula there is a global $H$ with $2H=B$.

At each dyadic place $v$ there is also a formal half $H_v$ of depth one, with $w(H_v)/2\equiv D/y_0\bmod2$. Indeed the integral doubling series is odd with linear term $2w$, so after writing $w=2s$ the series $[2]\left(2s\right)/4$ is $s$ modulo two with derivative one. Lifting is unique in this parameter range. Leading residues agree at both halvings.

Write $\chi_v$ for the symbol of two on the odd part of the local norm to $\mathbb Q_2$, valued in $\{\pm1\}$. This kills squares and signs. Crucially,
$$
                         \chi_v(r)=\chi_v(t)=1 .
$$
The two factors in $r/u$ agree up to sign under $\sigma^n$, those in $t/u$ under $\sigma^l$. The twist is also a product of paired conjugates. All these automorphisms fix $v$, so the norms agree up to sign.

Use Kummer coordinates $X$ and $X-r$ modulo squares, multiplicative under addition, with the replacement convention at a zero. For any formal point $R$ of depth one with $w(R)/2\equiv D/y_0\bmod2$, the expansion above gives
$$
 \chi_v(X(R)-e)=(-1)^{\operatorname{Tr}_v((r+t-e)(D/y_0)^2\bmod2)}
$$
by taking the local norm modulo eight. Here $\operatorname{Tr}_v$ is the residue-field trace to $\mathbb F_2$. By substitution,
$$
 r(D/y_0)^2=(A_a+A_b)(A_f+A_k),\qquad
 t(D/y_0)^2=(A_a+A_k)(A_f+A_b)\pmod2.
$$
For $e=0$ the trace vanishes at **each** $v$. Indeed the sum equals $(A_a+A_f)(A_b+A_k)$ and its four mixed terms pair under $\sigma^l$ or $\sigma^n$. Thus $X(H_v)$ is a square in $K_v$, since $1+4s$ is square when $\operatorname{Tr}_v(\bar s)=0$ by lifting $u^2+u=s$.

For $e=r$ the trace summed over all $v$ equals $g_j+g_{j'}$, since the other two terms contribute $g_n+g_n$. Hence it suffices to show
$$
                 \prod_{v\mid2}\chi_v(X(H_v)-r)=1.
$$
This already holds for $H$ in place of $H_v$ because $X(H)-r$ has even valuations and therefore signed-square rational norm.

## Two ways to cancel the torsion correction

Write $D_v=H-H_v\in E[2]$. Here are its Kummer coordinates, by direct evaluation.

| $D_v$ | identity | $(0,0)$ | $(r,0)$ | $(t,0)$ |
|---|---|---|---|---|
| $X$ | $1$ | $rt$ | $r$ | $t$ |
| $X-r$ | $1$ | $-r$ | $r(r-t)$ | $t-r$ |

The correction to $\chi_v(X(H_v)-r)$ is $\chi_v(r-t)^{\epsilon_v}$, where $\epsilon_v$ is one in the last two columns and zero otherwise.

**Test 1.** Here $\chi_v(r-t)=1$ at each place. Indeed $r-t=u(a-f)(b-k)$ up to sign, and $b-k=\sigma^l(\eta_1-\eta_{2^{j'}})$. Factor
$$
 \eta_1-\eta_{2^j}=S_{1+2^j}S_{1-2^j},\qquad
 S_b=\zeta_p^{b/2}-\zeta_p^{-b/2}
$$
using modular halving. The coset test lets us pair the four factors $S$ into two pairs with indices in the same coset. Each pair has product $S_x^2$ times a quotient $\pm\sigma^a S_x/S_x$ for some $a$, using the lift of doubling to the full cyclotomic field. The quotient is in $K$ with norm at $v$ equal to $\pm1$ by telescoping, since $\sigma^{r_2}$ acts by a common sign on all $S_x$. The two remaining squares multiply to a square in $K$ since $S_x S_y\in K$. This proves the assertion.

**Test 2.** The norm from $K$ to $F$ carries each of $r,t$ to **minus** a square. In each case the sign from the reversed difference survives the odd degree, while paired factors have the same norm. Since $J$ fixes each dyadic place, each $w\mid2$ of $F$ has a unique extension $v$ to $K$. Put $M=N_{K/F}(X(H))$. The first Kummer row and local squareness of $X(H_v)$ give
$$
                  M\equiv(-1)^{\epsilon_v}
                  \pmod{(F_w^\times)^2}.
$$
All valuations of $M$ are even. Thus $F(i,\sqrt M)/F(i)$ is unramified at odd primes and split at all dyadic places. By hypothesis it is trivial. Hence $M$ is a square or the negative of a square in $F$ by expanding $(a+bi)^2$. Since $F_w/\mathbb Q_2$ is unramified, $-1$ is nonsquare there. The bits $\epsilon_v$ are consequently all equal. The correction product is one because $r-t$ has even valuations everywhere, proving the proposition.

## Conditional iteration to arbitrary depth

The following conditional calculation records a failed route to indefinite iteration. When two has more than one place the extra condition is impossible under our narrow class assumption. See [the unit construction](torsion-signs.md#2-the-one-coordinate-shortcut-fails).

Take $j'=j-2$, so $l=1$ and $n=j-1$. Keep all hypotheses of test 2 but let $v_2(h)=m\ge4$. In particular keep the narrow class number assumption on $K$. Form
$$
                         L=K(\sqrt{-r}).
$$
Suppose $L$ has no nontrivial quadratic extension unramified at every finite place and split at all places above two. **Ramification at real places is allowed** in this condition, so odd narrow class number of $L$ suffices. Then $g_j=g_{j-2}$ for every such depth. The extra field is needed only for the selected quartet and twist, independently of the depth.

First, $-r$ is nonsquare at every dyadic place. Write $-r=D_*\sigma^n D_*$ where $D_*=a-b$ at even centers and $D_*=(a-b)(1-z_0a)(1-z_0b)$ at odd centers. Apply the [binary digit](half.md#the-field-and-the-initial-test) $d(x)=(\sigma x-x^2)/(2x^2)\bmod2$, which is additive on products and zero on squares. Since $b=a^2-2$, direct substitution gives $d(a-b)=b/(a+b)=a/(1+a)$ and, writing $W=1/(1+a)$, $d(1+a)=W$ and $d(1-a)=1+W+W^2$. Hence
$$
 d(D_*)=1+W,\quad 1+W^2,\quad 1+W^4
$$
at even centers, $-1$ and $1$, respectively. All three functions are injective on the allowed residues, and $a$ and $\sigma^na$ are distinct at each place. Thus $d(-r)\ne0$ everywhere above two.

The first half calculation gives a global formal $B$ of depth $m-2$. Indeed the slope has valuation $1-m$, the square roots $u_e$ have that valuation with ratios one modulo four, and each sum of two roots has valuation $2-m$. The leading residue of $w(B)/2^{m-2}$ is again $D/y_0$.

Suppose the current global formal point is of depth $d_0\ge3$ with this leading residue. Its Kummer coordinates are local squares at two, and the same narrow class argument gives a global half $H$. The local formal halves $H_v$ have depth $d_0-1\ge2$, so **all three** Kummer coordinates are local squares. Test 2 applied to $X(H)$ makes $\epsilon_v$ constant. Adding $(r,0)$ to $H$ if necessary leaves $H-H_v$ equal to the identity or $(0,0)$ at each place, by the group law on $E[2]$.

Now $Y_*=X(H)-r$ is locally square or $-r$ times a square according to those two choices. Every valuation of $Y_*$ is even. Consequently $L(\sqrt{Y_*})/L$ is unramified at all finite places and split above two. By the extra condition $Y_*$ is square in $L$, so in $K$ it is either square or $-r$ times a square. The two options are distinct at every dyadic place by the digit calculation. The remaining choices therefore agree, and adding $(0,0)$ if necessary gives a global formal half with unchanged leading residue. Repeat until reaching depth two, then use test 2 at the last half exactly as before.

For example at an even center with $p\equiv3\bmod8$ take $j=v_2(p-u_0)-1$, where $u_0\in\{3,-3,5,-5\}$ agrees with $p$ modulo 16. The [overlap calculation](depth-three.md#3-even-centers) gives $3\le j<r_2$ and $g_j\ne g_{j-2}$. Thus the extra field condition for this **single** $j$, together with both class-number assumptions for $J=\mathcal H$, would give all even $P$ at $p^b,2p^b$. Indeed the depth is always at least three for even $P$, exact depth three is already handled, and odd strides preserve evenness. The extra field is the same for both even centers and does not depend on $P,Q$ or $b$. The replacement in [the two-coordinate test](torsion-signs.md) avoids that field entirely.

## Checks and limits

Run `python3 audit_depth_four.py` with SymPy. The [script](audit_depth_four.py) checks the square-root identity, tangent identities and three digit formulas symbolically. It also searches for unequal overlap bits with matching coset data using the [overlap formulas](depth-three.md#2-from-a-missing-witness-to-a-periodic-overlap). For example $p=109$ gives $C_4=C_6$ but $g_4=0,g_6=1$ at even centers. In $17\le p\le499$, test 1 detects the following contradictions, conditional on the hypotheses.

| Center | Primes compared | Contradictions | No contradiction from test 1 |
|---|---:|---:|---|
| Even | 45 with $p\equiv3,5\bmod8$ | 42 | 43, 331, 397 |
| Odd | All 89 primes | 80 | 17, 31, 73, 113, 127, 151, 241, 257, 331 |

These are tests of the overlap obstruction alone. The script does not verify class numbers or prove new universal positions. At greater depths the selected formal half has trivial norm character. The iteration above requires extra control of the local torsion, and the audit does not establish its field hypothesis.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks. No Lean verification of this argument is claimed.
