# A four-edge obstruction with no inertness condition

**Proof draft.** At depth exactly three, the [edge product](edge-cycle.md) lets us work on just the powers of two. The issue is whether a short orbit contains a useful quartet. The answer comes from comparing two ways to count an interval overlap. The binary digits of the prime select the quartet.

![At 19, the first and third overlaps have opposite parity.](depth-three.svg)

## 1. What this gives for Lucas sequences

Take coprime nonzero integers $P,Q$ with distinct characteristic roots of nontorsion ratio. Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $P^2-4Q$ first dividing at $n$ with odd valuation. For a prime $p\ge17$ put
$$
 K=\mathbb Q(\zeta_p)^+,\quad G=\mathbb F_p^\times/\{\pm1\},\quad
 r=\operatorname{ord}_G(2),\quad \eta_i=\zeta_p^i+\zeta_p^{-i}.
$$
In the next two conclusions assume the **ordinary class number of $K$ is odd**. Both signs of the discriminant are allowed.

* If $P\equiv2\bmod4$, $Q\equiv3\bmod4$ and $p\equiv3,5\bmod8$ or $p\equiv23,31\bmod48$ (with both coefficient conditions in either case), witnesses exist at **every $p^j,2p^j$**, $j\ge1$.
* For odd $P,Q$ take $s=1,-1$ at $p,2p$ respectively, $z=s(P^2/Q-2)$ and $c=\pm1$ congruent to $sQ\bmod4$. If $v_2(z+c)=3$, there is a witness except possibly when
$$
           p=2^r+(-1)^r\qquad\text{or}\qquad
           5p=2^r+1,\quad r\equiv2\bmod4.
$$
  These shapes survive a necessary test. They are not asserted to fail.

The [earlier full matrix proof](gram.md) requires inertness and full digit rank and also handles greater depths. Here the narrower depth allows several primes over two and avoids that rank assumption. A square-class criterion can replace the class-number assumption as explained next.

## 2. From a missing witness to a periodic overlap

At $p,2p$ use $s,z$ as above in both cases. Set $z_0=2s$ for the even coefficients and $z_0=-c$ for the odd ones. In the first case
$$
 z-z_0=4s((P/2)^2-Q)/Q
$$
has valuation three. In either case put $A_i=1/(z_0-\eta_i)$ and $T_i=(z-\eta_i)/(z_0-\eta_i)$.

At failure all $T_i/T_1$ are squares **in $K$** under the class-number hypothesis. Indeed [the two masks](two-masks.md#4-implications-for-lucas-sequences) and [the shifted sign argument](prime-signs.md) give positivity of these ratios. At the even centers the denominators have square ratios. At the odd centers the denominator is $-c(1+c\eta_i)$, exactly the reference used in the shifted argument. The ratios have even valuations at odd places by the [norm calculation](block-dichotomy.md#3-keep-only-the-largest-prime-in-the-field) and are one modulo eight at two. Their extensions therefore lie in the ordinary Hilbert class field. This is the only use of the class-number hypothesis. Any argument giving these squares, such as [annihilation](polarization.md) with period one, suffices.

At the even centers we can [sample](index-reduction.md) at stride $l=p^{j-1}$ to deduce the power statement. The companion sequence $V$ starts at $2,P$ and stays two modulo four by the recurrence, and $Q^l\equiv3\bmod4$. Thus the sampled coefficients meet the same conditions.

Write $g_k=\operatorname{Tr}(A_1 A_{2^k})$ in the full algebra $\mathcal O_K/2$ with trace to $\mathbb F_2$. On the doubling orbit the [edge proof](edge-cycle.md) applies also at $z_0=\pm1$ once we assume square ratios of **$T$**. In fact $1\pm\eta_i$ are units by factoring $1\mp X+X^2$ at a primitive $p$th root. Differences of the $A_i$ are units off $p$ and have valuation one at $p$, just as at $-2$. The same proof applies there since $z_0-2$ is a unit above $p$. No cross-orbit assertion at the odd centers is used.

For $3\le k<r$ take the distinct vertices $1,2,2^{k-1},2^k$ in that order. The four edge traces are $g_1,g_{k-2},g_1,g_k$. Thus
$$
                          g_k=g_{k-2}.                                      \tag{1}
$$
When $r$ is odd, even the **single** ratio $T_2/T_1$ square suffices for (1), since four and two generate the same subgroup. This includes $p\equiv3\bmod8$.

By [the unit pairing](gram.md#2-two-descriptions-of-the-matrix), $g_k$ is the parity of the number of $j$ in a mask $S$ with $|2^k j|_p$ also in $S$, using least absolute residue magnitude. For $d=(p-1)/2$ the masks are
$$
 S_2=\{1\le j\le d:j\text{ odd}\},\qquad S_3=\{p/3<j\le d\}
$$
at even and odd centers respectively. Only the Hilbert reciprocity identity from that calculation is needed. The dyadic contributions sum to the trace on the full algebra even when two splits.

## 3. Even centers

Let $m=2^k$, $A=2m$. Counting the odd integers in the intervals with endpoints $tp/(2m),(t+2)p/(2m)$ for $t=1,5,\ldots,m-3$ gives $g_k=H_k(p)$, where all values are taken modulo two:
$$
 H_1(x)=\lfloor(x+1)/4\rfloor-\lfloor(x+3)/8\rfloor,\qquad
 H_k(x)=\sum_{0<t<m,\ t\ {\rm odd}}\left\lfloor\frac{tx+A}{2A}\right\rfloor
 \quad(k\ge2).
$$
Indeed the nearest multiple of $p$ to $mj$ must have odd multiplier. At $k=1$ this counts odds in $(p/4,p/2)$. For $k\ge2$ the function on odd integers is even and has period $2A$ since there are no ties in rounding and the sum of the odd $t$ is even.

For $k\ge3$ the key change between the two lifts is
$$
 H_k(x+A)+H_k(x)=\sum_{0<t<A/2,\ t\ {\rm odd}}\lfloor tx/A\rfloor
                  =[x\equiv3,5\bmod8]\pmod2.                              \tag{2}
$$
In the first equality each term changes by $(t+1)/2+\lfloor tx/A\rfloor$ modulo two, and the constants sum to an even integer. For the second equality take
$$
 \prod_{0<t<A/2,\ t\ {\rm odd}}2\sin(\pi t/A)=\sqrt2 .
$$
Squaring and pairing opposite exponents gives $\Phi_A(1)=2$. Under $\zeta_{2A}\mapsto\zeta_{2A}^x$ the absolute values permute and the signs multiply to the parity in (2). The common factor $i^{-A/4}$ in the sine formula is fixed. On $\sqrt2=\zeta_8+\zeta_8^{-1}$ the sign changes exactly in the stated classes.

For $p\equiv3,5\bmod8$ choose $u$ among $\pm3,\pm5$ congruent to $p$ modulo 16. Set $k=v_2(p-u)-1$. Then $k\ge3$ and $2^k\le(p+5)/2<p-1$, so $k<r$. The smaller period gives $H_{k-2}(p)=H_{k-2}(u)$, including the period 16 at level one. But $H_k(p)=H_k(u)+1$ by (2). At $|u|=3,5$ we have $H_k(u)=H_{k-2}(u)$ since $4\equiv\pm1$ there and the counts are unchanged on negation (at level one check the four inputs directly). This contradicts (1).

For $p\equiv23,31\bmod48$, $G$ has odd order. The [even walk identity](edge-cycle.md) says the traces at steps 2 and 3 coincide, since $(1+3)/(1-3)=-2$. This step uses **all** ratios. The first trace is $H_1(p)$ and the second counts odd $j<p/6$ since $3j$ is odd and the fold through $p$ changes parity. The pairs of bits are $(1,0)$ and $(0,1)$ respectively by substitution, again impossible.

## 4. Odd centers

This time $g_1=0$ since doubling folds the upper third below it. Let $m=2^k,e=(-1)^k,a=(m-e)/3$. For $k\ge2$ put
$$
 H_k(x)=\sum_{i=a}^{m/2-1}
 \left(\left\lfloor\frac{(3i+2)x}{3m}\right\rfloor-
       \left\lfloor\frac{(3i+1)x}{3m}\right\rfloor\right)\bmod2,\qquad H_1=0.
$$
Then $g_k=H_k(p)$ by counting $j/p\in(1/3,1/2)$ for which $mj/p$ has fractional part in $(1/3,2/3)$. The first participating integer part is $a$, since $m/3$ has fractional part $1/3$ or $2/3$.

On integers coprime to six these functions are even since the floor arguments are never integral. Adding $3m$ flips $H_k$ since $m/2-a$ is odd. Therefore for each $k\ge2$ **exactly eight classes** modulo $6m$ satisfy all tests (1) through $k$. At $k=2$ these are all eight units modulo 24. Each has exactly one surviving lift at the next step, as the earlier tests have period dividing the previous modulus.

The eight classes are
$$
             \pm1,\quad\pm5,\quad\pm w,\quad\pm w/5,\qquad w=4m+e,          \tag{3}
$$
with division modulo $6m$. For $1,5$ the counts are zero and $[k\text{ even}]$ respectively by direct counting. For $w,w/5$ they have those same respective values. Here are details to check the latter assertion. Take $b=1,5$ and write $x=(sm+e)/b$ with $s\in\{4,10,16,22,28\}$ giving an integer (use 4 at $b=1$). In either floor with $t=3i+1,3i+2$ we have $1\le t/m<3/2$, with equality on the left possible only for $e=1$. Hence
$$
          \left\lfloor tx/(3m)\right\rfloor
       =  \left\lfloor (st+c')/(3b)\right\rfloor,\qquad
          c'=1\ (e=1),\quad c'=-2\ (e=-1).
$$
The paired difference has period $b$ in $i$. Replacing $k$ by $k+4$ preserves $s,e$, changes $a$ by $5m$ and the count of summands by $5m/2$, a multiple of $2b$. Thus four small rows suffice.

| $k$ | $a$ | Summands | $s$ at $b=5$ | $H_k(w)$ | $H_k(w/5)$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 1 | 22 | 0 | 0 |
| 4 | 5 | 3 | 4 | 0 | 1 |
| 5 | 11 | 5 | 28 | 0 | 0 |
| 6 | 21 | 11 | 16 | 0 | 1 |

Finally $w_k+w_{k-1}=6m$ for the successive values of $w$. Thus the classes reduce up to sign to the corresponding ones at every earlier level. Their eight distinct reductions modulo 24 and the table prove (3) by induction.

Use $k=r-1$, so $R=2^r=2m$, $p\le R+1$, $R\ge16$. The modulus is $3R$ and $w=2R+e$. The first four classes in (3) are impossible by size. The next two give $p=R-e$. In the last two, $5p=lR\pm1$ with $1\le l\le5$ by size. Since $R\equiv\pm1\bmod p$ and $p\ge17$, we must have $l=1$, and the residue condition gives $5p=R-e$. Divisibility by five requires $r\equiv2\bmod4$, completing the proof.

Run `python3 audit_depth_three.py` with SymPy. The [check](audit_depth_three.py) compares 5,346 mask counts with floor formulas and tests the lift calculations. No Lean proof of this note or independent human review is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, writing and checks.
