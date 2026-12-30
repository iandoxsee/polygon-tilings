# One unrestricted prime in the rotation test

**Proof draft for independent review.** Retain the [return hypotheses](symmetry.md). Write $a=\operatorname{rad}(h)=p w$, where $p$ is its largest prime and $w\ge1$. Write $B$ for the product of the three largest prime factors of $w$, using all if there are fewer and setting $B=1$ for $w=1$.

**Claim.** For sufficiently large returning primes $q\equiv1\bmod4$ satisfying the inversion condition on the odd part of $q-1$, there is a witness at every $Hq^b$, $b\ge1$, provided
$$
                              B\le q^{1/12}.
$$
There is no upper size test on the largest prime $p$. The threshold is independent of the coefficients, exponents and number of primes. In particular every prime $a$ is allowed. It complements the earlier bound on the three largest primes of **all** of $a$.

The key point is that deleting one prime from the filter adds only a sparse set of exceptional **differences**, though it can change most of the actual entries. A large overlap between such an exceptional set and a short interval after rotation forces $q=k^2p^2+1$. In this resonant case the whole cofactor $w$ divides $k$, so the second word becomes constant between a few cutoffs.

![A large overlap forces an arithmetic identity which collapses the second word.](large-prime-rotation.svg)

## 1. Two scales

At failure the previous [arithmetic and self-pairing](symmetry.md#7-a-symmetry-without-measuring-signatures) give $q=1+4ma$ for some integer $m\ge1$, a residue $j$ with $j^2=-1\bmod q$, and a nonconstant $Y$ satisfying $Y(jx)=Y(x)$ on the prime field. We can take $p\ge q^{.4}$, since otherwise the previous product bound is sufficient, with $pB<q^{.4+1/12}$. Put $s=(q-1)/p$, so $w\mid s$.

Use $R=(k_0+1/2)/q$ for the moving radius with integral cutoff $k_0$ and $L=0,h/6$ or $h/3$ for the reference. For $d\mid a$ define
$$
 U_d(x;R,L)=\sum_{v\in\mathbb Z}[(x+v,d)=1]
 \big([|x/q+v|<R]+[|x/q+v|<L]\big)
$$
in binary arithmetic. This function has period $q$ since $q\equiv1\bmod d$. Endpoints of the reference have no effect on nonzero residues. Splitting the multiples of $p$ as in [splitting the period](split-period.md) gives
$$
 E(x)=U_w(x;R,L),\qquad Z(x)=U_w(x;R/p,L/p),\qquad
 Y(x)=E(x)+Z(x/p).
$$
This holds also at zero, where all three words vanish by pairing. Both reference radii are sixths. Assume $w>1$ through §5. The case $w=1$ is handled separately in §6.

Use $\Delta_t F(x)=F(x+t)+F(x)$ and set $D_F=\Delta_1F$, $A_F=\Delta_jD_F$. For any invariant $F$,
$$
                         A_F(x)=A_F(jx-1).                     \tag{1}
$$
Indeed rotation sends the four arguments to $jx,jx+j,jx-1,jx+j-1$.

On ordinary integer intervals of fixed lists the formal word of $E$ is obtained by replacing the residue $x$ in the coprimality filter by a variable $r\bmod w$, while retaining $x/q$ for location. On one period there are $O(1)$ intervals since each radius has only two possible boundary locations modulo one. Away from $O(1)$ positions, $D_E$ is piecewise a sum of at most four translates of the unit indicator $u_w(r)=[(r,w)=1]$, by cancellation along each consecutive list. Similarly $A_E$ has at most eight translates per piece. The same facts hold for $Z$.

## 2. Two estimates for the mixed difference

For any word $A$ of the last type, a nonzero formal word on an interval of length $N$ has at least
$$
                       N q^{-1/12-o(1)}-q^{o(1)}              \tag{2}
$$
actual hits. Each formal word has even weight on an odd period, hence a nonzero word is nonconstant. Use the [minimal intersection argument](symmetry.md#2-how-many-primes-does-it-take-to-change-a-bit) to prescribe one of its hits by fixing residues at the primes up to eight and at most three others, and avoiding at most eight residues at each remaining prime. The prescribed modulus is $O(B)$, and inclusion-exclusion gives (2), since $w\le q$ and $9^{\omega(w)}=q^{o(1)}$.

Suppose $A(x)=A(jx-1)$ except at $O(q^{.6})$ positions. Then **every piece of length at least $q^{.70}$ has zero formal word**. Indeed, take the target piece and any fixed piece of length $\gg q$ on the rotated side. The two possible target values against the same default rotated value are each realized at least
$$
      q^{.70-1/12-o(1)}-O(q^{.5+o(1)})
$$
times if the target word is nonconstant. This is the [graph count](symmetry.md#3-realizing-the-two-choices-together) with the harmless translation by minus one. The graph lattice has shortest length at least $\sqrt q$ by $j^2=-1$. The exception count is too small. Thus the support of $A$ is in $O(1)$ intervals of length $O(q^{.70})$, including singleton exceptions.

In particular on **any** interval of length $N$, the number of hits of $A(jx-1)$ is now
$$
                     O(1+q^{.20}+Nq^{-.30}).                  \tag{3}
$$
This follows by the same rectangle count with diameter $O(N+q^{.70})$ and area $O(Nq^{.70})$.

## 3. Removing the large prime in the mixed difference

The difference $D_Y+D_E$ is supported on $O(1)$ singletons and $O(1)$ progressions of step $p$ and length at most $q/p+1$. To see this use the endpoint formulas for the derivatives of $U_a$ and $U_w$. Outside list changes the only differences are translates where $p$ divides the argument. The same description holds for $A_Y+A_E$ since an additive translate preserves the progressions.

Thus $A_E$ meets the exception bound of §2, as $q/p\le q^{.6}$. Suppose a piece of $A_E$ of length $N\ge q^{.393}$ has nonzero formal word. By (1)–(3), some **rotated** exceptional progression must account for $\gg Nq^{-.084}$ positions in this interval. Indeed the unrotated progressions meet it in $O(1+N/p)$ positions. For the rotated one, there are $\gg Nq^{-.084}$ pairs in a rectangle of sides $N,q/p+1$ with
$$
                          jx\equiv b_0+p y\bmod q.
$$
The points must be collinear. Otherwise triangulating the convex hull gives $O(1+N/p)$ points since every lattice triangle has area at least $q/2$. A shortest step $(u,v)$ on the line between these points satisfies
$$
 0<|u|\le q^{.085},\qquad 0<|v|\le q^{.085}q/(pN),\qquad ju\equiv pv\bmod q .
$$
Here one may take the primitive step in the graph lattice on that line. Neither component can vanish. Hence
$$
                 u^2+p^2v^2=Mq,\qquad 0<M\ll q^{.384}<p .
$$
Modulo $p$ this gives $M=u^2$, whence $p v^2=s u^2$. Since $p\nmid u$, $p\mid s$ and $s/p=(v/u)^2$ is an integer square. Write $s=k^2p$. Then $j=\pm kp\bmod q$, and $w\mid k$ by squarefreeness and $(p,w)=1$. Also $k\le q^{.1}$.

In this case choose the sign $j=kp$. The word
$$ G(x)=E(x)+Z(kx) $$
is invariant under $j$, because $j/p=k$ and the two terms of $Y$ are even. As $w\mid k$, $Z(kx)$ is constant wherever its lists are fixed, hence $D_G+D_E$ has only $O(k)$ exceptional positions per period. Thus $A_E(x)=A_E(jx-1)$ outside $O(q^{.1})$ positions. By (2) and (3) no piece of length $N\ge q^{.393}$ can be nonzero. This also works for the other sign since changing $j$ only translates the mixed difference. We have proved unconditionally that $A_E$ has zero formal word outside $O(q^{.393})$ positions.

## 4. A transition cannot repeat under a quarter turn

Here is the passage from the last conclusion to the original word. Let $F$ be $E$ or $Z$. Suppose the formal word of $A_F$ vanishes except at $O(T)$ locations in a period, with $1\le T=o(\sqrt q)$. Then all but $O(T)$ locations have **zero formal word for $F$**.

Work on the ordinary integer line with formal words $D(x,r)$ of $D_F$. Use the actual difference of the two lists even at their changes, so $D(x+q,r+q)=D(x,r)$. There are at most a fixed number $C$ of pieces in any period, including exceptional singletons. Outside the stated exceptions
$$
                       D(x,r)=D(x+j,r+j)\quad\text{for all }r .
$$
Consequently this holds with $ij$ in place of $j$ simultaneously for $0\le i\le C+2$, outside at most $C_1 T$ positions per period for a fixed $C_1$.

Call a piece long if its length exceeds $2C_1 T+2$. If two successive long pieces on the line have different labels as functions of $r$, pick a good position at each of their facing ends within $C_1 T+1$ steps, skipping the intervening short pieces. Their distance is $O(T)$. The two shifted labels are still distinct after each shift $ij$, so a boundary lies in each shifted interval. These intervals are disjoint modulo $q$, since $|ij|_q\ge\sqrt{q-i^2}$ for $1\le i\le C+2$, where the subscript denotes least absolute size. There are too many boundaries. Hence all long labels agree on the entire line. By the wrap identity this common word has period $q$ as well as $w$, and must be constant. Its weight is even, so it vanishes.

On every sufficiently long fixed-list piece for $F$ the interior difference word is therefore identically zero. This makes the original word constant in $r$ by the unit step. Again even weight forces zero since $w>1$ is odd. This proves the assertion.

Apply it with $T=q^{.393}$ to $E$. In particular $Y(px)=Z(x)+E(px)$ implies $Z(x)=Z(jx)$ except on $O(q^{.393})$ positions. Taking mixed differences leaves $A_Z(x)=A_Z(jx-1)$ with the same order of error. By (2)–(3) all pieces of $A_Z$ of length at least $q^{.48}$ vanish formally. Apply the transition argument again. Now $Z$ has zero formal word outside $O(q^{.48})$ locations.

## 5. Two short supports

Write $F=U_w(\cdot;R',L')$ for either word. On the positive half there is at most one interior change for each radius. The reference change, if interior, is within one step of $q/6$ or $q/3$. If the moving change were farther than $O(q^{.48})$ from every sixth, both adjacent labels would vanish. This is impossible because they differ by a single translate of $u_w$. Thus $R'$ differs from its nearest sixth by $O(q^{-.52})$. With that rounded radius the word vanishes on every nonzero residue. Indeed all remaining open pieces between sixths have length $\gg q$, so each has the zero label seen away from the original changes. No nonzero residue lies exactly on a sixth.

Consequently each actual support is within distance $O(q^{.48})$ of the sixth grid. More precisely, if nonempty it lies on one short interval in the positive half and its negative, and the word on that interval is a single translate of $u_w$. This follows by comparing with the adjacent zero piece. Let $N=O(q^{.48})$ be the maximum length of these positive short intervals, ignoring empty supports. Every hit $x$ satisfies $|6x|_q=O(N+1)$ in its own coordinate.

If $p\le q^{.51}$, the nearest sixths to $R$ and $R/p$ must be in ratio $p$, in the sense that the first equals $p$ times the second. Their difference after scaling is $O(q^{-.01})$. Rounding $R$ therefore kills both words simultaneously. By the unsplit formula for $Y$ its support is confined to $|6x|_q=O(q^{.48})$. A hit and its rotation contradict the shortest length $\sqrt q$.

Suppose $p>q^{.51}$. Then $s<q^{.49}$ and $Y(x)=E(x)+Z(-sx)$. If $s\le q^{.01}$ then $|6sx|_q=O(q^{.49})$ at every hit of $Y$, again impossible. Otherwise consider
$$                    E(x)+Z(-sx)+E(jx)+Z(-sjx)=0. $$
Each ratio between the four arguments has graph shortest length $\gg q^{.01}$. For $s$ use $\min(s,q/(2s))$ up to a constant by lifting a short relation to the integers. For $js$ or $j/s$ use $\sqrt q/s$ by squaring, and for $j$ use $\sqrt q$.

Take any hit in the longest populated interval. It needs a companion, hence $N\gg q^{.01}$ by multiplying both positions by six. The interval contributes at least $Nq^{-o(1)}$ hits by inclusion-exclusion for its single translate. But every companion direction contributes only $O(1+N/q^{.01}+N^2/q)$ pairs by the planar graph count. This final contradiction proves the claim for composite $a$.

## 6. When the large prime is the entire filter

Here $w=1$ and $p\ge q^{.4}$. We argue along a hypothetical sequence of counterexamples with $q\to\infty$. Use the two-scale decomposition of §1, this time with no coprimality restriction on either $E$ or $Z$. Each is obtained by sampling a step function of $x/q$ on the unit circle. Each function has at most four changes, two per radius. If $L=0$ there are at most two. One may ignore values precisely at the boundaries when discussing continuous measures. On the discrete grid the only possible exceptional input would be zero. For large $p$ neither nonzero reference radius is integral since $h$ is a power of $p>3$. Neither moving radius is at a sampled point.

We first show **both step functions differ from constants on sets of measure $o(1)$**. The relation is
$$ E(x)+Z(sx)+E(jx)+Z(sjx)=0.                                 \tag{4} $$
Here and below the signs of the arguments can be changed by evenness. For a ratio $\alpha$ write $\lambda(\alpha)$ for the shortest graph length. It agrees with $\lambda(\alpha^{-1})$.

**Separated directions.** Suppose $s\ge q^{.01}$ and $\lambda(jp)\ge q^{.01}$. All pairwise ratios in (4) have graph length $\gg q^{.01}$ since $s\le q^{.6}$, $js\equiv-j/p$ and $j^2=-1$. Take any one term, using its own variable as the input $x$. For each other term of slope $\alpha$, choose an integer shift $v_\alpha$ such that
$$
 q^{.995}\le v_\alpha\le 1.1q^{.995},\qquad
                     |\alpha v_\alpha|_q\ll q^{.99}.
$$
Indeed a shortest vector extends to a lattice basis of lengths $O(q/\lambda(\alpha))$ by reducing the other basis vector along it. Approximate the point $(1.05q^{.995},0)$ by a lattice point within this error.

Apply all three differences in these shifts to (4). The terms other than the target together have support $O(q^{.99})$, since each has a shift moving its own coordinate by $O(q^{.99})$ past at most four boundaries. If the target does not approach a constant in measure, pass to a subsequence on which its finitely many change points converge on the circle, counting multiplicities when points merge. A cluster of odd multiplicity must occur, since otherwise the function is constant except on a set of measure tending to zero. For clarity, changes within such a cluster may still be farther apart than the chosen shifts. Pass further to a subsequence and choose an exponent $\gamma\in(.991,.999)$ unequal to the limiting base-$q$ logarithm of every nonzero distance between discrete changes. Use $q^\gamma$ in place of $q^{.995}$ above. Then the changes partition into subclusters of diameter $o(q^\gamma)$ separated by distances $\gg q^\gamma$ with ratio tending to infinity. At least one subcluster is odd. At positions between $.3q^\gamma$ and $.6q^\gamma$ before it, all seven nonempty subset sums of the shifts land after the subcluster and before the next one. Thus the target mixed difference has $\gg q^\gamma$ hits, impossible. This proves the assertion for each term.

**A short ratio.** If $s<q^{.01}$ take $m=s$. Otherwise $\lambda(jp)<q^{.01}$, so $jp u\equiv v$ with $0<|u|,|v|\le q^{.01}$. Since $q\mid u^2+s^2v^2$, necessarily $s\gg q^{.49}$. Now $p^2u^2+v^2=Mq$ with $0<M<p$, because $p/s$ times $q^{.02}$ is $o(p)$. Reducing modulo $p$ gives $M=v^2$, so $p u^2=s v^2$. As in §3 we get $q=1+m^2p^2$ and $j=\pm mp$ with integer $m=|u/v|\le q^{.01}$.

In either case
$$                       G(x)=E(x)+Z(mx) $$
is invariant under $j$. In the first case $G=Y$, in the second use (4). Also $m\ge2$, and $m\ge4$ when $L\ne0$. Indeed $4\mid s$, and $8\mid s$ in the presence of a reference by [the return congruence](period-switch.md#1-the-extra-room), so $4\mid m$ in the latter case.

The word $G$ has $O(m)$ changes. Every translation of it differs at $O(m\sqrt q)$ positions. To see this, represent a translation as $u+jv$ with $u,v=O(\sqrt q)$ using the graph basis above for $j$ and a translated lattice. Use invariance for the second summand. Averaging shows $G$ differs from a constant at $O(m\sqrt q)$ positions. The same statement in continuous measure is $O(m/\sqrt q)$, since grid rounding costs $O(m/q)$.

If $m\to\infty$, on each constant piece of $E$ the measure of each value of $Z(mx)$ differs from its global proportion times the piece length by $O(1/m)$, by counting complete periods. Thus $Z$ and then $E$ approach constants in measure. If $m$ stays bounded, take a subsequence with $m$ fixed and both profiles converging in measure by convergence of their endpoints. In the limit the first profile is the second composed with multiplication by $m$, up to a constant. A nonconstant second profile would give at least $2m$ changes on the right, more than allowed for the first profile. This proves the assertion in all cases.

**Finishing with short intervals.** For each profile the distance of its moving radius to a nearest sixth tends to zero. Otherwise a moving boundary separated from all others would give a positive length of each value. Rounding to that sixth gives a constant off the grid of sixths, since each intervening interval has length $1/6$. Subtract those constants from the original profiles and call the resulting indicators $e,z$. Each is supported on at most two short intervals in the circle, one when $L=0$. In detail, when the rounded moving boundary is interior in the positive half, the reference must have the same boundary. The difference is one interval on that half and its reflection. At an endpoint the difference is one centered interval on the circle. Write $N$ for $q$ times the greater of their two support measures. Then $N=o(q)$, each hit $x$ obeys $|6x|_q\ll N+1$, and the greater discrete support has $N+O(1)$ entries. Also both radius displacements are at most $N/q$ since changing a radius by a small amount moves two boundaries.

In the separated case (4) holds for $e,z$ too. Some hit is required by nonconstancy of $Y$. The final companion argument of §5 works here with the lower count $N+O(1)$ and the bound $N=o(q)$.

In the short-ratio case put $g(x)=e(x)+z(mx)$ on the grid. If $N/m$ tends to infinity, $g$ has $\gg N$ hits. In continuous measure the support of $z(mx)$ consists of $m$ equally spaced copies per component. Each short interval of $e$ meets at most $1+o(m)$ copies per component, by the spacing $1/m$ and its length $o(1)$. Thus the intersection has at most $(1/2+o(1))$ times the measure of $z$, since $e$ has at most two components for $m\ge4$ and only one otherwise. If the measure of $e$ is at least twice that of $z$ use the difference in measures instead. Together these bounds give a constant proportion of the larger measure for the symmetric difference. Rounding costs $O(m)$ grid points.

Every hit of $g$ requires a rotated companion among these two supports. All four comparisons across the rotation have shortest length at least $\sqrt q/m$. Thus $N\gg\sqrt q/m$ and the number of companion pairs is $O(1+Nm/\sqrt q+N^2/q)=o(N)$, a contradiction. It remains by subsequences that $N=O(m)$. Then all hits of $g$ satisfy $|6mx|_q=O(m^2)$, precluding any nonzero hit by rotation. This contradicts nonconstancy if $G=Y$. In the other case $p\le\sqrt q$, so the two rounded radii agree after multiplying the second by $p$ since $(p+1)N/q=o(1)$. The unsplit word at this common rounding is constant off zero. Any discrepancy from that constant is confined to $|6x|_q=O(N+1)$ by the unsplit formula. Rotation again excludes every such discrepancy. This finishes the prime case.

The [finite tests](audit_large_prime_rotation.py) exercise the splitting, mixed differences and exceptional shape. The bound $1/12$ leaves slack throughout. The proof is asymptotic and does not provide a numerical starting point. It has no Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
