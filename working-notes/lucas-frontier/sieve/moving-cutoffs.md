# Sparse signatures with a moving cutoff

**Proof draft for independent review.** Fix $w$. Let $m$ be odd and let $P_2(m)$ be the smallest prime whose square divides $m$, with value infinity for squarefree $m$. Use $G_m=(\mathbb Z/m)^\times/\{\pm1\}$. For $0<x<1/2$ put $I_x(t)=[\|t\|<x]$, where the norm is distance to an integer.

**Moving cutoff lemma.** Whenever $m$ and $P_2(m)$ are sufficiently large in terms of $w$, and $I_x(j/m)$ takes both values on units, every nonempty sum
$$
 \sum_{i=1}^{l} I_x(a_i j/m)\pmod 2,
 \qquad 1\le l\le w,\qquad a_i\in G_m\text{ distinct},
$$
is nonconstant on units. The threshold is independent of $x$.

Suppose otherwise along a sequence with $m,P_2(m)\to\infty$. Extract subsequences fixing $l$, the output bit and the limit $x_*$ of the cutoffs.

![A parity jump with threshold one third](moving-cutoffs.svg)

## Interior limits

Assume $0<x_*<1/2$. Use the [affine torus argument](sparse-signatures.md#1-an-interval-lemma-for-arbitrary-conductors) on $v_m=(a_1,\ldots,a_l)/m$. For clarity, pass to a subsequence where every integral linear combination modulo one either stabilizes at a fixed rational or has order tending to infinity. The combinations of the first kind form a saturated lattice $\Lambda$. Choose a basis and let $D$ be the least common denominator of their values. Eventually $D\mid m$, so $D$ is odd and squarefree, and $(D,m/D)=1$.

Split $v_m=c+u_m$ into its $D$ and $m/D$ components, and extract again to fix $c$. Every $c_i$ has exact order $D$, as $a_i$ is a unit. The lattice forms vanish on $u_m$. For every unit $t$ modulo $D$, restricting $j\equiv t\pmod D$ gives a limiting uniform distribution on $tc+T$, where $T$ is the connected subtorus annihilated by $\Lambda$. Indeed the other component of $j$ ranges uniformly over units modulo $m/D$, and the normalized character average for a frequency of order $s$ there is $\mu(s)/\varphi(s)$. This tends to zero for each character outside $\Lambda$. Saturation allows integral coordinates on $T$ in which the projections are nonzero linear forms $L_i$. Two pairs $(c_i,L_i)$ cannot coincide up to sign, since that would give the same congruence on $v_m$.

Consequently
$$
 \sum_i I_{x_*}(L_i(y)+t c_i)
$$
has constant parity off the jumps, for every unit $t$ modulo $D$. A small open set away from the jumps survives the motion of the cutoff, giving this implication. In one parallel class of forms, switch signs in pairs to write $L_i=d_i L$ with $L$ primitive and $d_i$ positive integers. A jump as a function of $L$ must cancel within this class, by taking a generic point on the jump hyperplane. If $x_*$ is irrational no jump can cancel, by comparing the rational slopes and offsets as in the fixed-cutoff proof.

If $x_*$ is rational, write $R$ for its order modulo one, so $R\ge3$, and put $M=\operatorname{lcm}(D,R)$. Choose $i$ with $d_i=d$ maximal in the class. We can choose $t$ such that
$$
 \operatorname{ord}(t c_i+x_*)=M,\qquad
 t c_i+2x_*\text{ does not have order }D .
$$
If $R\nmid2D$ the second condition is automatic. For the first, at each odd prime dividing $D$ exactly once in $R$, avoid the single nonzero residue of $t$ causing cancellation in the prime component. The other prime components are automatic. If $R\mid2D$, there is at least one odd prime dividing $R$ and $D$. At one such prime prescribe $t c_i=-2x_*$ in that component, which preserves the first condition and kills a component in the second. These prescriptions are compatible by the Chinese remainder theorem.

Now take a solution $z$ of $d z=-(tc_i+x_*)$ of exact order $Md$. Such a solution exists by lifting a unit modulo $M$ to a unit modulo $Md$. A jump of another term at $L(y)=z$ would require $d_j z=-(tc_j\pm x_*)$. Hence $Md\mid Md_j$, forcing $d_j=d$. With the plus sign this would duplicate the pair $(c_i,L_i)$, and with the minus sign it contradicts the second order condition above. This proves the interior case.

## Shrinking ends

If $x_* = 0$, write the selected positions as positive units through $K=o(m)$ up to sign. If $x_* = 1/2$, take the complement and double the argument modulo $m$. The selected positions then correspond to positive **odd** units through $K=o(m)$ up to sign, by $j\mapsto m-2j$ on $1\le j<m/2$. Thus in either case we use
$$
 S=\{1\le j\le K : (j,B)=1\},\qquad B=m\text{ or }2m .
$$
It is nonempty. Its relative size among unit pairs tends to zero. Indeed for $K\ge m^{1/(2w+2)}$ use inclusion-exclusion
$$
 |S|=K\varphi(B)/B+O(\tau(B))
$$
and $\tau(B),B/\varphi(B)=m^{o(1)}$, and for smaller $K$ use $|S|\le K$. Thus a constant parity would have to be zero. Absorb the possible doubling into all multipliers and view the selected sets as $b_i S$ in $G_m$, with $b_i$ distinct.

For $K<m^{1/(2w+2)}$ join two multipliers when their sets meet. Every edge ratio is represented up to sign by a positive rational with numerator and denominator at most $K$, both coprime to $m$. This ratio is unique, since $2K^2<m$. All simple cycles have product one over the rationals, since $2K^w<m$ forces a modular equality up to sign of two positive integers at most $K^w$ to be equality. Thus in any connected component there are positive rational labels $r_i$ with $r_i/r_j$ equal to the representative of $b_i/b_j$ on every edge. The labels are distinct. For the largest label $r_i$, the position $b_i\max S$ is unique, a contradiction.

For $K\ge m^{1/(2w+2)}$ join two multipliers when the proportion $|b_iS\cap b_jS|/|S|$ has positive limit, passing to a subsequence where all such limits exist. We show below that each edge ratio is again a **fixed** positive rational modulo $m$ up to sign on a subsequence. Thus the same cycle argument applies. With the maximal label in any component, all $b_i j$ for $j\in S$ sufficiently close to $K$ miss every neighboring set. Indeed on an edge the ratio $A/C=r_i/r_j>1$ is fixed, so $Au\equiv\pm Cv\pmod m$ for $u,v\in S$ forces $Au=Cv$ as $K=o(m)$. A fixed positive fraction of $S$ lies close enough to $K$ by inclusion-exclusion. All non-neighbors together can cover only $o(|S|)$ positions, giving the contradiction.

### Why positive overlap forces a fixed ratio

Take a unit $r$ representing $b_i/b_j$. On positive overlap a positive fraction of $u\in S$ have $\|ru/m\|\le K/m\to0$. Hence the empirical distributions of $ru/m$ along $S$ cannot converge to uniform measure. On a subsequence some nonzero fixed integer $h$ therefore gives an exponential average bounded away from zero. Write $\alpha=hr/m$. Fix $\delta=1/(2w+2)$ and $0<\eta<\delta/5$. By inclusion-exclusion over $d\mid B$ the numerator of the average is
$$
 \sum_{d\mid B}\mu(d)\sum_{v\le K/d} e^{2\pi i d\alpha v}.
$$
Terms with $d>m^\eta$ total $O(K\tau(B)/m^\eta)$. By the geometric sum bound, some smaller $d$ must have $\|d\alpha\|\le m^\eta/K$. Thus $\alpha=a/b+\varepsilon$ in lowest terms with $b\le m^\eta$, $K|\varepsilon|\le m^\eta$.

Among terms with $d\le m^\eta$ and $b\nmid d$, the distance of $d\alpha$ from integers is at least $1/(2b)$, so they contribute $O(b\tau(B))$. When $b\mid d$, ordinary integration on the mesh $d/K$ gives
$$
 \frac{K}{d}\int_0^1 e^{2\pi i K\varepsilon t}\,dt+O(1+K|\varepsilon|).
$$
Extend this main sum back to all $d\mid B$ with $b\mid d$, incurring the same negligible tail. After division by $|S|$ the average is
$$
 [b\mid B]\frac{\mu(b)}{\varphi(b)}
 \int_0^1 e^{2\pi i K\varepsilon t}\,dt+o(1).
$$
Thus $b$ and $K|\varepsilon|$ are bounded. Passing to a subsequence gives $r/m=A/C+\epsilon$ for fixed integers $A,C$ with $C>0$ and $K\epsilon\to L$ finite. Here choose $0<r<m$.

If $L\ne0$, a hit requires $\|C\epsilon u\|\le CK/m$. This puts $u/K$ in arbitrarily small neighborhoods of a fixed finite set, contradicting uniform distribution of $u/K$ on $[0,1]$ by inclusion-exclusion. If $L=0$, the same condition gives $|(Cr-Am)u|\le CK$ with no wrap, forcing $Cr-Am$ bounded by positive overlap. This integer is nonzero for large $m$. On a further subsequence it is fixed. Reduce the fraction $(Cr-Am)/C$ after first writing $A/C$ in lowest terms. If a prime divides both $C$ and $m$, simple cancellation in the modular ratio need not be legitimate. Instead return to the original hit $\|Au/C+\epsilon u\|\le K/m$. Since $K\epsilon\to0$, this requires $C\mid u$ for large $m$. Hence $(C,m)=1$ and the claimed ratio is valid.

## Lucas consequence

In the complex-root, $Q\equiv2\pmod4$ setting of [the sparse-signature theorem](sparse-signatures.md) take a possibly varying repeated odd prime $p$ and $m=n/p$. Assume $n$ odd or twice odd and that the least repeated prime tends to infinity. For twice odd $m$ use its odd half as real cyclotomic conductor. If $d(m)$ is bounded, failure forces the sampled sign prefix to be empty or full for all sufficiently large such indices. Indeed the sampled recurrence has $4\mid Q^p$. Its reference is 1. Pairing the inertia differences with a unit of sparse signature gives a nonempty parity relation of bounded length exactly as in §2 there. For a twice-odd index, $\zeta_{2v}=-\zeta_v^{(v+1)/2}$ gives the complementary interval of threshold $1/2-\|p x\|$ on a reindexed set of units.

For mixed odd support this also **excludes the returning prime** at any such failure. At the original index the odd valuation of a returning largest prime $q$ would contribute the nonconstant Legendre bit when testing $E_r(\zeta_q)$, since it reduces to $r$. The reference has no contribution after descending through the repeated step $p$. The sign norm at $m$ is constant and the degree to the $q$ field is even because the odd part of $m$ is still mixed. Thus the real contribution vanishes, a contradiction.

For two distinct repeated primes $p,r$ each passing the bounded-signature hypothesis at the corresponding lower level, this proves the witness assertion for fixed coefficients. With $x=\arccos(|P|/(2\sqrt Q))/\pi$, the empty or full outcomes give both $\|2p x\|=O(p/n)$ and $\|2r x\|=O(r/n)$ using the units 1 and the largest representative below half the odd conductor. Since $pr\le\sqrt n$, the nearest integers $a,b$ satisfy $ra=pb$ for large $n$. This forces $2x$ within $O(1/n)$ of an integer, impossible for fixed $0<x<1/2$.

The [reflected-grid argument](reflected-grids.md) excludes an empty or full sampled prefix for arbitrary support when $p$ is the least repeated prime. In this case a single bounded-signature hypothesis at $n/p$ suffices. These are paper proofs pending independent review. Ian Doxsee used Astra 6.3 extensively.

## Checks and a limitation

Run `python3 -B audit_moving_cutoffs.py`. The [integer checks](audit_moving_cutoffs.txt) test 43,194 choices in the maximal-slope construction and scan all proper nonempty unit prefixes at odd squarefree moduli below 180 for relations of length at most three. Twelve cutoffs admit constant parity in the latter test, the last at 57. These are finite examples only.

The restriction on fixed repeated primes in the moving-cutoff lemma matters. If $9\mid m$ is odd, the three multipliers $1,1+m/3,1+2m/3$ are distinct units up to sign. At cutoff $1/3$, every unit $j$ sees three points spaced by thirds around the circle, exactly two inside the selected interval. They avoid its endpoints because $m/3$ is a nonunit. This gives an actual relation of constant parity.
