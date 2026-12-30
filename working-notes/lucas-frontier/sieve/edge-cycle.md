# Four sums of square roots at depth three

**Proof draft.** A single square ratio supplies aligned roots on the orbit of four. If all ratios are squares we can use the orbit of two. A product around four edges then has even valuations at every odd prime. Computing its rational norm modulo eight gives a trace obstruction without a second global halving or an inertness hypothesis.

![A cycle has zero, two or four changes of sign.](edge-cycle.svg)

Use a prime $p\ge17$, $\zeta=\zeta_p$, $K=\mathbb Q(\zeta)^+$, $d=(p-1)/2$, $G=(\mathbb Z/p)^\times/\{\pm1\}$ and $\eta_i=\zeta^i+\zeta^{-i}$. Write $\sigma_i(\eta_j)=\eta_{ij}$. Fix $z_0=2$ or $-2$, and $z\in\mathbb Q$ with $v_2(h)=3$ for $h=z-z_0$. Put
$$
 A_i=1/(z_0-\eta_i),\qquad T_i=1+hA_i=(z-\eta_i)/(z_0-\eta_i).
$$
At two use the full algebra $\mathcal B=\mathcal O_K/2$ with trace to $\mathbb F_2$. In this algebra $A_i=1/\eta_i$.

**Proposition.** Let $a,b,c,f$ be distinct members of a coset of the subgroup $J$ below. Then
$$
        \operatorname{Tr}((A_a+A_c)(A_b+A_f))=0                         \tag{1}
$$
in either situation.

* $J=\langle4\rangle$ and $(z-\eta_2)/(z-\eta_1)$ is square in $K$.
* $J=\langle2\rangle$ and every $(z-\eta_j)/(z-\eta_1)$ is square in $K$.

The square condition here is over **$K$ itself**. Squareness over the [larger field in the block test](block-dichotomy.md) does not suffice. For even $P$ one takes $z=s(P^2/Q-2)$ as in [the earlier Gram calculation](gram.md), where $s=1,-1$ at $p,2p$. This proposition only covers exact depth three.

## Align the roots at every dyadic place

The ratios $(z_0-\eta_j)/(z_0-\eta_1)$ are squares in $K$. For $z_0=-2$ use $2+\eta_j=\eta_{j/2}^2$. At $2$, use the square of $(\zeta^{j/2}-\zeta^{-j/2})/(\zeta^{1/2}-\zeta^{-1/2})$ with modular halving. Thus the given ratios yield the corresponding square ratios of $T$.

It suffices by translation to treat a subgroup itself. For each $j$ in that subgroup we claim we can choose
$$
 w_j^2=T_j/T_1,\qquad w_j\in K,\qquad
 w_j\equiv1\bmod4\quad\text{at every dyadic place}.                      \tag{2}
$$

For the first case let $w^2=T_2/T_1$. The square is one modulo eight. At each dyadic place a root is congruent to $1$ or $-1$ modulo four, since the two differences from $\pm1$ have product divisible by eight and their difference is two. The field is unramified at two. The automorphism $\sigma_2$ fixes every dyadic place, so $w\sigma_2(w)$ is one modulo four everywhere and squares to $T_4/T_1$. Multiply translates to reach every power of four.

For the second case $L=K(\sqrt{T_1})$ is Galois over $\mathbb Q$ since all conjugate ratios are squares. Its group is abelian since its kernel over the cyclic group $G$ has order at most two and is central. Indeed a lift of a generator together with the central kernel generates the group. The extension over $K$ splits at two by $T_1\equiv1\bmod8$ and Hensel lifting. Thus the rational Frobenius $\tau$ at two fixes every dyadic place of $L$ and restricts to $\sigma_2$. Each local $\sqrt{T_1}$ is $\pm1$ modulo four. Hence
$$
                  w_{2^k}=\tau^k(\sqrt{T_1})/\sqrt{T_1}
$$
has all required congruences. The quotient belongs to $K$ since the kernel fixes it by centrality. Choose one exponent for each index.

## Odd valuations

On the cycle $a,b,c,f,a$ form
$$
                  W_{ij}=(w_i+w_j)/2,\qquad U=\prod_{\text{edges }ij}W_{ij}.
$$
All terms are nonzero since the squares are distinct. The following argument at odd primes works for **arbitrary signs of the roots**. At any odd place with additive valuation $\nu$ away from $p$, all $\nu(A_i)$ and $\nu(A_i-A_j)$ for distinct indices are zero. At the unique place over $p$ their common value is $-1$ for $z_0=2$, using normalized integral valuations. For $z_0=-2$ we treat this place separately. These statements follow by factoring differences of traces into two differences of roots of unity. In particular $\eta_i-\eta_j$ has valuation one above $p$ for distinct classes.

Where the values agree, write $t=\nu(hA_i)$ and $b'=\nu(T_1)$. If $t>0$, then $b'=0$ and the $w_i$ reduce to signs. An edge joining opposite signs has valuation $t$ by taking the difference of the squares. All other edges have valuation zero. A closed cycle crosses between signs evenly often. If $t\le0$, each $w_i$ has valuation at least $(t-b')/2$. Since $(w_i+w_j)(w_i-w_j)$ has valuation $t-b'$, both factors have exactly $(t-b')/2$. Four such edges give even valuation.

At $p$ for $z_0=-2$, all $A_i$ are units and the pairwise differences have valuation one. Write $t=\nu(h)$ and $b'=\nu(T_1)$. If $t\ne0$, all $\nu(T_i)=\min(t,0)$. If $t=0$, either all $T_i$ are units, or all have valuation one. Indeed $T_i=(z-\eta_i)/(-2-\eta_i)$ and $\nu(z-2)$ is a multiple of $d$ or infinity, whereas $\nu(2-\eta_i)=1$. In all cases the $w_i$ are units. Their square differences have common valuation $t+1-b'\ge0$. When this is zero all sums are units. Otherwise all $w_i$ reduce to signs and the cut argument applies. This proves even valuation everywhere away from two.

## The binary trace

Write $w_i=1+4d_i$ locally. Equation (2) gives $d_i=A_i+A_1$ modulo two since $h/8$ is odd. Each edge is $1+2(d_i+d_j)$. Expanding their product gives
$$
 U\equiv1+4\left(\sum_i(d_i+d_i^2)+\sum_{ij\ \mathrm{edge}}d_i d_j\right)\bmod8.
$$
Each vertex belongs to two edges. In the quadratic term its square occurs once and a mixed pair occurs oddly often exactly for adjacent vertices.

Thus $U$ is also a dyadic unit, so its rational norm is a signed rational square. As the norm is one modulo four its reduction modulo eight must be one. On the other hand the determinant formula for the norm of $1+4v$ modulo eight gives $1+4\operatorname{Tr}(\bar v)$. The linear and square terms cancel in the trace. The edge sum factors as $(d_a+d_c)(d_b+d_f)$, proving (1).

For depth at least four, $d_i$ reduces to zero and this calculation yields no contradiction. A triangle cannot directly replace the four edges since $(t-b')/2$ can be an odd valuation and three copies need not cancel.

## Edges across two doubling orbits

Assume all ratios square as in the second case. In each coset $i\langle2\rangle$ take a chosen square root of $T_i$ in $L$, and produce roots of the translates by applying $\tau^k$. Divide each by a fixed $\sqrt{T_1}$ to obtain $w_j\in K$. At each dyadic place $v$ the signs of $w_j$ modulo four are constant on each coset. They need not agree between cosets.

For $x\in K_v^\times$ let $\chi_v(x)$ be the quadratic character of $N_{K_v/\mathbb Q_2}x$ given by the symbol of two on the odd unit part. Thus $\chi_v$ kills signs, powers of two and squares. Because $U$ has even valuations at all odd places, $\prod_{v\mid2}\chi_v(U)=1$. If the four vertices lie on two cosets and every edge connecting different cosets satisfies
$$
                   (i+j)/(i-j)\in\pm\langle2\rangle
                     \quad\text{in }\mathbb F_p^\times,                  \tag{3}
$$
then (1) still holds.

Indeed, at each $v$ first choose the signs making all four roots one modulo four. Let $U_v^+$ be their local edge product. An edge for which signs differ in the original choice contributes a correction to the character of $U_v^+$ equal to
$$
                \chi_v\big(h(A_i-A_j)/(4T_1)\big).
$$
This uses the difference of squares and $\chi_v(-1)=1$. For all edges satisfying (3) this correction is the same at a given $v$. The denominators $(z_0-\eta_i)(z_0-\eta_j)$ in $A_i-A_j$ are squares. Put $S_t=\zeta^{t/2}-\zeta^{-t/2}$. Then
$$
 \eta_i-\eta_j=S_{i+j}S_{i-j}
        =\pm S_{i-j}^2\,\frac{\sigma_2^k S_{i-j}}{S_{i-j}}
$$
for a suitable $k\ge0$, using the doubling automorphism on the full cyclotomic field. The $S_t^2$ for $t\ne0$ all agree modulo squares in $K$. The quotient lies in $K$, and its norm at $v$ is $\pm1$. Indeed multiply its translates under $\sigma_2^a$ for $0\le a<[K_v:\mathbb Q_2]$. After cancellation only signs remain, since $\sigma_2^{[K_v:\mathbb Q_2]}$ acts on $S_t$ by a common sign. This proves the claim.

There are evenly many changes of sign on the cycle, all on edges between cosets. So $\prod_{v\mid2}\chi_v(U_v^+)=1$. The preceding expansion computes the product of the local norms as one modulo four, hence one modulo eight by the character condition. This again gives (1).

## Longer cycles

Allow any collection of closed walks of **even total length** with no edge from an index to itself. Each edge must either have both ends in a common doubling coset or satisfy (3). Vertices and edges may repeat. Then
$$
                \sum_{ij\ \mathrm{edge}}\operatorname{Tr}(A_iA_j)=0.        \tag{4}
$$
Indeed cuts count evenly on each walk. If all edges have a common valuation, the even total length suffices. At the dyadic places all sign corrections cancel as above. In the expansion, consider every visit to a vertex separately before identifying repeated variables. Each visit contributes $d_i+d_i^2$, of trace zero, and each edge contributes $d_id_j$. Replacing $d_i$ by $A_i+A_1$ leaves just the stated sum since each vertex occurs evenly among endpoints and the total length is even. For length two the two mixed edge terms cancel, as required.

In particular put $g_r=\operatorname{Tr}(A_1A_r)$ and take the set of step classes $r\ne1$ belonging to $\langle2\rangle$ or satisfying $(1+r)/(1-r)\in\pm\langle2\rangle$ in the full residue group. On this set
$$
                         g_r=C+\chi(r)
$$
for some bit $C$ and a homomorphism $\chi$ to the binary additive group on the subgroup generated by the steps. In fact (4) says the sum of the $g_r$ is zero on every even-length word of product one. All odd-length words of product one have the same sum, by concatenation. Choose this sum for $C$, or zero if no odd word exists. Then every word of product one gives zero sum of $g_r+C$, proving the claim since inverse steps are allowed and have the same $g_r$. If $p\equiv3\bmod4$, the group has odd order, so all these $g_r$ are equal. For example 2 and 3 are always available since $(1+3)/(1-3)=-2$.

## Checks

Run `python3 audit_edge_cycle.py` with SymPy. The [script](audit_edge_cycle.py) checks the expansion on 256 scalar tuples and the parity of all 16 cuts. For the 89 primes from 17 through 499 it compares 10,703 binary trace products from cyclotomic arithmetic with the sign overlaps in [the Gram proof](gram.md), and checks 7,355 instances of the orbit identity used to cancel the sine norms. These tests do not establish the global square hypothesis or its consequences in arbitrary degree.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and testing.
