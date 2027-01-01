# One generator, all triangles

[Terminal obstruction](terminal-trace.md) · [Algebraic halves](shared-halves.md) · [Compressed example](shared-mask.md) · [Weaker class hypotheses](orbit-ambiguity.md) · [Lean](JointRadical.lean) · [Calculation](joint-radical.py) · [Output](joint-radical.txt)

**Paper reduction.** Suppose the starting ratios are squares throughout one cyclic orbit. A single generator square root controls all the real and dyadic signs. We give a binary system that incorporates every even cycle of root sums on the orbit. It uses only unit reciprocity once the square ratios are given. It can rule out the shallow input and force alignment at **every** greater depth with the same matrix. The [next argument](terminal-trace.md) shows how alignment gives a contradiction at depth three and identifies the obstruction at unbounded depth.

## 1. Inputs and unknowns

Use the admissible pairs, indices $p,2p$, and centers $c$ in [the prime descent](orbit-descent.md#starting-the-descent). Let $K=\mathbb Q(\zeta_p)^+$, $d=(p-1)/2$, $B=\mathcal O_K/2$. To avoid confusing a position with an exponent, take $g$ of order $h\ge4$ in the real Galois group and index positions $i=0,\ldots,h-1$. The branch point $a_i$ is the trace $\eta_{g^i}$ at infinity, and $1/(\eta_{g^i}-c)$ at a finite center. Write
$$
       F_i=1-ta_i,\qquad t=2^m q,\quad q\in\mathbb Q\cap\mathbb Z_2^\times,
       \quad m\ge2,\qquad \lambda=t/4\bmod 2 .
$$
The row $Q\equiv2\bmod4$ is separate. For $c=\pm2$ only $m\ge3$ is required. We assume $F_i\ne0$ and $gF_0/F_0$ is square in $K$. This can follow from a global class argument at failure. It is a genuine hypothesis.

Take $v^2=gF_0/F_0$ and define
$$
       s_i=\prod_{l<i}g^l v,\qquad s_i^2=F_i/F_0,\qquad
       b=(v-1)/2\bmod2,\quad b_i=(s_i-1)/2\bmod2 .
$$
The residues of all these units at two are 1. In the binary algebra
$$
 A(b)=b^2+b=\lambda(a_0+a_1),\qquad b_i=\sum_{l<i}g^l b.                 \tag{1}
$$
A solution to (1) has just one unknown bit per dyadic place of $K$ once a particular solution is fixed. At a real embedding $u$ let $n(u)$ be the negative-sign bit of $v$. The sign of $s_i$ there is $n_i(u)=\sum_{l<i}n(ug^l)$. Include the relation $b_h=n_h(u)$ for every $u$, with the right side embedded as a rational bit. Indeed $s_h=\pm1$. The change $v\mapsto-v$ adds 1 to $b$ and to every $n(u)$.

We want to deduce $\lambda=0$ and $b\in\{0,1\}$. This latter assertion means the same bit at every dyadic place, so one global sign change gives $b=0$ and then $s_i\equiv1\bmod4$ for **every** $i$.

## 2. An edge formula also valid at depth three

Use $\delta x=(\sigma_2 x-x^2)/2\bmod2$ on dyadically integral elements and $L(x)=\delta x/x^2$ on units. For nonunits take the unit part at each place before applying $L$. Put $D_{ij}=L(a_i-a_j)$ for distinct indices. The following calculation works more generally with $s_i^2=F_i/P_0$ for a common $P_0\equiv1\bmod4$.

Set $c'=(s_i+s_j)/2$, $d'=(s_i-s_j)/2$ and $w=b_i+b_j$. Their residues are $1+w,w$ and their product is $(t/4)(a_j-a_i)/P_0$. Thus
$$
  L(c')+L(d')=D_{ji}+L(q).
$$
Since $c'+d'=s_i$ and $\delta(x+y)=\delta x+\delta y+xy$ after reduction, the sum of the two unnormalized digits is $b_i^2+\lambda(a_i+a_j)$. At $m=2$ both factors are units. At greater depth the unit has residue 1 and the other has valuation $m-2$. For $m=3$ the latter contributes $(a_i+a_j)^2$ to the unnormalized sum since $\delta(2x)=x^2\bmod2$. For $m>3$ it contributes zero. Consequently
$$
 (1+w)^2L(c')+w^2 L(d')=b_i^2+C_{ij},\quad
 C_{ij}=\begin{cases}a_i+a_j&m=2,\\ (a_i+a_j)^2&m=3,\\0&m>3.\end{cases}
$$
Elimination gives
$$
 L((s_i+s_j)/2)=b_i^2+(b_i+b_j)^2(D_{ji}+L(q))+C_{ij}.              \tag{2}
$$
All powers of two have been stripped locally. In particular using the unit formula directly for both factors at $m=3$ would be invalid. See [edge](JointRadical.lean).

## 3. The simultaneous equations

Write $T_{ijk}$ for the product of the three edge averages on a triangle. In (2) both $C_{ij}$ and the $L(q)$ term are sums of vertex terms and cancel around the triangle. Put
$$
   e_{ij}=b_i^2+(b_i+b_j)^2D_{ji},\qquad
   l_{ijk}=e_{ij}+e_{jk}+e_{ki}.
$$
These edges are symmetric because $D_{ij}+D_{ji}=1$. The digit of $T_{ijk}$ is $l_{ijk}$. Squaring is binary linear. At a real embedding the sign of the triangle is the sign of its middle vertex ordered by $a_i$: the largest absolute square root dominates twice, and the order of the squares is affine with nonzero slope in $a_i$. Denote the resulting bit by $N_{ijk}(u)=n_{\mathrm{middle}(u)}(u)$. This needs neither the slope sign nor the height.

For any two triangles $T,T'$ their product has everywhere even valuations. At an odd place rescale the roots in both triangles by the same factor to make the minimum valuation zero. The six factors preserve parity under this change. The differences of squares have common valuation since the $a_i-a_j$ are units off $p$ and have equal valuation at $p$, by the trace factorization in [the base argument](orbit-descent.md). If the common valuation is zero every sum is a unit. Otherwise the reduced roots are equal up to sign, and on each triangle an even number of edges change sign. On those edges the sum has the common valuation and elsewhere it is a unit. At two each triangle itself has even valuation since, for $m>2$, an edge contributes $m-2$ just when its two bits differ.

For any unit $U$ take the reciprocity equation
$$
   \operatorname{Tr}_{B/\mathbb F_2}((l_T+l_{T'}) L(U))
       =\sum_{u} (N_T(u)+N_{T'}(u))\,N_U(u).                       \tag{3}
$$
Here $N_U$ denotes the sign vector of $U$. This uses [quadratic reciprocity in the dyadic digit convention](orbit-ambiguity.md#2-reciprocity-with-extra-variables). We need no recovery of individual signs from digits. The sign unknowns are shared across the **entire** system. This extends the [earlier four-edge argument](../sieve/cycle.md) and [two-triangle cancellation](two-triangles.md).

**Completeness for even cycles.** For each fixed $U$, label the edge by the sum of its trace contribution and its real contribution. For the real part take the sign of the dominating endpoint. Its identity on each embedding can be chosen by ordering the $a_i$ and taking the larger, since swapping to the smaller throughout changes a closed walk by the sum of two endpoint bits on every edge, hence by zero. Requiring all triangle sums through position 0 to equal that of a single reference triangle forces each edge label to be $w_i+w_j+k$ with a common $k$. Take $w_0=k$, $w_i$ the label of $0i$ otherwise. This proves cancellation for every closed walk of even length. Conversely comparing two triangles through 0 is an even closed walk. See [fan](JointRadical.lean). Thus the full family of tests against these units costs only $\binom{h-1}2-1$ comparisons per unit. A subset can already suffice. This statement concerns the reciprocity tests, not the sufficiency of those tests for a rational point.

## 4. Verification and the limit of the first equations

Run `python3 -B joint-radical.py` with SymPy and assertions enabled. Use $h=d$ and a primitive-root generator. The trace basis $\eta_i$ is self-dual over the binary field by $\eta_i\eta_j=\eta_{i+j}+\eta_{i-j}$ and the absolute traces. The units are $-1$ and $(\eta_j-\eta_1)/(2-\eta_1)$ as in [the base proof](orbit-descent.md#2-retain-just-the-necessary-square-classes). The program solves (1) by propagation on doubling cycles. If the shallow right side is insoluble it directly imposes $\lambda=0$. Elimination prioritizes real sign variables and then dyadic bits. The lowest bit is $\lambda$. Its pivot excludes all shallow candidates. One remaining dyadic dimension then forces the common bit, since the script verifies the global negation lies in the kernel row by row.

[Output](joint-radical.txt) records how many triangle comparisons were used, each against the unit list. All 13 benchmark primes force alignment at all five centers. The three applicable shallow rows are excluded throughout. As a control the unused shallow rows at $\pm2$ remain consistent, as they must since the opposite center gives square ratios. This checks necessary conditions assuming the full orbit of ratios square. In particular the earlier results at primes with class obstructions do **not** automatically supply that full-orbit premise.

**A genuine limit.** At $m\ge3$ the simultaneous equations always admit $b=0,n=0$. No number of additional even cycles of this kind can contradict that assignment. The mathematical role of this system at depth is to synchronize the roots so that the *next* obstruction applies. The [terminal theorem](terminal-trace.md) supplies that obstruction uniformly for split primes with sufficient span, and directly at $m=3$. The shared signs of the first square roots do not automatically synchronize the later halvings.

[check-joint-radical.sh](check-joint-radical.sh) takes the twelve [previous arguments](check-closed.sh) and the directory containing its output as argument thirteen. See [Lean checks](joint-radical-checks.txt) and [kernel replay](joint-radical-kernel.txt). The files cover selected algebra, rank and sign implications. Arithmetic, divisor and class-field inputs and the complete computational certificates are paper proofs and Python checks.
