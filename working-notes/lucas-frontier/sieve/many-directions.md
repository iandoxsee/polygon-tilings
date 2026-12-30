# Independent dilates on any fixed subgroup

**Extension.** The [uniformity argument](growing-directions.md) allows the number of directions to grow with the prime.

**Proof draft for independent review.** This extends [the two-direction argument](symmetry.md) from a symmetry to a binary relation of arbitrary fixed length on a multiplicative subgroup. It allows exceptions in the congruence on powers of two. The cost is a stronger size bound on the largest prime factors of the first index.

## Statement

Use the [return hypotheses](period-switch.md). The integer coefficients $P,Q$ are nonzero and coprime, $P^2<4Q$, and the characteristic roots have nontorsion ratio. Let $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. An odd prime $q$ outside $Q(P^2-4Q)$ first divides at $H=2^c h$ with $h$ odd, $h\ge5$. Put $a=\operatorname{rad}(h)$, and let $A_i$ be the product of its $i$ largest primes, using all if there are fewer. A witness at an index first divides there, avoids the discriminant and occurs to odd valuation.

Fix an integer $n\ge2$ and $0<\varepsilon<1/f$, where $f=\varphi(2n)$. Assume
$$
 n\mid (q-1)/2,\qquad A_{n+1}\le q^{1/f-\varepsilon}.\tag{1}
$$
For all sufficiently large $q$ depending only on $n,\varepsilon$, if a witness is missing at any $Hq^b$, $b\ge1$, the $n$ dilates of the projected word $Y$ by the subgroup of order $n$ in $G=\mathbb F_q^\times/\{\pm1\}$ are **linearly independent modulo constants** over $\mathbb F_2$.

**Consequence.** Write $d=(q-1)/2=2^e m$ with $m$ odd. Fix an odd divisor $s>1$ of $m$. Assume a power of two is $-1$ modulo **$m/s$**, allowing modulus one. Use (1) with $n=s$ if $e=0$ and $n=2s$ otherwise. Then for sufficiently large $q$ there is a witness at **every** $Hq^b$, $b\ge1$. No test of signature dimension or angle is required. In particular one can remove an entire factor of three from the modulus as follows.

| Prime | Size hypothesis when $3\mid m$ and inversion holds modulo $m/3$ |
|---|---|
| $q\equiv3\pmod4$ | $A_4\le q^{1/2-\varepsilon}$ |
| $q\equiv1\pmod4$ | $A_7\le q^{1/4-\varepsilon}$ |

Earlier [short rotations](small-rotation.md) used restrictions on the number and spacing of the divisor steps. Here the number of primes of $a$ is unbounded and either coefficient parity is allowed. This does not give a uniform threshold as $s$ grows. It leaves open what happens for arbitrary $q$.

To see the consequence, use the [self-pairing](symmetry.md#7-a-symmetry-without-measuring-signatures) for $F=Y+\mathbf1$. Its binary group-ring element satisfies $FF^*=0$, with star inverting group elements. Project onto the quotient of $G$ by the subgroup of order $s$, adding coefficients on each fiber. The same identity holds there. The inverse of every $(m/s)$th root of unity in characteristic two is Frobenius conjugate to itself. Thus the projected polynomial and its reciprocal have the same multiplicity at each such root. Each multiplicity is at least $\lceil 2^e/2\rceil$, by the product identity modulo $X^{d/s}-1$. If $e=0$ the projection vanishes. Otherwise it is killed by $1+X^{d/(2s)}$, so summing the two members in each involution pair gives zero. Either way the sum of the $n$ dilates of $F$ is zero, contrary to the independence claim.

## 1. Differentiating a relation

By [the projection and parity argument](period-switch.md#2-the-projected-word), $q\equiv\pm1\bmod a$ and on nonzero residues the even binary word
$$
 Y(y)=\sum_{t\in(k,l)}\ \sum_{|y+vq|\le t}u(y+vq),\qquad
 u(y)=[(y,a)=1]
$$
is nonconstant. Count both radii even if they agree. Here $k$ is the moving cutoff and $l=0,\lfloor hq/6\rfloor$ or $\lfloor hq/3\rfloor$. Extend the formula to zero. For fixed lists of $v$ each summand is a translate of $u$ in the integer variable $y$. One step shifts each list by one, forward or backward, because $q\equiv\pm1\bmod a$. Hence $D(y)=Y(y+1)+Y(y)$ on an interval where both positions use the same lists is the sum of at most four translates of $u$.

Take $j$ of order $2n$ in the prime field and $h_i=j^i$, $0\le i<n$. Suppose a nonempty subset $B$ of these indices satisfies
$$
 \sum_{i\in B} Y(h_i x)=\text{constant}\qquad(x\ne0).\tag{2}
$$
Write $\Delta_v Z(y)=Z(y+v)+Z(y)$. Apply the commuting differences $\Delta_{1/h_r}$ for $r\in S$, for any nonempty $S\subseteq B$. The result is
$$
 \sum_{i\in B} L_{i,S}(h_i x)=0,\qquad
 L_{i,S}(y)=\prod_{r\in S}\Delta_{h_i/h_r}Y(y).\tag{3}
$$
At most $2^n$ inputs are exceptional because a translate may meet zero in (2).

For $i\in S$ there is a unit step $\Delta_1$. Each $L_{i,S}$ is then a sum of at most $2^{|S|-1}$ shifts of $D$. Away from boundedly many exceptional positions these are **piecewise sums of at most $2^{n+1}$ translates of $u$**, with boundedly many intervals. All bounds on counts of pieces below may depend on $n$. Use representatives $0,\ldots,q-1$, subdividing at every wrap and every list change in the shifted arguments.

The obstacle is that the arguments in (3) are correlated. At $n=3$ they satisfy $j^2x=jx-x$ since $j^2-j+1=0$. We keep the exact correlations and vary the residue at one position while averaging out the others.

![At three directions the third coordinate is the difference of the first two.](many-directions.svg)

## 2. A graph of dimension f

Write $\zeta$ for a primitive complex $2n$th root. Let $v_i\in\mathbb Z^f$ record $\zeta^i$ in the basis $1,\zeta,\ldots,\zeta^{f-1}$. In the box $[0,q)^f$ use the graph
$$
 X=(x,jx,\ldots,j^{f-1}x)\bmod q.
$$
Its $i$th argument is $v_i\cdot X\bmod q$. Every two distinct forms are independent modulo **every** prime. Indeed proportionality would imply $\zeta^{i-i'}$ is an integer scalar $c$ modulo a prime $p$ in $\mathbb Z[\zeta]$, since both powers are units. Then $(\zeta^{i-i'}-c)/p$ is an algebraic integer in the smaller cyclotomic field generated by $\zeta^{i-i'}$. This is impossible in the integral power basis of that root, whose order exceeds two. We use here the standard integral basis theorem for cyclotomic fields. Consequently every pair is surjective onto pairs of residues modulo any squarefree integer by CRT.

The unrestricted graph lattice has determinant $q^{f-1}$ and shortest length $\gg_n q^{1-1/f}$. For the latter, pigeonholing gives a nonzero polynomial $U$ of degree below $f$, coefficients $O_n(q^{1/f})$, with $U(j)=0\bmod q$. Take the coefficient vectors of $\zeta^i U(\zeta)$ for $0\le i<f$. They are independent over the rationals, have the same coefficient bound, and pair to multiples of $q$ with every graph vector. Here $\Phi_{2n}(j)=0\bmod q$ since $j$ has order $2n$. A vector shorter than a sufficiently small constant times $q^{1-1/f}$ pairs to zero with all of them and so is zero.

In an axis-parallel box of side lengths at most $q$, impose any lists of affine-linear congruences on $X$ at primes $p\mid a$. If consistent, the number of graph points in the box subject to these restrictions equals
$$
 \frac{\operatorname{vol}(\text{box})}{q^{f-1}}
       \prod_{p\mid a}\frac{\#\text{allowed vectors modulo }p}{p^f}
       +O_n(q^{1-1/f}),\tag{4}
$$
where allowed vectors satisfy the imposed equations, and boxes are half-open. For inconsistent equations both counts vanish. Indeed the graph and the congruences have independent indices by CRT. The resulting lattice coset inherits the shortest-vector bound.

For the uniform error in (4) let $\lambda_1,\ldots,\lambda_f$ be the successive Euclidean minima of the restricted lattice. If $\lambda_f>\sqrt f q$, the points in the box lie in a proper affine subspace, so packing bounds their number by $O_n((1+q/\lambda_1)^{f-1})$. The volume term obeys this bound too by Minkowski's second theorem, $\det\Lambda\gg_f \lambda_f\lambda_1^{f-1}$. Otherwise take $f$ independent vectors of length at most $\lambda_f$. In each coset of the sublattice they generate, tile by their half-open parallelepipeds. Only cells within $O_f(\lambda_f)$ of the box boundary can affect the discrepancy. After summing over the cosets, the error is $O_f(q^{f-1}\lambda_f/\det\Lambda)$ by the volume of this boundary neighborhood. This proves (4) in both cases.

## 3. Recovering a word on one long interval

Set $\eta=\varepsilon/(2f)$ and $L=q^{1-\eta}$. We prove by descending induction on $|S|$ that for each $i\in S$ the formal word of $L_{i,S}$ on **each** regular interval of length at least $L$ vanishes on all residues modulo $a$. Use the partition of §1, keeping exceptional positions as singletons.

Start with $S=B$. At a later stage, for $i\notin S$ the induction hypothesis applies to
$$
 \Delta_1 L_{i,S}=L_{i,S\cup\{i\}}.
$$
Thus $L_{i,S}$ is constant on each of a bounded number of intervals outside a union of a bounded number of intervals of lengths at most $L$. No formula for those constants is needed. Only indices $i\in B$ enter here.

Fix a target $i\in S$ and a long regular interval of its argument. There is a box inside $[0,q)^f$ with all sides $\gg_n L$ on which the target stays in this interval, each other argument stays on one regular piece or one of the constant intervals just obtained, and each form uses a fixed wrap modulo $q$. To see this, start with a uniform continuous point on the torus of side $q$. Any two forms modulo $q$ are independent uniform coordinates since their integer coefficient rows have rank two. Restrict the target to the middle third of its interval. Conditionally, the fraction hitting short pieces or a boundary neighborhood of width $L$ for another form is $O_n(L/q)$, so these events can be avoided. Now take a sufficiently small box about the resulting point, trimming it at coordinate boundaries if necessary. Integer intervals here are regarded as half-open intervals by taking the right edge one beyond the last integer.

On this box the $i\in S$ terms of (3) have formal expressions $F_i(v_i\cdot X-c_iq)$ with fixed integers $c_i$ and at most $M=2^{n+1}$ translates of $u$ in each $F_i$. The other terms are constant. We first realize (3) with only the small prime factors of $a$ active. Let $a_0$ be the product of those at most $nM$. At each of the larger primes require every translate in every term to avoid zero. This is possible by the union bound. For **any** fixed vector $X\bmod a_0$ and these avoidances, (4) with inclusion-exclusion counts at least
$$
 q^{1-f\eta-o(1)}-O_n(q^{1-1/f+o(1)})
$$
points. Indeed the cost of fixing $X\bmod a_0$ is bounded in terms of $n$. At each larger prime there are at most $nM$ forbidden hyperplanes, with free proportion at least $1-nM/p$. Their product is $q^{-o(1)}$. There are at most $(2^{nM})^{\omega(a)}=q^{o(1)}$ inclusion-exclusion terms, using $\omega(a)=o(\log q)$. We can discard all exceptional inputs to (3).

The resulting relation holds for every vector modulo $a_0$, with each $u$ replaced by $u_{a_0}(z)=[(z,a_0)=1]$. Each term from $S$ must now be constant as a function of its own residue. Fix its form and sum over the fiber. Every other form occurs equally often at each residue by pairwise surjectivity. The fiber has odd cardinality $a_0^{f-1}$, so the fixed term survives and the rest contribute a constant.

Finally no larger primes can change that constant. Otherwise, for some fixed target residue modulo $a_0$, the [minimal-intersection argument](symmetry.md#2-how-many-primes-does-it-take-to-change-a-bit) would change it with at most $n+1$ larger primes specified. Indeed $r$ indispensable deletions need $2^r-1\le M$, giving $r\le n+1$. Specify those residues at the target form and keep the other forms free of zeros at the same primes. Conditional on the target form, each other form is uniform there, so at least $1-nM/p$ of the fiber remains. Elsewhere keep the previous defaults. The main term in (4) after inclusion-exclusion is now at least
$$
 q^{1-f\eta-o(1)}/A_{n+1}\ \ge\ q^{1-1/f+\varepsilon/2-o(1)},
$$
still larger than the error. This changes just one term in (3), a contradiction. Therefore each target word is constant on all residues modulo $a$. Its sum over the odd period $a$ is even since $\varphi(a)$ is even. Thus it vanishes, completing the induction.

## 4. A short support contradicts the relation

Use $S=\{i\}$, retaining the natural partition where the argument and its successor have the same lists. Then $D$ is formally zero on every long piece. On a long interval for $Y$ (say length at least $2L$), this gives translation invariance by one for its formal word. It too has even weight on an odd period, so vanishes.

As in [the short interval argument](symmetry.md#5-short-intervals-cannot-carry-the-support), at most one nonempty piece of $Y$ in the positive half can have length below $2L$ for sufficiently large $q$. It is at an endpoint or touches a reference cut within one grid step of a sixth. Across its boundary with a long neighbor exactly one translate of $u$ changes. Thus if there is a short interval of length $R$, its hit count is $\gg Rq^{-o(1)}$ as soon as $R$ exceeds a fixed positive power of $q$, by inclusion-exclusion. There must be a hit because $Y$ is nonconstant, and the support lies in this interval and its negative.

The constant in (2) must now be zero by sparsity. Every hit must have a companion in another direction. For a fixed $i\in B$ and a hit $y=h_i x$, the companion is $z=h_k x$ with $k\in B$ different from $i$. On the graph $z=(h_k/h_i)y$ every nonzero vector has length $\gg_n q^{1/f}$. Indeed if $v$ is the order of $h_k/h_i$ modulo $q$, the nonzero integer
$$
 N_{\mathbb Q(\zeta_v)/\mathbb Q}(z-\zeta_v y)
$$
is divisible by $q$ and has size at most $(|z|+|y|)^{\varphi(v)}$, with $\varphi(v)\le f$ and $v>2$. This also covers a zero coordinate. Reducing $6y,6z$ to least absolute residues therefore gives $R\gg_n q^{1/f}$. For each companion direction, the two possible rectangles with $y$ in the positive short interval contain at most
$$
 O_n(1+Rq^{-1/f}+R^2/q)
$$
graph points by the planar lattice count. Summing over the bounded number of directions contradicts the lower bound for the hit count. This proves the claim.

## 5. A warning about the threshold

At $q=241$, $h=5$, $s=3$ the old inversion test fails modulo 15, and succeeds modulo 5. A nonconstant mask with $k=398,l=401$ has **zero sum of all six dilates**. In fact the only contributing positive positions are 399 and 401 since 400 is not a unit. Their ratio modulo 241 has sixth power $-1$, so the two positions give the same orbit and cancel. This is an obstruction to dropping the threshold in the combinatorial claim. It gives no example of failure for the Lucas sequence.

The table sweeps every cutoff from zero to $\lfloor hq/2\rfloor$ against all three references, counting with multiplicities. Each row fails inversion modulo $m$ and passes modulo $m/s$.

| $q$ | $h$ | $s$ | Directions | Nonconstant masks | Dependent modulo constants |
|---:|---:|---:|---:|---:|---:|
| 79 | 5 | 3 | 3 | 589 | 0 |
| 241 | 5 | 3 | 6 | 1,804 | 2 |
| 271 | 17 | 5 | 5 | 6,908 | 0 |
| 761 | 5 | 5 | 10 | 5,704 | 0 |
| 239 | 5 | 7 | 7 | 1,789 | 0 |
| 281 | 5 | 7 | 14 | 2,104 | 1 |

The [finite checks](audit_many_directions.py) test the linear forms, mixed differences and full orbit sums. These are computational checks, separate from the proof and from the character and reciprocity inputs. No Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
