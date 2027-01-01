# Arbitrarily many halvings on one doubling orbit

[Two-place norm and graph proof](two-place-norm.md) · [Geometric limit](radical-recursion.md) · [Independent torsion audit](quartet-torsion.md) · [Lean induction](RecursiveNorm.lean) · [Lean parity test](OrbitParity.lean)

**Proof draft for independent review.** For the prime family below we can synchronize as many halvings as the input requires. At the final halving we allow every possible local torsion correction and derive a contradiction. Only the labels in **one doubling orbit** are used in the recursive part. This removes the need to prove joint alignment between orbits.

The mechanism changes along the way. A common square root supplies the first halves. Local norms modulo eight then force agreement on suitably chosen quartets at every intermediate step. The same two-bit equations at the end have a nonzero right hand side. The [geometric calculation](radical-recursion.md) explains why one should expect to need an arithmetic ingredient. In the connected tower of all four-root curves on a fixed set of labels, independent choices are already available geometrically at the **fourth** division.

## 1. Statement for Lucas sequences

Take coprime nonzero integers $P,Q$ with $P^2-4Q\ne0$ and nontorsion characteristic root ratio. Put $U_0=0,U_1=1,U_{k+2}=PU_{k+1}-QU_k$. A witness is an odd prime away from the discriminant dividing $U_n$ to odd order and dividing no earlier positive-index term.

Let $p>2^{43}$ be a prime satisfying

* $p\equiv65\pmod{96}$, equivalently $p\equiv1\pmod{32}$ and $p\equiv2\pmod3$,
* doubling has order $f=(p-1)/4$ modulo $p$ up to sign,
* the circular units have full binary digit rank in the real cyclotomic field, as defined below.

**Claim.** For every admissible pair there is a witness at every
$$
                        n=2^a p^b,\qquad a\ge0,\quad b\ge1 .
$$
The bound on $p$ comes solely from the character sum in the graph argument. It is a **lower** bound for that argument, with no upper bound on $p$, the coefficients or the number of halvings. There is no claim that infinitely many primes satisfy the hypotheses. The order and unit rank requirements remain substantial. In particular this does not prove the rule at every index above 30.

A second version replaces the size and congruence conditions by $p>30$, $p\equiv17\bmod48$ and the existence, at each center, of one quartet in the doubling orbit passing the explicit test of §4. Keep the order and rank requirements. The [audit](audit-recursive.txt) gives examples, including $929,977,1361,1409,1697$. These are applications of the criterion and may overlap earlier work.

## 2. From a failure to a single aligned orbit

By [liftAll](FiveStops.lean) it suffices to treat $p,2p$ for every coefficient pair. A first occurrence at two has index at most three by the recurrence modulo two. For $Q\equiv2\bmod4$ use the earlier arguments for [positive](trace-screen.md#a-uniform-check-in-the-real-root-case) and [negative](../sieve/squarefree-complete.md) discriminant at squarefree indices. This is a dependency on earlier paper proofs.

Write $\zeta=\zeta_p$, $\eta_i=\zeta^i+\zeta^{-i}$, $K=\mathbb Q(\eta_1)$, $G=(\mathbb Z/p)^\times/\{\pm1\}$, $d=|G|=2f$, $\sigma=\sigma_2$ for doubling, and $D=\langle\sigma\rangle$. There are exactly two places above two, both unramified of degree $f$. Put $B=\mathcal O_K/2$ and
$$
 L(u)=(\sigma u-u^2)/(2u^2)\bmod 2
$$
on dyadic units, removing local even powers of two on classes with even valuations. Require the digits of $-1$ and the sine units $E_i$ of [§3 of the norm argument](two-place-norm.md#3-a-four-color-extension-property) to span $B$. The digit is additive on products and kills squares. By Dirichlet and the prime circular unit index formula this rank gives odd ordinary class number and injectivity of the digit on units modulo squares. Indeed the circular units span the full unit group modulo squares, so their finite index is odd. Every class with even finite valuations is represented by a unit by principalizing the square root ideal. Thus zero digit detects the trivial class.

For $p,2p$ respectively let $s=1,-1$ and $z=s(P^2/Q-2)$. Assume failure. Use the [starting valuation calculation](individual-collapse.md#2-arithmetic-input) for $B_i=sQ(z-\eta_i)$. Their valuations are even except possibly at the unique place over $p$, where the common parity cancels in ratios. Use these parameters.

| Row | Center $c$ | $t$ | $a_i$ | $m=v_2(t)$ |
|---|---|---|---|---|
| $4\mid Q$ | $\infty$ | $1/z$ | $\eta_i$ | $\ge2$ |
| $2\mid P$ | $\pm2$ congruent to $z\bmod8$ | $z-c$ | $1/(\eta_i-c)$ | $\ge3$ |
| $PQ$ odd | $\pm1$ congruent to $z\bmod4$ | $z-c$ | $1/(\eta_i-c)$ | $\ge2$ |

Nontorsion excludes zero parameters. All $F_i/F_j$ for $F_i=1-ta_i$ are squares. In fact $F_i/F_j$ at finite centers is $B_i/B_j$ times $(c-\eta_j)/(c-\eta_i)$. The added factors are ratios of units for $c=\pm1$, and squares for $c=\pm2$ by the sine identities. At every center $F_i/F_j$ is 1 modulo four and hence has zero digit.

### Shallow inputs and trace one

Write $\operatorname{Tr}_v$ for the absolute residue trace. For $m=2$, a square root of $F_i/F_j$ has form $1+2u$ with $\bar u^2+\bar u=\bar a_i+\bar a_j$. Hence the traces of the $a_i$ would be constant across labels at each place. This is impossible in the two rows admitting $m=2$.

Indeed at infinity the **sum** of the two traces on $a_1$ is one by the rational trace of $\eta_1$. At the odd centers use $w_i=1/(1+\bar\zeta^i)$ in the full cyclotomic residue algebra. Then $\bar a_i=w_i+w_{3i}$, with $w_{-i}=1+w_i$. The sum over all sign classes of $w_i+w_{3i}$ is the parity of the number of sign changes on multiplying representatives by 3. By Gauss's lemma this is one since $(3/p)=-1$. Thus in either case the traces at the two places differ, and conjugating by a generator of $G$ swaps them. At the even centers $\bar a_1=w_1+w_2$, so the trace telescopes to $w_1+w_{2^f}=1$ at **each** place since $f$ even implies $2^f=-1\bmod p$ by minimality up to sign. We have also proved that at every center some place has $\operatorname{Tr}_v(\bar a_1)=1$.

### Deep inputs

Assume $m\ge3$. For a generator $g$ of $G$ take $u^2=g(F_1)/F_1$ in $K$, and write $\sigma=g^l$. Set $U=\prod_{j=0}^{l-1}g^ju$. Then $U^2=\sigma(F_1)/F_1$ and
$$
                       g(U)/U=\sigma(u)/u .
$$
The residue of $(u-1)/2$ is idempotent since $u^2\equiv1\bmod8$, hence fixed by $\sigma$. Thus $g(U)/U\equiv1\bmod4$ simultaneously at both places. The residue of $(U-1)/2$ is fixed by $g$ and therefore is a single bit, as $B^G=\mathbb F_2$. Negate $U$ if needed to get $U\equiv1\bmod4$ everywhere over two.

Products of successive $\sigma$-translates of $U$ now give aligned square roots of $F_i/F_1$ for **all $i\in D$**. Use representatives with exponents $0,\ldots,f-1$. No condition is needed on the complementary coset. This is the cyclic argument of [the earlier descent](../sieve/cycle.md) applied before restricting the labels.

## 3. A trace obstruction inside one orbit

Here is the replacement for the [full-set trace argument](terminal-trace.md#1-why-a-quartet-must-work), which uses spectators outside the orbit. Let $8\mid f$ and choose a place with $\operatorname{Tr}(x)=1$ for $x=\bar a_1$. The orbit consists of $x_i=x^{2^i}$ indexed modulo $f$. The roots are distinct after reduction since a primitive $p$th root still has order $p$.

**Lemma.** Some four distinct positions have
$$
                     \operatorname{Tr}((x_i+x_j)(x_k+x_l))=1 .
$$
Suppose otherwise. Put $h(j)=\operatorname{Tr}(x_0x_{2j+1})$. The positions $0,2,2j+1,2j+3$ are always distinct. Expanding the assumed zero gives
$$
                  h(j)+h(j+1)+h(j-1)+h(j)=0 .
$$
Symmetry gives $h(-1)=h(0)$, so all odd-lag values are equal.

Set $y=\sum_{i\ {\rm even}}x_i$. Then $y^2$ is the sum at odd positions and $y+y^2=1$, so $y\,y^2\ne0$. On the other hand
$$
                y\,y^2=\sum_{j=0}^{f/4-1} h(j) .
$$
Each unordered even-odd pair occurs once. Orient it by the unique forward cyclic distance less than $f/2$, which is odd since the ends have opposite parity. There are no antipodal terms. At a fixed distance $2j+1$ summing over the $f$ starting positions gives exactly the absolute trace. Since $f/4$ is even the sum vanishes, a contradiction.

The [Lean parity module](OrbitParity.lean) checks the recurrence, reversal of the long distances, and contradiction from the trace and sum identities. Trace interpretation and cyclic reindexing into distance classes are on paper. The argument needs the trace-one factor. At trace zero the even-position sum can be either bit.

## 4. A uniform contradiction including the last correction

For each quartet $a,b,c,e$ of roots indexed in $D$ put
$$
 R=(a-c)(b-e),\quad T=(a-e)(b-c),\quad S=R-T=(a-b)(c-e).
$$
Here $c$ denotes a root. Use the [two-place norm proof, §§1–2](two-place-norm.md#1-two-local-norm-bits). For a local unit define $d_v,n_v$ by writing its norm to $\mathbb Q_2$ modulo eight as $(-1)^{d_v}5^{n_v}$. For global classes of even valuations the norm to the quadratic fixed field gives
$$
                       n_1=n_2=d_1+d_2 .
$$
The input here is $p\equiv1\bmod16$, two places and full digit rank. In particular the sign and second bit are separate conditions.

At place $v$ set $r_v=d_v(R),t_v=d_v(T),s_v=d_v(S)$ and form
$$
 A_v=\begin{pmatrix}r_v+t_v&r_v\\r_v&r_v+s_v\end{pmatrix},\qquad
 M_v=\binom{\operatorname{Tr}_v((a+b)(c+e))}
                  {\operatorname{Tr}_v((c+b)(a+e))}.
$$
Traces here use the reductions. The sufficient **quartet test** is

1. $A_1+A_2$ is invertible.
2. No $\Delta\in\mathbb F_2^2$ satisfies $M_1=A_2\Delta,\ M_2=A_1\Delta$.

For clarity, use $Y^2=X(X-R)(X-T)$ and the two Kummer coordinates $X,X-R$. The marked global half supplied by [alignment](shared-halves.md) has formal depth $m-2$ and leading residue 1 at both places by [the local depth calculation](terminal-trace.md#5-what-remains-at-arbitrary-depth). The formal filtration doubles from depth $i$ onto depth $i+1$ for $i\ge1$ here. Equivalently the integral cubic parameter has doubling series $2u+O(u^3)$ since inversion is $u\mapsto-u$, so division between these disks is unique by contraction. Each global point in these first formal neighborhoods has a global half since its Kummer classes have even valuations everywhere and zero digit, as in [§2](two-place-norm.md#2-the-iteration-with-an-arbitrary-torsion-discrepancy).

Let $W$ denote the prescribed local half and $U_v$ the difference between a global half and $W$ in the rational two-torsion basis $(0,0),(R,0)$. The norm condition on the global half is
$$
       n_1(W)=A_2(U_1+U_2),\qquad n_2(W)=A_1(U_1+U_2)
$$
coordinatewise. While $W$ still has depth at least two, both left sides vanish since it is a local double. Condition 1 forces $U_1=U_2$. Subtract the common global torsion point. This gives the prescribed local point globally and allows another division. There is no upper bound on the number of repetitions. At depth one the left sides are $M_v$ by the local Kummer calculation. Condition 2 rules out **every** correction, even one that differs between places. For $m=3$ the initial marked half already gives this equation with $\Delta=0$.

More formally in [RecursiveNorm.lean](RecursiveNorm.lean) take the local group to be the product of the two elliptic groups, the allowed subgroup their first formal neighborhoods and the test the pair of discrepancies $n_v+d_1+d_2$ on both Kummer coordinates. The designated last point is $w$, with initial multiple $2^{m-3}w$. The theorem **obstruction** proves the implication for every exponent. It uses explicit assumptions for global divisibility, recovery of torsion, and the last obstruction. The arithmetic verification of these assumptions remains on paper.

### Why a successful quartet exists uniformly

For $p>2^{43}$ use the [four-color extension proof](two-place-norm.md#3-a-four-color-extension-property) **inside $D$**. This restriction costs no extra linear form. The subgroup $D$ is exactly the squares modulo sign. In every extension insist the new label $z$ be a fourth power. Prescribe the quartic classes of $z$ and $z\pm i$ for each of at most four old labels. The forms are distinct, and $-1$ is a fourth power. This is at most nine prescriptions, including at infinity. Their character sum is positive since
$$
                    p-9>(4^9-1)(8\sqrt p+9).
$$
Each desired pair of edge bits is available, since the two norm-sign bits of $E_x$ run through all four values on the quartic classes. At finite centers the denominator bits are constant on $D$ by conjugation.

The [graph argument of §4](two-place-norm.md#4-rigidity-of-the-two-trace-matrices) now applies with vertex set $D$. If every quartet with invertible sum allowed a final correction, for each pair $a,b$ the function $\operatorname{Tr}_1((a+b)c)$ would depend symmetrically only on the colors at place 2 of $ac,bc$. The three-pair identity makes it affine with a common slope. The same holds interchanging the two places. Hence $M_1=u\,\mathrm{diag}(A_2)$ and $M_2=v\,\mathrm{diag}(A_1)$ for every quartet. Realize $A_1=I$ and $A_2=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ using the extension property. The two equations force $u=v=0$. This would annihilate every disjoint trace pairing inside $D$, contradicting §3. Thus some quartet passes both conditions at each center. This proves the claim.

## 5. Checks and limitations

* [Single-orbit calculation](audit-recursive.py) and [results](audit-recursive.txt). Run `python3 -B audit-recursive.py`. It works in the cyclotomic residue algebra, verifies the rank and order, tests the parity sum at trace-one factors and enumerates all four last corrections for candidate quartets. The two coordinates use the complementary orbit sums of the trace basis, the two primitive idempotents in the fixed algebra. For a difference at infinity $d_v$ is the trace of $\eta_i/(\eta_i+\eta_j)$, since the alternative numerator changes it by the trace of 1, zero. Finite-center denominators cancel on a single orbit. The small control $p=17$ has only four labels in $D$ and no successful quartet there. The [full-label audit](audit-two-place-norm.txt) at 17 needs alignment beyond this one orbit.
* [Separate torsion audit](quartet-torsion.md) uses the full dyadic square classes and real signs. It exhibits both an intermediate failure of torsion detection and a nonzero terminal trace absorbed by torsion. These exclude two shortcuts to the general theorem.
* [Shared-root audit](radical-recursion.md) checks the first few geometric layers independently of the norm argument. The saturation result is about geometric choices for a fixed quartet system. Arithmetic constraints at special inputs remain possible.
* [Lean checks](recursive-checks.txt) and [kernel replay](recursive-kernel.txt) cover four modules. Run [check-recursive.sh](check-recursive.sh) in the pinned Lean 4.34.1 environment with the arguments of [check-joint-radical.sh](check-joint-radical.sh) and its output directory as argument 14. The number field, geometry, character sum and graph assembly are paper proofs. There is no end-to-end Lean proof of the Lucas statement here.

For the general target the remaining issues include loss of circular rank, different splitting of two, shallow inputs with constant traces, and arbitrary composite odd support. In particular three places with $8\mid f$ cannot occur at prime conductor. Then $p=6f+1\equiv1\bmod8$ would make 2 a square in $G$, forcing even index of its subgroup. The useful next generalization is to find a substitute for the two-place norm relation when the number of places grows, with control of both the homogeneous and the terminal equations.
