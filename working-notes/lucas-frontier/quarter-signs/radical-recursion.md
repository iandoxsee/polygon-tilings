# How far the shared square roots propagate

[Triangle equations](joint-radical.md) · [Marked halves](shared-halves.md) · [Last trace](terminal-trace.md) · [Lean](RadicalRecursion.lean) · [Exact checks](audit-radical-recursion.py) · [Output](audit-radical-recursion.txt)

**Paper result for review.** The first square-root choices control the first halves on all four-root curves. Once these are fixed, there are still joint constraints for **two** successive divisions. There is an exact geometric limit. Starting with the fourth half, the simultaneous division cover permits every independent tuple of torsion choices. Arithmetic at a given input can impose further constraints.

Let $n\ge4$ be the number of labels, $K$ a number field containing their distinct values $a_i$, and $Q$ a quartet of labels. Here $Q$ denotes a set, not a Lucas coefficient. Use the elliptic curve
$$
 E_Q:y^2=\prod_{i\in Q}(X-a_i),\qquad 0=\infty^+ .
$$
Write $R_i=(a_i,0)$, $B_i=[R_i-\infty^+]$ on this curve. Its 2-torsion is the even subsets of $Q$ modulo complements. The pair $\{i,j\}$ represents $B_i-B_j$. Let $V=\prod_Q E_Q[2]$, of binary dimension $2\binom n4$.

We number divisions starting with the marked first half of the original point. Over the universal cover of the parameter line obtained by adjoining all initial square-root ratios, take successively the connected division covers containing the zero tuple above the positive endpoint $t=0$. The table gives the group of allowed **changes of lift with the preceding tuple fixed** over an algebraic closure.

| Division | Description in $V$ | Binary dimension |
|---|---|---:|
| First | Already marked on the initial cover | 0 |
| Second | One bit per pair $ij$, contributing $\{i,j\}$ on each quartet containing it | $\binom n2-n$ |
| Third | An even subset of each triple, contributing that subset on each quartet containing it | $2\binom n3-\binom n2$ |
| Fourth and later | All of $V$ | $2\binom n4$ |

Denote the last three spaces by $U_2,U_3,V$. For $n=4$ even the second space is full. For $n=5$ the third is already full. For $n=6$ the dimensions are 9, 25, 30. These are exact dimensions of the geometric choices. They do not assert that any particular divisibility occurs over $K$.

## 1. Signed triangle ratios give the second halves

Assume the [starting hypotheses](joint-radical.md#1-inputs-and-unknowns), including alignment at dyadic places, with $m=v_2(t)\ge4$. Put $r_i^2=1-ta_i$ and choose $s_i=r_i/r_0\in K$ with $s_i\equiv1\bmod4$ at every dyadic place. The $r_i$ may require a common quadratic extension globally. Locally choose their signs with $r_i\equiv1\bmod2^{m-1}$, possible by the binomial series and the alignment. Set
$$
 e_{ij}=(s_i+s_j)/2,\quad T_{ijk}=e_{ij}e_{jk}e_{ki}.
$$
Every $e_{ij}$ is 1 modulo four and every $T_{ijk}$ is 1 modulo eight. For the latter assertion write $s_i=1+8x_i$ and sum the first-order terms in the three factors. Assume all $T_A/T_*$ are squares in $K$ for a fixed reference triangle $*$ containing 0. This follows under the full digit and valuation hypotheses of [the triangle argument](joint-radical.md#3-the-simultaneous-equations), since the ratios have even finite valuations and zero digits. Alignment alone does not imply global squareness.

Choose roots $\tau_A^2=T_A/T_*$, with $\tau_*=1$, so that for **every** quartet
$$
              \prod_{A\subset Q,\ |A|=3}\tau_A
                =\frac{\prod_{\{i,j\}\subset Q} e_{ij}}{T_*^2}.       \tag{1}
$$
Choose the roots through 0 arbitrarily and define each remaining root by (1) on the quartet containing it and 0. Squaring verifies each definition. For a quartet not containing 0 multiply the four known identities on 0 and each of its faces. Each triangle through 0 occurs twice on the left. Replacing its square by $T_A/T_*$ and cancelling gives (1).

### Verification of the ordinate and depth

On a quartet denote by $S,P,C,D$ the elementary symmetric functions of its four $r_i$ in increasing degree, and set $\Delta=\prod_{i<j\in Q}(r_i+r_j)$, with the product over the six unordered pairs. The polynomials in [the marked half](shared-halves.md#1-an-algebraic-half-with-specified-square-roots) are
$$
                   E(w)=w^2+Pw+D,\qquad O(w)=Sw+C .
$$
The marked first half $Y_Q$ is represented by the involute of the point over $w=-C/S$, since the curve is elliptic. Consequently its reciprocal abscissa and normalized ordinate are
$$
       t'_Q=\frac{tS}{S+C},\qquad
       v'_Q=-\frac{E(-C/S)}{(1+C/S)^2}
           =\frac{\Delta}{(S+C)^2}.                                \tag{2}
$$
Indeed $SPC-S^2D-C^2=\Delta$. For $r_i=1+8u_i$, $S/4$ and $(S+C)/8$ both reduce to one. Thus the denominators are nonzero, $v_2(t'_Q)=m-1$ at each dyadic place, and $t'_Q/2^{m-1}$ has the same residue as $t/2^m$. These identities are checked in [Lean](RadicalRecursion.lean). In general $t'_Q$ depends on the quartet and need not be rational.

For each $i\in Q$ let $A_i=Q\setminus\{i\}$ and $P_*=(2r_0)^3T_*$. Since $(Sr_i^2+C)\prod_{j<k\in A_i}(r_j+r_k)=\Delta$, one has
$$
      1-t'_Q a_i=\frac{Sr_i^2+C}{S+C}
                =\frac{\Delta}{(S+C)P_*}\,\tau_{A_i}^{-2}.
$$
Choose the new square roots to be $\sqrt{\Delta/((S+C)P_*)}/\tau_{A_i}$ with one common radical. The prefactor under this radical is in $K$, being unchanged when all $r_i$ are negated. By (1) the product of the four roots is exactly $v'_Q$, because $\prod_i \tau_{A_i}=\Delta/P_*^2$. Thus the next marked formula gives a **global half of $Y_Q$**, with the correct ordinate. An inconsistent tetrahedron sign would instead halve the opposite point.

### The actual dyadic choices

Write $c_A=(\tau_A-1)/2\bmod2$. These are idempotents, one bit per dyadic place, since the squares are 1 modulo eight. Equation (1) gives $\sum_{A\subset Q,\ |A|=3} c_A=0$ at each place. On $Q$ the second half differs from the designated analytic half by the even subset
$$
               \{i\in Q:c_{A_i}=1\}\pmod{\text{complement}}.        \tag{3}
$$
In fact the common radical only affects simultaneous negation. The four local signs against the positive roots are those of $\tau_{A_i}$ modulo a common bit. The positive roots multiply to $v'_Q$ since it is 1 modulo four by (2): every $(r_i+r_j)/2$ is 1 modulo four and $((S+C)/8)^2$ is 1 modulo four. Changing two signs shifts the half by their branch-point difference. To see the last fact on the marked cover, changing one sign sends the marked half $Y$ to $B_i-Y$. Their sum doubles to $[\infty^--\infty^+]$, so is constant on the connected cover; at a fixed point of the sign change above $R_i$ it is $B_i$. At the positive endpoint the marked half is the formal half by [continuation](shared-halves.md#marking-the-half-at-the-positive-endpoint).

At each place take $x_{0i}=0$, $x_{ij}=c_{0ij}$. Then $c_{ijk}=x_{ij}+x_{ik}+x_{jk}$ by (1). On $Q$ the vector $c_{A_i}$ differs from $\sum_{j\in Q\setminus i}x_{ij}$ by the same bit at all four vertices. Thus the torsion shift is in $U_2$. The expressions are linear and are checked in part by [faces](RadicalRecursion.lean). The kernel on all edge labels is the fan $x_{ij}=u_i+u_j+c$ of dimension $n$: the pair comparisons are precisely the disjoint rectangle sums, equivalently the triangle sums are all equal. Normalizing $x_{0i}=0$ and $c_*=0$ kills the whole kernel.

A useful consequence is that alignment of the second tuple via one global change in $U_2$ is equivalent to each of the normalized $c_A$ being a common bit across places. This is stronger than separate choices of a half on each quartet. The next section explains why the same pair labelling cannot simply be repeated indefinitely.

## 2. The period lattice of the simultaneous tower

This computation is geometric. Embed $K$ into $\mathbb C$. Write $X$ for the smooth connected cover adjoining the initial ratios $s_i$ to the parameter line. It is marked at $t=0$ by $s_i=1$. The covering group is elementary abelian of order $2^{n-1}$ by the independent branch parities. The quotient $X_Q$ keeping only ratios among a quartet is the corresponding cover for its four labels. The map $X_Q\to E_Q$ obtained by multiplying the four square roots has degree four, because $X_Q$ has degree eight over the parameter line. By the marked half formula it factors through multiplication by two on $E_Q$. This is itself degree four, so the marked map $X_Q\to E_Q$ is an isomorphism. Rational maps extend on these smooth complete curves.

Put $\Lambda_Q=H_1(E_Q,\mathbb Z)$, $\Lambda=\bigoplus_Q\Lambda_Q$. Let $L\subset\Lambda$ be the image of the integral first homology of $X$ under the simultaneous marked map. For $j\ge0$ the changes of lift at division $j+2$ over a fixed preceding lift, in the connected tower through the marked endpoint, are
$$
     U_{j+2}=\left\{\,2^{-j}v\bmod2\Lambda:
                                   v\in L\cap 2^j\Lambda\,\right\}. \tag{4}
$$
Here $\Lambda_Q/2\Lambda_Q$ identifies with $E_Q[2]$ by taking half the period. Indeed a loop closes after lifting the first $j$ divisions of the marked map exactly when its period is in $2^j\Lambda$. The translated endpoint on dividing once more is given by (4). Multiplication by powers of two is finite étale, so ordinary complex covering space monodromy computes these geometric fibers.

### Generators

Use the orbifold group
$$
          \Gamma=\langle x_1,\ldots,x_n:
                  x_i^2=1,\quad x_1\cdots x_n=1\rangle ,
$$
with the labels renumbered in an order of meridians. This is the fundamental group of the punctured sphere with the squares of the branch meridians killed. Its abelianization is exactly the deck group of $X$. Its commutator subgroup is $\pi_1(X)$ by lifting the punctured cover and filling the preimages of the branch points. Forgetting the meridians outside $Q$ surjects onto the four-point orbifold group and hence on its commutator subgroup $\pi_1(X_Q)$. In particular $L$ projects onto every $\Lambda_Q$.

Let $v_{ij}$ be the simultaneous period of $[x_i,x_j]$, for $i<j$. Then

* $v_{ij}$ vanishes on any quartet missing $i$ or $j$.
* On each containing quartet its residue modulo two is $\{i,j\}$. Indeed a meridian acts on the universal elliptic coordinate by a lift $z\mapsto b_i-z$ of $Y\mapsto B_i-Y$. The commutator translates by $2(b_i-b_j)$, whose half gives $B_i-B_j$.
* Conjugating a period by $x_k$ changes its sign on exactly the quartets containing $k$. Denote this sign operation by $s_k$. On the other quartets the meridian is forgotten.

The normal closure of the pair commutators is the commutator subgroup. Therefore $L$ is generated additively by the $v_{ij}$ and their sign conjugates. This proves the asserted second layer again from (4).

### Independence after two more sign differences

For $Q=\{i,j,k,l\}$ the vector $(1-s_k)(1-s_l)v_{ij}$ is supported on $Q$ alone, there equal to $4v_{ij,Q}$. The same operation works on every conjugate of $v_{ij}$ with the corresponding two remaining labels. Since the periods on $Q$ are generated by the projections of these pair generators for pairs in $Q$, this proves
$$
                                4\Lambda\subseteq L .
$$
See [isolate](RadicalRecursion.lean) for the additive argument. Thus (4) is all of $V$ for every $j\ge2$. In particular the finite index of the simultaneous lattice cannot be used to impose a new generic relation at arbitrarily late divisions.

### The exact third layer

Modulo $4\Lambda$, a sign conjugate of $v_{ij}$ differs from it by a sum of terms $2\,1_{k\in Q}v_{ij,Q}$, viewed across $Q$. Indeed products with two factors of 2 vanish. For $k=i,j$ one gets doubles of the whole pair vector. For a third label $k$, after division by two these are exactly the triple generators in the table. Every pair vector modulo two already belongs to their span. For the pair $i,j$ add the triple generators contributing $\{i,k\}$ on all triples $i,j,k$. On a containing quartet $i,j,k,l$ the result is $\{k,l\}$, equivalent to $\{i,j\}$.

It remains to control cancellation of odd coefficients of the bare $v_{ij}$. Reduction modulo two has the fan kernel found in §1, generated by stars and the complete edge set. Each such relation lifts to an **exact** relation among sign conjugates:

* Commuting $x_i$ with $x_1\cdots x_n=1$ gives a product of conjugates of the commutators with every other label exactly once, allowing inverses.
* In $(x_1\cdots x_n)^2=1$ move the second copy of each letter leftwards to cancel its mate. Each pair is interchanged once, contributing one conjugated pair commutator or its inverse.

These are word identities obtained by inserting commutators at adjacent swaps. Passing to periods gives the asserted integer relations. Subtract such lifted relations to make every pair coefficient even, combining sign conjugates modulo four as above. After division by two, all that remains modulo two belongs to the triple span. Conversely each triple generator is attained by $1-s_k$ applied to a pair period. This proves equality.

### Counting the triple kernel

Give each triple $i,j,k$ an even subset with vertex bits $w^i_{jk},w^j_{ik},w^k_{ij}$. It gives zero on every quartet exactly when
$$
       w^i_{jk}+w^i_{jl}+w^i_{kl}=\lambda_{ijkl}
$$
is independent of the vertex $i$ in that quartet. On a five-set, summing the four $\lambda$'s from quartets containing a given vertex gives zero by cancellation. Therefore all five $\lambda$'s agree. Connecting quartets by one-label changes shows they are a single bit $\lambda$ (automatic for $n=4$). The fan description for each fixed vertex gives
$$
                w^i_{jk}=\lambda+a_{ij}+a_{ik}.
$$
Even parity on triples now says that $a_{ij}+a_{ji}$ has triangle sum $\lambda$. Adding a constant to each row of $a$ does not change $w$, so by the fan formula we can normalize $a_{ij}+a_{ji}=\lambda$. The only surviving redundancy is a common change of all rows by the same bit. Conversely these parameters always give kernel elements. Thus the kernel has dimension $1+\binom n2-1=\binom n2$, proving the third dimension.

### Enlarging the list to higher genera

There is also a finite limit if one uses **every even subset of the same fixed list**, once per subset. Take any family of even subsets $S$ of size at least four, replacing $E_Q$ by the Jacobian $J_S$ of the double cover on $S$. The analogous period lattice contains $2^{n-3}\bigoplus_S H_1(J_S,\mathbb Z)$, so all changes of lift are independent by division $n-1$ at the latest.

Indeed the cover $X_S$ of the parameter line keeping the initial ratios on $S$ has degree $2^{|S|-2}$ over the corresponding double cover $C_S$. The pullback of $[2]$ on $J_S$ along the Abel map has exactly this degree, and is connected because the Abel map induces an isomorphism on integral first homology. The marked half of [the general construction](shared-halves.md) maps the first cover to this pullback over $C_S$, hence identifies them. Its image on periods is all of $H_1(J_S,\mathbb Z)$: a loop of Abel period twice any prescribed period lifts to this cover and gives the prescribed period there. Forgetting the unused labels still surjects on the orbifold commutator subgroup. Sign changes act by negation on periods for a label in $S$ since the sum of the two halves doubles to a fixed class. They act trivially for a label outside $S$.

Now fix a pair generator and a desired $S$ containing it. For each label $k$ outside the pair, **except one**, apply $1-s_k$ if $k\in S$ and $1+s_k$ otherwise. Exactly the desired even subset survives: its last membership bit is forced by parity. These $n-3$ operations give the stated inclusion by projection onto each Jacobian. The bound is not generally optimal. Extra curves may delay independence, but this same fixed list of branch points cannot yield an indefinitely recurring geometric constraint by these connected components alone.

## 3. Transport back to an arithmetic input

The topological calculation would be insufficient on its own. To use the spaces in the table for an arithmetic deduction one must show that rational lifts can be chosen in the specified component, and that the tuples used to measure their shifts lie in the same component.

At division $j+1$ take the fiber product over $X$ of the pullbacks of $[2^j]$ on every elliptic factor under the marked map. Take the geometric connected component through the positive endpoint and the all-zero lift. It is defined over $K$, since the endpoint is rational and the connected components of a finite étale cover of a smooth curve are disjoint. Each next such component surjects onto the preceding one: its map is finite étale with nonempty open and closed image.

Suppose the input is represented by a $K$-point of the preceding component and each of its coordinates individually admits a half over $K$. **Then a tuple of global halves exists in the next distinguished component.** Indeed the full geometric fiber is a product of torsors under $E_Q[2]$, and all these groups are rational over $K$. Thus every point of that fiber is rational. In particular some rational tuple belongs to the required nonempty component fiber. This argument would fail with an unsplit torsion group or a missing individual half.

At a dyadic place the actual analytic positive branches through $t=0$ lie in these distinguished components at every step for which formal halving is used. More precisely the original point is in $\mathcal F_{m-1}$; through division $l\le m-2$ the iterated formal choices are analytic on the closed parameter disk $t\in2^m\mathcal O$ by [the disk argument](automatic-samples.md#5-independent-checks-on-the-two-disks-and-second-digit) and $2\mathcal F_i=\mathcal F_{i+1}$. The maps pass through the zero-lift endpoint and the disk is connected in the rigid analytic sense. Hence each such map lands in the distinguished component, also over an algebraic closure. The marked first half equals this branch by the endpoint verification and alignment. If the previous global tuple has been made equal to the formal tuple at every place, the local discrepancies of the next global tuple in the distinguished component are necessarily in the corresponding space in the table. This proves the claimed simultaneous constraint on the **third** division without having to write its radicals individually.

To see how to use this, let $r$ be the number of dyadic places. For each quartet take the map testing whether local torsion shifts have zero real mismatch as in [the split test](split-orbit.md#2-a-matrix-for-all-choices-of-halves), with the sign-recovery hypotheses appropriate to the splitting field. More generally any binary linear test on $V^r$ that vanishes on the discrepancies of global and formal tuples will do. Denote it by $R$. A sufficient condition to continue at layer $l$ is
$$
        \ker(R)\cap U_l^r=\operatorname{diag}(U_l),\qquad
        U_l=V\ \text{for }l\ge4 .                                  \tag{5}
$$
Indeed a diagonal element can be subtracted globally since all the torsion is rational. It also preserves the distinguished component by (4), as translations preserving a fiber of a component preserve that component. The resulting rational tuple agrees locally with the formal one. For a test built from genuine global sign constraints, the diagonal always passes.

Thus, under the hypotheses supplying the starting alignment, individual global halves of formal points, and a final trace outside the allowable unramified space:

* At $m=4$ only (5) on $U_2$ is required after the marked first halves.
* At $m=5$ one needs the tests on $U_2$ and $U_3$.
* For arbitrary $m$ these two joint tests alone do not propagate the result. A test on $V$ suffices at all later steps. With separate linear tests on each quartet this is precisely the individual torsion gap.

In each case continue to depth one, i.e. through $m-2$ divisions, then use [the last obstruction](terminal-trace.md#5-what-remains-at-arbitrary-depth). When $m=4$ and the triangle roots are aligned one can instead apply the direct depth-three calculation to (2): the new parameter has depth three with unit part reducing to one, so the same expansion applies even though $t'_Q$ need not be rational.

The full geometric fiber at later levels only excludes an argument imposing extra relations by connectedness of this division tower. It does not exclude arithmetic restrictions on specialized global halves, the use of additional curves or a proof of uniform individual torsion detection.

## 4. Verification and stress tests

Run `python3 -B audit-radical-recursion.py`. It checks the exact endpoint identities and valuation margins on 420 signed integer inputs. For 4 through 9 labels it computes the three binary ranks by reducing a set of integer periods modulo eight. The four-point half-turn lifts use doubled translation vectors $(0,0),(1,0),(1,1),(0,1)$ in meridian order, satisfying the product relation. The program includes every sign conjugate of each pair period up to overall negation. The calculated dimensions match the formulas, including the different stages where the rank first becomes full.

[RadicalRecursion.lean](RadicalRecursion.lean) proves the ordinate and abscissa identities, the precision polynomial, triangle-bit cancellations and the two-sign isolation step. The geometric group presentation, lattice generation, arithmetic specialization, Picard and Kummer inputs are paper arguments. No computational rank test (5) for an unbounded family is asserted.
