# Missing signs even after all lower conductors are supplied

**Proof draft.** In [the repeated-prime estimate](every-repeat.md) the projector tests all drops of repeated primes. Here we also test **every singleton prime simultaneously**, with no bound on the number of primes. The unfolded singleton inertia group has even order, so averaging over it would lose information. Instead we use differences throughout.

![The differences at 105 remove contributions from each proper level](escape-complex.svg)

Let $N$ be odd and $G=(\mathbb Z/N)^\times/\{\pm1\}$. On the binary space of functions on $G$ put
$$
 I_p=\ker(G\to G_{N/p}),\qquad
 A=\prod_{p\mid N}(1+\tau_p),
$$
where $G_1$ is trivial and $\tau_p$ generates $I_p$. Such a generator exists by the Chinese remainder theorem and cyclicity of the odd prime-power unit groups. On unfolded residues use a lift supported at $p$ generating the corresponding local kernel. For $x\in[0,1/2]$, let $F(j)=[\|j/N\|<x]$, optionally added modulo two to $[\|j/N\|<y]$ with $y=1/3$ or $1/6$. Here $\|\cdot\|$ denotes distance to the nearest integer. If $F$ is nonconstant then
$$
      \dim\langle gAF:g\in G\rangle\ \ge\ N^{1/2-o(1)}.                 \tag{1}
$$
The bound is uniform in $x$. If $x$ is an endpoint $0,1/2$, discard that constant term and use the single remaining cutoff when there is one.

For a [nonconstant failure word](stride-window.md#2-what-happens-at-every-intermediate-level), let $U$ denote the space of unit signatures and $L$ the sum of the **full function spaces** inflated from all proper divisors of $N$. The translates of $AF$ are in $U^\perp$, since one factor is a difference inside the permitted inertia or inside $G$. They are in $L^\perp$ too, since $1+\tau_p^{-1}$ kills every function inflated from $N/p$. Therefore
$$
             \operatorname{codim}(U+L)\ge N^{1/2-o(1)}.
$$
In characteristic two the conclusion does not imply a corresponding lower bound restricted to characters of odd order with full conductor.

## 1. Additive columns give multiplicative differences

In the matrix $F(iX)$ indexed by unit rows and columns, take column differences at all steps
$$
               k_pN/p,\qquad k_p\in(\mathbb Z/p)^\times,\quad p\mid N.
$$
Retain only columns where every corner is a unit. At a fixed base $X$ the corner $X+k_pN/p$ has ratio to $X$ belonging to $I_p$. Products of these ratios give precisely the corresponding subset sums of steps applied to $X$, by independence of coordinates. Thus each differenced column as a function of $i$ is a translate of a product of differences applied to $F$. Since $1+\tau_p^a$ is divisible by $1+\tau_p$, this column lies in the span in (1). An additional difference of two such columns stays in that span. The multipliers may depend on the column, never on the row. Working on unfolded residues duplicates coordinates without increasing the dimension.

Choose all $k_p$ independently and uniformly among nonzero residues. An offset from subset sums, multiplied by a fixed unit $i$ and divided by $N$, is a rational number modulo one of squarefree denominator $r\mid N$. For a specified reduced fraction of denominator $r$, its occurrence requires one prescribed nonzero choice at each prime dividing $r$. This follows by looking at the primary parts in $\mathbb Q/\mathbb Z$.

We will condition on all the corners being units for a fixed base $Y=iX$ and possibly a second base $Y+210i$, both already units. At repeated primes there is no restriction. At a singleton prime the excluded nonzero choices number at most two, at most one if $p\mid210$. No prime blocks all choices. The conditioning has probability $N^{-o(1)}$ by the product bound and leaves the choices independent. For any specified offset of denominator $r$, the conditional probability is at most $N^{o(1)}/r$, since the allowed counts are at least $p-3$ for $p>7$ and at least $p-2$ for $p=3,5,7$.

In a bounded number of intervals of total length $O(N^{-1/2})$ on the circle, the chance of seeing any offset of denominator $r>N^{1/10}$ is consequently $o(1)$. Indeed each such divisor contributes
$$
          O((1+rN^{-1/2})N^{o(1)}/r)
$$
and the divisor count is $N^{o(1)}$. This is how one can use every prime despite a possible grid of size $N$.

## 2. Short support

Put $a$ equal to the nearer endpoint $0,1/2$ in the single case and $a=y$ otherwise. If $N|x-a|\le\sqrt N/1000$, complement if needed so that $F$ has support of size $O(\sqrt N)$. Choose any unit $Y$ in the support. No nonzero offset of denominator $\le N^{1/10}$ can carry $Y/N$ to the same short interval. In the double case the only possible move to the reflected interval is exactly $\pm 2y$ modulo one, by separation from rationals of denominator three. It preserves the side of the reference endpoint, whereas the reflected interval lies on the opposite side. The endpoints $\pm y$ are not unit positions for $N>3$. In the single case the support is one arc around the chosen endpoint.

By §1 there is a choice with all corners units and no other support hit. Thus $AF\ne0$. Its support has size $O(2^{\omega(N)}\sqrt N)$. Its translates cover $G$ and a basis must also cover $G$, proving (1).

## 3. Large support and the small denominators

Now take $N|x-a|>\sqrt N/1000$. Put $B=\lfloor\sqrt N/10^8\rfloor$, $R=210$, and consider unit rows $B<i\le2B$. Apply all column differences of §1 plus the extra step $R$. Each resulting row has weight $O(2^{\omega(N)}RB)$ since the step $Ri$ crosses at most four endpoints and each copy of that difference has this same bound.

Take $a_0=x$ in the single case and $a_0=y$ otherwise. We seek $Y=iX$ near $Na_0-Ri/2$. Before selecting rows, for each of the other at most three endpoints $z$, record all fractions modulo one of denominator $r\mid\operatorname{rad}(N)$ with $r\le N^{1/10}$ within $4RB/N$ of $z-a_0$. There is at most one per endpoint by separation of distinct rationals. Let $g$ be the lcm of these denominators, or one for an empty list. Thus $g\le N^{3/10}$, and $gRi/N=o(1)$. Every possible small-denominator crossing lies on this grid, including the base crossing at zero.

Apply [the crossing calculation](all-strides.md#5-why-the-opposite-endpoints-cannot-hide-every-crossing) on the grid of denominator $g$, with $\delta=Ri/N$. It uses just $g\delta=o(1)$ and the separation from the short-support case. To recall the argument, a single cutoff has the base crossing and at most one reflected crossing. In the double case with $3\nmid g$ at most one of the two moving endpoints can approach the grid based at $y$, since $2y$ is separated from this grid by $1/(3g)$. Choose a subinterval between changes. If $3\mid g$, write $x=y+k/g+\eta$ with $|\eta|$ minimal, and $b=-2yg\bmod g$. Delete rows satisfying $||\eta|-\delta/2|\le RB/(100N)$, retaining an interval of length at least $B/3$. For $|Y/N+\delta/2-y|<RB/(400N)$ both extra crossings occur or neither does. The crossing polynomial is
$$
                1+Z^b\quad\text{or}\quad 1+Z^b+Z^k+Z^{b-k}
                \pmod {Z^g-1}
$$
over the binary field, with $k\ne0,b$ in the second case. In all cases there is an interval of $\gg B$ choices for $Y$ per retained row on which the crossing pattern is fixed, zero crosses, and at most three nonzero offsets cross. We use interiors so ties at a cutoff do not matter.

After cancellations modulo two, among the other crossings at most one has order three, since $k=2b$ would cancel the two extra terms. At most one has order five, since two terms of order five could not sum to $b$. If $p=3$ or $5$ is singleton and such a crossing of order $p$ occurs at $u/p$, prescribe
$$
                        Y\equiv-uN/p\pmod p.
$$
This is a unit residue and $p\mid R$. Hence both base corners are allowed but that competing offset is impossible after conditioning. At repeated 3 and 5 the bounds are respectively $1/2$ and $1/4$.

For clarity, if 3 is singleton and the double case has $3\mid g$, the order-three term $b$ is now excluded and at most two other terms remain. Each has probability at most $1/3$, including order 15. If 3 is repeated or absent, every term of order at least seven has probability at most $1/5$ (order 15 costs at most $1/(2\cdot3)$), and hence the union bound is at most $1/2+1/4+1/5=19/20$. In the simpler cases with at most one competitor the same upper bound holds. Together with §1 this gives a positive constant conditional chance that no nonzero offset crosses.

## 4. Rank

There are $N^{1/2-o(1)}$ eligible unit rows and $N^{1/2-o(1)}$ eligible $Y$ per row. At 3 and 5 we may prescribe one allowed residue. Elsewhere at most two residues are forbidden by requiring $Y,Y+Ri$ to be units. Inclusion-exclusion has error $O(3^{\omega(N)})$, and the proportion is $N^{-o(1)}$. Counting also the conditioning probability in §1, some **common** choice of all $k_p$ retains $N^{1-o(1)}$ nonzero incidences. Retaining a column is independent of the row because unit multiplication preserves all corner conditions.

For these hits $|Y-Na_0|\le 3RB$ in suitable lifts. The [composite column estimate](projected-rank.md#5-counting-columns-at-a-composite-modulus) with box size $4RB$ applies since $8(4RB)^2<N$. Columns of multiplicity above $T$ contribute $O(B^2/T)$ hits. Taking $T=N^\epsilon$ for arbitrarily small fixed $\epsilon>0$ leaves $N^{1-\epsilon-o(1)}$ occupied columns. A row basis covers them, each row covering at most $N^{1/2+o(1)}$. By §1 the rank cannot exceed the dimension in (1). Let $\epsilon$ tend to zero.

This estimate is a paper argument. It supplies a necessary condition for a nonconstant failure and gives no upper bound on the missing signatures. Ian Doxsee used Astra 6.3 extensively.

## 5. A genuine odd-character refinement

There is also a version forcing nontrivial **odd** characters at many singleton primes simultaneously. For $p$ singleton put $a_p=2^{v_2(p-1)}$ and $b_p=(p-1)/a_p$. Let $H=\sqrt{\log N}$, $\eta=(\log\log N)^{-1/2}$ for sufficiently large $N$. Select all singleton primes with
$$
           b_p>1,\qquad p\le H\ \text{or}\ a_p\le p^\eta.
$$
At every selected prime replace $\tau_p$ by $\tau_p^{a_p}$, a generator of the local odd subgroup. Then (1) still holds. In particular, for any fixed $C$ this eventually includes every singleton prime with $v_2(p-1)\le C$ and $b_p>1$.

Take
$$
 R=\prod_{p\le H}p=N^{o(1)},\qquad
 B=\lfloor\sqrt N/(10^6R)\rfloor=N^{1/2-o(1)} .
$$
For large $N$ this includes the factors of 210. Keep the same uniform independent shifts but at each selected singleton require the ratio of shifted to unshifted column to be in the odd subgroup modulo $p$ at **both** bases $X,X+R$. This makes the column argument apply to the new generator. The condition is unchanged by multiplying columns and shifts by $i$.

At a fixed allowed base put $z=X\bmod p$, $t=k_pN/p\bmod p$. For $p\mid R$, or when there is only one base, there are $b_p-1\ge2$ allowed nonzero $t$. Otherwise $p>H$, and we require $z+t,z+R+t$ in prescribed multiplicative cosets of the odd subgroup. Expanding both coset indicators in the $a_p$ complex characters trivial there, extended by zero at zero, gives at least
$$
                 (p-2)/a_p^2-\sqrt p-1
$$
nonzero choices. Indeed the trivial pair contributes $(p-2)/a_p^2$ and we discard $t=0$. Each other sum before division by $a_p^2$ has absolute value at most $\sqrt p$. With one trivial character this follows by summation, and with inverse nontrivial characters by taking the ratio of the two linear forms. In the remaining case rescale to a Jacobi sum $J(\chi,\psi)$. For $g(\chi)=\sum_x \chi(x)e^{2\pi ix/p}$, expanding the product and grouping by the sum of the variables gives $g(\chi)g(\psi)=J(\chi,\psi)g(\chi\psi)$. Each nontrivial Gauss sum has squared absolute value $p$ by grouping the double sum by the ratio of the variables. This proves the bound.

Since $a_p\le p^\eta$ for these larger primes, there are at least $p/(2a_p^2)$ choices for all sufficiently large $N$. Thus all the product estimates of §1 still hold. The loss from small primes is at most $R$, and that from large selected primes is at most $2^{\omega(N)}N^{2\eta}$. In the short-support case there is just one base, and only the large-denominator estimate is needed.

In §3 a specified nonzero local coordinate at a selected large prime costs at most $1/5$ in conditional probability. The cost at a selected small prime may reach $1/2$. Here is the full check. When there is only one competitor, the probability is at most $1/2$ after excluding a singleton order-three term as before. Otherwise the extra terms $k,b-k$ have opposite primary coordinates away from three.

* If either has a nonzero coordinate at a selected small prime $p$, choose one such prime. At least one of those two terms has order divisible by three, since their sum has order three. Prescribe $Y$ modulo $p$ to make the **other** term impossible by forcing its shifted corner to vanish modulo $p$. Its primary coordinate is nonzero, so this prescription is a unit and is compatible with $p\mid R$. It is independent of the prescriptions at 3 and 5 since neither prime is selected. The remaining term costs at most $1/2$ if 3 is singleton, in which case $b$ is impossible by the earlier prescription. If 3 is repeated the remaining term costs at most $1/4$, plus $1/2$ for $b$.
* Otherwise the previous estimate applies verbatim.

Thus the constant conditional chance persists. The one extra prescribed residue costs at most $H=N^{o(1)}$ in the count in §4. The crossing argument uses only $RB$ for the strip lengths and $B$ for the row interval. The column count now has error $O((RB)^2/T)$, still negligible for $T=N^\epsilon$. This proves the refinement.

Diagonalize the odd part of $G$ over an algebraic closure of the binary field. A difference by an element of odd order vanishes identically on every component where that element acts trivially. Thus the bound survives on the sum of components nontrivial at all selected primes and all repeated primes. If every singleton prime is selected, this forces the entire bound on characters of odd order and full conductor. At every unselected singleton the original lower-level patterns are still annihilated. No nontrivial local odd character exists if $b_p=1$.

This argument does not bound the largest possible deficiency on the remaining components. Even for a prime conductor the observed lower bound alone does not give a contradiction.

**Finite check.** With SymPy installed, run `python3 audit_escape.py`. For all odd $5\le N\le4000$ the script tests nonvanishing for every nonconstant folded prefix, with and without each reference. With the original operator, a zero occurs only at $15,21$. Forcing the odd subgroup at every singleton where possible, even beyond the proven selection rule, adds $39,105$. These are examples of finite losses, not Lucas counterexamples. The script tests nonvanishing only, not the rank bound.
## 6. Adding independent obstructions at incomparable conductors

Here we use the original operator of §§1–4. We can count missing signatures at **all** relevant levels together, even when neither level divides the other. There is a small complication in characteristic two. A vector orthogonal to all lower levels might itself come from lower levels. We therefore retain independent images *after* applying the difference operator to the original obstruction space.

Let $N$ be odd and consider any collection of distinct odd divisors $M\mid N$ with a nonconstant word $F_M$ as above. Write $A_M$ for the operator at $M$ and $W_M$ for the span of the translates of $(1+h)F_M$ for $h\in J_M$. Assume $W_M\subseteq U_M^\perp$ and either $J_M=G_M$ or $J_M$ is inertia at the largest prime $q$ of $M$. In the latter case when $q\parallel M$, assume $M/q\le q+1$, as holds at an odd return. Then for every fixed $\epsilon>0$ and all sufficiently large $M$ uniformly in these data,
$$
             \dim A_M W_M\ \ge\ M^{1/2-\epsilon}.
$$
Consequently, writing $M_0(\epsilon)$ for a sufficient threshold and $\mathcal M$ for the chosen collection,
$$
 \boxed{\displaystyle
  \operatorname{codim} U_N\ \ge       \sum_{M\in\mathcal M,\ M\ge M_0(\epsilon)} M^{1/2-\epsilon}.}
$$
Only one choice of word per conductor is counted. The same sum lower-bounds the narrow class-group 2-rank at $N$ by the sign quotient. These conclusions apply in particular to the eligible levels of [the intermediate-level argument](stride-window.md#2-what-happens-at-every-intermediate-level), taking $N$ to be the full odd part of the index.

**The extra difference.** When $J_M=G_M$, the span of the translates of $F_M$ modulo $W_M$ has dimension at most one since every translate has the same image. Applying $A_M$ loses at most this one dimension relative to (1). When $q^2\mid M$ and $J_M$ is inertia at $q$, it contains $\tau_q$ of odd order $q$. The map $1+\tau_q$ is injective on its own image. Indeed the sum of all powers of $\tau_q$ kills that image and fixes every invariant vector. Thus applying one more $1+\tau_q$ to the span in (1) preserves its dimension, and the result lies in $A_M W_M$.

Suppose now $q\parallel M$ in the inertia case. Then $q\ge\sqrt M-1$ and $J_M=I_q$. Repeat §§1–4 at $M$. Require the multiplicative ratios for the additive step $k_q M/q$ to be squares in the local unit group at $q$, at **both** bases $X$ and $X+R$ in the large-support argument and at the single base in the short-support argument. This is a column condition. Multiplication by the row $i$ leaves both ratios unchanged. Steps at primes other than $q$ vanish modulo $q$. At every other prime power dividing $M$ the ratio is one, so by Chinese remaindering it is the square of an element supported at $q$. Its image in $G_M$ is therefore $\tau_q^{2a}$ for some $a$. As $1+\tau_q^{2a}=(1+\tau_q^a)^2$ is divisible by $(1+\tau_q)^2$, each such column lies in the translated span of $(1+\tau_q)A_M F_M$, hence in $A_M W_M$.

Here is the cost of this requirement. For fixed unit bases let
$$
 u=(M/q)/X,\qquad v=(M/q)/(X+R)\quad\text{in }\mathbb F_q.
$$
Of the nonzero $k$ modulo $q$, at least $q/4-4$ make $1+uk,1+vk$ both nonzero squares. For $u\ne v$, expand $(1+\chi(1+uk))(1+\chi(1+vk))/4$ with $\chi$ the quadratic character, sum over $k$, and discard $k=0$ and the two roots. The mixed character sum is $-\chi(uv)$ since $(1+uk)/(1+vk)$ takes every finite value except $u/v$ once away from the pole. For equal bases or just one base the assertion follows directly. This keeps a positive constant fraction of the original choices at $q$. It changes the large-denominator probability bound in §1 by at most a constant, and leaves every denominator $\le M^{1/10}$ untouched for large $M$. In §2 a nonzero column now implies $(1+\tau_q)A_M F_M\ne0$, and this vector is still supported on at most $2^{\omega(M)+1}$ translates of the short support. In §§3–4 one uses the same common choice by averaging, discarding columns failing the extra condition. Thus both rank estimates survive.

**Why the ranks add.** For odd $M\mid N$, reduction on units modulo $N$ surjects onto the units modulo $M$ by Chinese remaindering. It respects negation and hence surjects on folded groups too. Inflation of words is injective. The sum over each fiber of the sign vector of a unit of $K_N$ is the sign vector of its norm to $K_M$, a unit. This is exactly the adjoint of inflation, so inflation sends $U_M^\perp$ into $U_N^\perp$. The quotient $N/M$ is odd, but the fiber size can be even. We never divide by that size.

At each $M$ choose vectors of $W_M$ whose images under $A_M$ are independent and span $A_M W_M$. Inflate the chosen vectors themselves to $N$. If a nonzero relation exists, choose a conductor $M$ maximal for divisibility among those with nonzero coefficients. For $p^e\parallel M$, lift the unfolded representative of $\tau_p$ to a unit modulo $N$ supported only at $p$, congruent to one modulo $p^{e-1}$. Such a lift exists by first lifting its unit component from $p^e$ to $p^{v_p(N)}$, then imposing one at all other prime powers. For $e=1$ the congruence modulo one imposes no condition. Project modulo the common sign. The product of the resulting differences acts on the inflation from $M$ exactly as the inflation of $A_M$. Every other conductor $M'$ in the relation lacks at least one $p^e$ of $M$. The corresponding lift is one modulo $M'$, so its difference kills that entire summand. Independence at $M$, together with injectivity of inflation, now contradicts the relation.

