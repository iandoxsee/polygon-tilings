# A signature obstruction on the last layer of a prime power

[Exact checks](check_square_sign.py) · [Angle comparison](../sieve/angle-lock.md) · [Interval rank](../sieve/rank-cover.md)

This research note gives a conditional reduction for **fixed cofactors** of prime squares and higher powers. The bare square $p^2$ requires no new argument. The repository already gives the eventual conclusion for real roots by [Squareful real](../sieve/squareful-real.md), and for nonreal roots even the explicit bound $p^2>13Q/2$ by [Linear](../sieve/linear.md). This holds regardless of the sign of the integer cyclotomic factor. In particular one should not assume positivity when applying a prime-power sign argument to nonreal roots.

## 1. Result

Fix coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Use the Lucas sequence $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$. Fix a positive integer $m$. Consider
$$
 n=mp^e,\qquad p\text{ an odd prime tending to infinity},\qquad e\ge2 .
$$
Set $M=m/2$ if $m\equiv2\pmod4$ and $M=m$ otherwise. Assume either $Q\not\equiv2\pmod4$ or some prime square divides $M$.

Write $D=p^e$ and $G_D=(\mathbb Z/D)^\times/\{\pm1\}$. On this group let $C_D$ be the binary span of the sine signatures
$$
 S_r(j)=\lfloor rj/D\rfloor-\lfloor j/D\rfloor\pmod2
 \quad(r>0\text{ odd},\ p\nmid r).
$$
Let $O_D$ be the functions lifted from $G_{D/p}$, and write
$$
                  \delta_{\rm new}(D)=\operatorname{codim}(C_D+O_D).
$$

**Theorem for review.** At any sufficiently large $p$ where $U_n$ lacks a prime first appearing at $n$, outside $P^2-4Q$ and to odd order, one must have
$$
                         \delta_{\rm new}(p^e)\gg_m p^{e/2}.       \tag{1}
$$
The starting point may depend on $P,Q,m$ and is uniform in $e$. Thus a last-layer deficiency $o(p)$ suffices at $mp^2$, with no restriction on the old signature rank or on the size of $m$ relative to $Q$. For example this applies at $5p^2$ for all odd coefficients with nonreal roots. The result is conditional as a route to universal witnesses. No general upper bound of that strength for the deficiencies is proved here.

This differs from [Original angle](../sieve/original-angle.md), which measures deficiency at $p$ and uses a lower bound on $n/(\operatorname{rad}(n)\varphi(\operatorname{rad}(n)))$. The new argument tests at $p^e$ and discards the entire layer from $p^{e-1}$. It combines the projection in *Angle comparison* with a modification of the support argument in *Interval rank*. For $M$ squarefree and $Q\equiv2\pmod4$ the top dyadic correction has not been disposed of. The separate [mixed-digit result](../sieve/mixed-digits.md) handles certain such cofactors.

## 2. Projection onto the whole prime power

Put $a=\operatorname{rad}(M)$ and $N=MD$. For real $u\ge0$ and $y$ a unit modulo $D$ define
$$
 B_u(y)=\#\{j\in\mathbb Z: |j|\le Nu,\ (j,a)=1,\ j\equiv y\pmod D\}\pmod2.
$$
Write $x=\arccos(|P|/(2\sqrt Q))/\pi$ and let $\rho=x$ if $n=N$, $1/2-x$ otherwise. In particular $\rho$ is irrational. At failure the comparison yields
$$
                   Y=B_\rho+B_{\rho_0}+E\mathbf 1\in C_D^\perp       \tag{2}
$$
for one bit $E$, with $\rho_0=0$ for even $PQ$, and $\rho_0\in\{1/3,1/6\}$ otherwise.

Here are details of the change from [Angle comparison §1](../sieve/angle-lock.md). Use its field of conductor $N$ and test with $E_r(\zeta_D)$ in the real subfield of conductor $D$. At the real embeddings the bits are $S_r(j)$, so collecting positions over $\pm y$ gives the counts above. The full vector on $G_D$ pairs with $S_r$ to give the Legendre bit of $r$ at $p$. Indeed multiplication by $r$ permutes the cyclic group of all units modulo $D$ and its permutation sign is the product of the orientation signs on pairs $\{j,-j\}$. These orientation signs agree in product with the sine signs, as follows also by choosing the odd lift of each representative modulo $2D$. Thus any complement or constant gives only a multiple of that bit.

At odd primes the norm factor and the references have precisely the same valuations as in the cited proof. Away from $p$, any odd valuation of the norm factor at failure is impossible by the reduced order test, since $p$ is the largest index prime. Any odd reference valuation in the cases $4\mid Q$, $2\mid P$ or $PQ$ odd can likewise only be at $p$, since removing a different prime leaves order divisible by $p$. At $p$ the test reduces to $r$, since $\zeta_D$ reduces to one. The residue-field character on rational units is either trivial or the Legendre character, hence absorbed in $E$. The same modulo-four reference comparison settles the dyadic symbols in these cases.

When $Q\equiv2\pmod4$ use the positive reference $5-2\xi$ with $\xi=\zeta_N+\zeta_N^{-1}$. Remove one copy of a repeated prime of $M$, leaving the conductor divisible by $D$. Its relative norm is one modulo four since the trace of $\xi$ vanishes by summing the lifts. This applies also to $4\mid M$ by pairing opposite lifts. Dyadic norm compatibility then makes its total contribution trivial against the smaller test unit, exactly as in *Angle comparison*. This explains the repeated-prime qualification. In all cases (2) follows by quadratic Hilbert reciprocity. We use the cited comparison with its arithmetic inputs, without assuming a rank theorem.

## 3. The word has a fixed jump

On units $y$, the function $Y(ay)$ is the value at $t=y/D$ of a periodic step function $F(t)$, namely the sum of $E$ and the two functions
$$
             \sum_{j\in\mathbb Z,\ (j,a)=1}[\,|at+j|\le M u\,]
                  \pmod 2,\qquad u=\rho,\rho_0 .
$$
Indeed every position in the original sum has the form $ay+jD$ and $D$ is prime to $a$. Periodicity follows by translating $j$ by $a$. A rational endpoint can only have denominator dividing $6a$ and so cannot coincide with $y/D$ for unit $y$ and large $p$. We fix arbitrary consistent one-sided conventions at the endpoints, including removing isolated singletons. There are at most $4a$ changes. There is a genuine irrational change, since each of the points $(M\rho-j)/a$ for unit classes $j\bmod a$ is distinct from all the other endpoints modulo one. For $a=1$ the unique class counts. Thus the changes have a positive minimum spacing independent of $p,e$, for either possible rational reference.

We prove a useful general fact. Given any such fixed nonconstant step function with $A$ changes and values in bits, the dilates $y\mapsto F(iy/D)$ for $i$ prime to $p$, restricted to units, have rank modulo functions of $y\bmod D/p$ at least $c_A\sqrt D$ for large $p$, uniformly in $e\ge2$. In our application the functions are even, so the rank on the full unit grid also measures rank on the quotient by signs.

## 4. Incidence estimate at a prime power

Put $B=\lfloor\sqrt D/8\rfloor$. For a fixed residue $u$ modulo $D$ and a residue $y$, let
$$
       n(y)=\#\{B<i\le2B: |iy-u|_D\le2B\},
$$
using least absolute residue. Then for $t\ge2$,
$$
             \#\{y:n(y)\ge t\}\ll B^2/(t-1)^2.               \tag{3}
$$
As in *Interval rank*, all the hits $(i,w)$ with $w\equiv iy-u\bmod D$, $|w|\le2B$, lie on one rational line. The determinant of two differences is divisible by $D$ and bounded by $8B^2<D$. Choose its primitive direction $(d,r)$ with $d>0$. Relative to the first point the other points have differences $k_j(d,r)$ with distinct positive $k_j$. Let $p^s$ be the largest power dividing every $k_j$. The largest $k_j$ is at least $(t-1)p^s$, giving
$$
        1\le d\le B/((t-1)p^s),\qquad |r|\le4B/((t-1)p^s).
$$
For some $j$ the valuation is exactly $s$, so $dy\equiv r\pmod {p^{e-s}}$. Here $s<e$ since each $k_j\le B$. Primitivity now forces $p\nmid d$. Each direction therefore allows at most $p^s$ residues $y$. Summing $O(B^2/((t-1)^2p^{2s}))$ directions with that multiplicity proves (3). This is the point where cancelling an arbitrary positive step as if it were a unit would fail. In particular the total number of incidences on positions with $n(y)>L$ is $O(B^2/L)$ for $L\ge2$.

## 5. Keeping the rank after deleting the lower layer

Put $S=D/p$. Apply the same linear operation to every dilate, evaluating on $y$ with $y,y+1$ units,
$$
 W_i(y)=F(iy/D)+F(i(y+1)/D),\qquad
 V_i(y)=W_i(y)+W_i(y+S).
$$
This kills every function of $y\bmod S$. Use $B<i\le2B$ prime to $p$. On the full grid the support of $W_i$ in the coordinate $iy$ consists of $A$ intervals of length $i$, one before each sampled change. For large $p$ these intervals are disjoint since the changes have fixed positive separation. For $W_i(y+S)$ the same intervals shift by $-iS$. Overlap between the two lists can occur only if $iS$ is within $2B$ of the difference of two sampled changes. Since $4B<S$, this eliminates at most $A^2$ classes of $i\bmod p$ and hence $o(B)$ slopes. The nonunits also cost $o(B)$ slopes. For every remaining slope, removing the positions with $p\mid y(y+1)$ costs at most $2(i/p+1)$ points per interval because $i$ is a unit. Thus each surviving $V_i$ has weight between $AB$ and $4AB$ for large $p$.

There are $\gg_A B^2$ incidences. They lie in $2A$ families of the form (3), using $y$ or $y+S$ and a single sampled endpoint. Discard the incidences of each family at its own positions of multiplicity above a sufficiently large constant. The tail bound retains $\gg_A B^2$ incidences and now each position carries only $O_A(1)$. Thus the original union of supports has size $\gg_A B^2$. Any basis of these rows chosen from them covers the same union, so has size $\gg_A B$. This proves the general fact of §3.

Finally the space $C_D$ is translation stable under multiplicative units, by $S_r(uj)=S_{ru}(j)+S_u(j)$ for odd lifts. Hence all the dilates of $Y$ lie in $C_D^\perp$. Summation on each fiber of $G_D\to G_{D/p}$ followed by lifting is a self-adjoint projection onto $O_D$, since each fiber has odd size $p$. It preserves $C_D$ and its orthogonal complement by translation stability. Consequently the image of $C_D^\perp$ modulo $O_D$ has dimension exactly $\dim(C_D^\perp\cap O_D^\perp)=\delta_{\rm new}(D)$. The rank bound proves (1).

## 6. Reproducible checks

Run [check_square_sign.py](check_square_sign.py) with Python 3.10 or later and assertions enabled. A generator $r$ of the full unit group, lifted odd, suffices since the signature cocycle generates all rows from its translates. Write the row of $S_r$ in generator order as a binary polynomial of length $d=\varphi(D)/2$. The new deficiency is the degree of its gcd with $(X^d+1)/(X^{d/p}+1)$ by cyclic linear algebra. The old component uses $X^{d/p}+1$. The factors are coprime since $p$ is odd, even when $d$ is even.

The checker compares this calculation with direct row reduction at small conductors. Through $p=211$ for squares and $p=43$ for cubes it finds no positive new deficiency. At squares it finds positive old deficiency at $29,113,163,197$, respectively $3,3,2,3$. It also tests the projected-word formula and the two successive differences on sample irrational cutoffs. These computations give no asymptotic rank bound.

## 7. Pairing the remaining dyadic corrections

Suppose now $Q\equiv2\pmod4$. Fix **any finite set** of positive cofactors $m$. At a given $D=p^e$ with $e\ge2$, two distinct failures at $m_1D,m_2D$ imply
$$
                         \delta_{\rm new}(D)\gg_{m_1,m_2}\sqrt D
$$
for all sufficiently large $p$. In particular along any family with $\delta_{\rm new}(D)=o(\sqrt D)$ at most one cofactor in the list can fail at each large $D$. It must be squarefree by §1. The exceptional cofactor could vary with $D$.

It remains to prove the pair assertion for two squarefree $m$. Thus $M$ is odd squarefree and $m=M$ or $2M$. Keep the notation of §2 and take compatible roots $\zeta_N=\exp(2\pi i/N)$ and $\zeta_D=\zeta_N^M$. At a failure use the reference $5-2\xi$ in that section. The real bits are all zero for the reference. Its dyadic contribution against the test from conductor $D$ is calculated using its relative norm to the real field $L$ of conductor $D$. Modulo four this norm is
$$
  1-2\operatorname{Tr}(\xi)
    =1-2\mu(M)(\zeta_D^{1/M}+\zeta_D^{-1/M})
    \equiv 1-2(\zeta_D^{1/M}+\zeta_D^{-1/M}).
$$
Here exponents use inversion modulo $D$. Indeed choose lifts of the identity on $L$ indexed by units congruent to one modulo $D$. In the CRT decomposition the $M$-components run once through all primitive roots of order $M$, whose sum is $\mu(M)$. This includes $M=1$.

Apply $\sigma_M:\zeta_D\mapsto\zeta_D^M$ to the norm and the test simultaneously, preserving the sum of the dyadic symbols. Equivalently in the original comparison choose the test $\sigma_M^{-1}E_r(\zeta_D)$. Its sign at $j$ is $S_r(j/M)$, so the projected real vector in this convention is $y\mapsto B_\rho(My)$. Its reduction at $p$ remains $r$. After applying $\sigma_M$ the reference norm is congruent to $1-2(\zeta_D+\zeta_D^{-1})$ modulo four. Dyadic units congruent modulo four have identical symbols against any unit by the same unramified criterion as in §2. Thus for the two failures the entire dyadic correction is identical. Add the comparisons to obtain
$$
                 B_{\rho_1}(M_1 y)+B_{\rho_2}(M_2 y)+E\in C_D^\perp
$$
where each $B$ uses its own cofactor.

The jump locations of the step function for $B_\rho(My)$ are exactly $\pm x+u/m$ modulo one with $(u,m)=1$. Indeed for $m=M$ the two endpoints are $\pm x-j/M$ for $(j,M)=1$. For $m=2M$ the complement of the angle gives $\pm x+1/2-j/M$ instead, and the rational offsets run through the reduced fractions of denominator $2M$. Since $x$ is irrational and the two denominators differ, no two jumps cancel. The proof of §§4–5 now applies unchanged. The result uses the positive reference at two and permits either sign of $C_n$.
