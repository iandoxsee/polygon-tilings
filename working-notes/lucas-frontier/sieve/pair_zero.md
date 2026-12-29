# What does one zero tell us?

Let $p<s$ be distinct odd primes and $m=ps$. The [simultaneous problem](pair_transport.md#1-the-equations) asks whether the same binary weights $X_j$ on the unit positions and the same cutoff $a$ can match three prescribed tables of parities. Here $p,s$ divide an index cofactor. They are unrelated to any primality assumption on the Lucas coefficients.

**The exclusion for every $m\ge21$ remains open.** The distinction between two statements matters.

* The one-zero condition alone can be met for **every** pair of primes, at **any prescribed row**, even using a single position.
* With the other recognition equations imposed, one zero is equivalent to a genuine ordinary solution. [Lean now proves both directions](PairFits.lean), starting with the original floor matrix. Two independent computations exclude solutions through product 1,200.

There is also an [unbounded exclusion at the quarter cutoff](#the-quarter-cutoff), including both exceptional orientations for every pair.

## A single position can put the zero anywhere

Write $E(i,k)$ for the upper answer at the residue $u$ with $u\equiv i\bmod p$ and $u\equiv k\bmod s$. Pick **any** two distinct nonzero columns $k_0,k_1$ and any nonzero row $h$ modulo $p$. There exist $a$ and a single unit position $j$ such that

$$
 E(i,k_0)+E(i,k_1)=1+[i=h]\qquad(1\le i<p).
$$

The choices can depend on the columns and on $h$. We may take $0\le a\le(m-1)/2$.

![Example at 77. Two intervals on seven positions miss only the highlighted position.](pair_zero.svg)

**Proof.** Temporarily include row $i=0$ as an auxiliary residue. Choose $j\bmod s$ by

$$
 (k_1-k_0)j\equiv D\pmod s,\qquad D=p(s-1)/2.
$$

This residue is nonzero. Since both multipliers agree modulo $p$, the two products $uj$ differ by $D$ modulo $m$. As $i$ varies, the product for column $k_0$ ranges over the $p$ points $y$ in the fixed class $k_0j\bmod s$, in some order depending on $j\bmod p$.

The two terms of the floor bit that vary with $u$ have numerators $uj$ and $uj+a-j$. Increasing either by $D$ changes its floor exactly when its residue is in $I=[m-D,m)$. Changing the lift of the increment adds the same integer to both floor differences, harmless modulo two. Thus the contrast is

$$
 [y\in I]+[(y+a-j)\bmod m\in I].
$$

Put $q=(p-1)/2$. On the cyclic list of $p$ points in steps of $s$, the interval occupies $q$ or $q+1$ consecutive positions because $q<D/s<q+1$. Complement both indicators if necessary to work with a block of length $q$. Translating it by $q$ steps in either direction gives a disjoint block. The two blocks cover all but one position. The two directions leave different gaps, as seen by starting with the block $0,\ldots,q-1$ on a cycle of length $2q+1$.

Choose the direction whose gap $y_*$ is nonzero modulo $p$. At most one gap could have residue zero. We have only fixed $j\bmod s$, so now set $j\equiv y_*/h\bmod p$. This makes the gap occur at row $h$. Choose $a-j\equiv\pm qs\bmod m$ for the selected direction. If necessary [reflect](pair_fold.md) $a$ to $m-1-a$ and $j$ to $-j$ to place the cutoff in the lower half. This preserves every coefficient.

For the picture, $p=7,s=11$, $k_0=3,k_1=7$, $j=61$, $a=28$. The auxiliary row is the leftmost point $y=7$ and is discarded. The gap $y=40$ has $40/61\equiv1\bmod7$. The [construction check](audit_contrast.py) tests both the original floors and the prescribed zero for all 116,384 choices of ordinary anchors and rows through product 1,200.

**Even the two lower levels can agree.** At $m=21$, $a=0$, take $X$ supported at 11 and ordinary inverse parameter $c=2$. Columns 6 and 2 agree only in row 2. Both lower targets match, but the upper row at $u=4$ fails. The check above includes this example. The remaining upper columns carry essential information.

## The complete recognition theorem in Lean

Fix the inverse residue $d$ modulo $s$. Use the [two selected columns](pair_transport.md#3-an-exact-recognition-test-for-ordinary-targets) to read a contrast $v$. The theorem requires the following four conditions on the same $X$.

1. The smaller-prime answers equal the weighted sums recovered from $v$.
2. The larger-prime answers equal the prescribed target at $d$.
3. Every upper column equals the reconstruction from $v$, normalized at $(1,1)$.
4. Exactly one entry of $v$ vanishes.

[PairRecognition](PairRecognition.lean) proves the equivalence on arbitrary tables. It obtains the missing residue from the zero and constructs a common inverse by the Chinese remainder theorem. [PairFits](PairFits.lean) proves **fits_iff** for the actual executable four-floor equations, arbitrary cutoff and arbitrary weights. Neither proof assumes any rank or invertibility of the interval operator. The exceptional signs have separate target formulas.

## Two linear tests for the unrestricted problem

Here is a stronger conjecture suggested by the calculation. For each fixed pair and cutoff, let $B$ denote the complete three-level matrix. For $r=p$ or $s$ fix a nonzero residue $d\bmod r$. Consider all ordinary targets $T(c)$ with $c\equiv d\bmod r$. Call this family feasible if

$$
 BX=\sum_{c\equiv d\bmod r}\lambda_c T(c),\qquad
 \sum_{c\equiv d\bmod r}\lambda_c=1
$$

over the binary field, with $c$ ranging over units modulo $m$. A genuine target would give a feasible family in **both** directions, by selecting it alone. The two feasibility tests can use entirely different mixtures and even different weights $X$. It therefore suffices to prove that at every cutoff one of the two primes has no feasible family.

Equivalently a family fails precisely when a single sum of equations gives zero on all columns of $B$ and one on **every** target of that family. Indeed the augmented columns $(B_j,0)$ and $(T(c),1)$ must span $(0,1)$ for feasibility. If they do not, separate that vector from their span by a linear functional. Its last coefficient must be one, giving the stated sum.

**Conjecture.** For $ps\ge21$, at each cutoff at least one of the two directions rejects all its families. A proof would settle the ordinary part of the simultaneous problem. The converse need not follow, since feasibility in both directions need not produce a common target.

### Computation

The [row calculation](pair_cross.cpp) and [column calculation](audit_pair_cross.cpp) both tested the entire range $ps\le1200$ including 15. Reflection identifies $a$ with $m-1-a$. Since $T(c)=T(-c)$, we keep the sign with $1\le c\bmod s\le(s-1)/2$. For the other direction we group the stored columns by $c\bmod p$ **up to sign**. This gives the same family because we may negate any representative.

| Test | Result |
|---|---:|
| Distinct pairs, including 15 | 234 |
| Pair and cutoff choices after reflection | 72,145 |
| Families with the residue fixed at the larger prime | 5,075,626 |
| Feasible families in that direction | 2 |
| Cutoffs with feasible families in both directions | 1 |
| Eligible pairs with any individual solution, including either sign | 0 of 233 |

The two survivors of the first test were $(m,a,d)=(15,5,2)$ and $(77,20,5)$. At 77 the [three-target mixture](pair_transport.md#the-failure-at-77) passes, but **every** family fixing the residue modulo 7 fails. At 15 the known solution survives. The second direction is only needed at cutoffs surviving the first. These are numerical results, with [per-pair output](pair_cross.txt). The previous [finite exclusion in Lean](pair-lean.md) goes through 300.

## The quarter cutoff

For the two reflected cutoffs with $\min(a,m-1-a)=\lfloor m/4\rfloor$ we obtain the following results without a product bound.

* Both exceptional signs are impossible for **every** pair.
* If one prime is 3, every ordinary target is impossible as well.

![Two equal rows settle the case away from 3. Five arithmetic identities eliminate the remaining classes when 3 is a factor.](pair_quarter.svg)

For $3<p<s$, the two multipliers $1\pm1/3$ have identical coefficient rows. The targets for either exceptional sign differ by one. [Lean proves the contradiction](PairCollision.lean). The [short-relation argument](pair_sparse.md) explains why these two multipliers appear. For ordinary targets the same coincidence gives a necessary condition, with no general contradiction yet.

For $p=3$ those multipliers are unavailable. The [four-row proof and five identities](thirdquarter.md) instead combine the upper table with the level at $s$. For the ordinary problem just four rows suffice. For the exceptional problem two independent computations cover all primes using residue classes and direct small cases. The [identity audit](audit_thirdquarter.py) also tests the component formulas on individual floor columns.

**Consequence for more factors.** In the [squarefree system](pair_span.md#1-the-common-system) take any odd squarefree composite cofactor $h$. Then the global cutoff $\lfloor h/4\rfloor$ is impossible. If $3\mid h$, project to $m=3s$ with $s$ another prime divisor. Since $4a$ is $-1$ or $-3$ modulo $h$, the projected cutoff is one of the two quarter cutoffs modulo $m$. The result just proved applies whether $h=m$ or $h/m>1$.

If $3\nmid h$, use the two equal rows at $h$ itself. For each divisor $v>1$ of $h$ the contrast in the exceptional target contributes $1+[v\equiv3\bmod4]$. There are $2^{\omega(h)}-1$ such divisors, an odd number. The residue bits sum to zero modulo two since every prime factor occurs in $2^{\omega(h)-1}$ divisors and $\omega(h)\ge2$. Hence the total contrast is one. This uses the [top-level formula](bridge.md#1-a-criterion-for-arbitrary-odd-cofactors). It rules out one global cutoff in that arithmetic reduction. It does not settle the existence of a Lucas witness.

## Why longer relations may be necessary

The [classification of short upper relations](pair_sparse.md) gives a limitation on possible proofs. When both primes tend to infinity and the normalized cutoff stays away from the endpoints and midpoint, the only bounded-length upper row dependencies are the predicted two-row coincidences at the third and quarter cutoffs. This is a paper proof using a limiting torus. The [mixed-level extension](pair_sparse.md#mixed-levels-at-almost-every-cutoff) shows that even with both lower levels available, the fraction of cutoffs admitting a relation with at most any fixed number of rows tends to zero as both primes grow. The linear tests allow the number of rows in each certificate to grow.

## Reproduce

From this directory with Python 3.10+, GNU C++17 and the [Lean project](../../lean/) dependencies prepared, run the following with assertions enabled.

~~~sh
bash verify_recognition.sh | diff - recognition-lean.txt
python3 -B audit_contrast.py
python3 -B thirdquarter.py
python3 -B audit_thirdquarter.py
python3 -B audit_quarter.py
python3 -B audit_pair_sparse.py
python3 -B audit_mixed_short.py
g++ -std=c++17 -O3 -march=native -fopenmp pair_cross.cpp -o /tmp/pair-cross
OMP_NUM_THREADS=3 /tmp/pair-cross | diff - pair_cross.txt
g++ -std=c++17 -O3 -march=native -fopenmp audit_pair_cross.cpp -o /tmp/pair-check
OMP_NUM_THREADS=4 /tmp/pair-check
~~~

[Lean declaration and axiom log](recognition-lean.txt). The checked equivalence and the quarter obstruction away from 3 use only standard Lean axioms. The other mathematical arguments here are drafts for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, software and writing. No claim of priority is made.
