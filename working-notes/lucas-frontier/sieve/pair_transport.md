# Two columns determine an inverse target

**Question.** Can a single binary vector give the required answers at $p,s$ and $ps$, for distinct odd primes $p<s$ with $ps\ge21$? This is the [simultaneous system](pair_span.md#1-the-common-system) arising in the search for a primitive prime divisor of odd multiplicity in a Lucas sequence. **The exclusion for every pair remains open.** The primes here divide an index cofactor. The recurrence coefficients $P,Q$ need not be prime.

Here is a way to recognize the prescribed answers. Arrange the upper answers in a table by the residues of the row index modulo the two primes. In the right order, many columns repeat. Each time a column changes, **every entry flips except one**. The position that stays fixed tells us the missing inverse residue.

* For every pair, all three kinds of upper target have row rank $p-1$, the maximum possible. This includes both exceptional orientations.
* For ordinary targets, fixing the inverse residue modulo $s$ lets us recover the entire smaller-prime target from just two upper columns. We give an exact test using linear equations and one condition on how many positions are selected.
* At either prime we can also remove most explicit inverse terms by comparing neighboring elements in multiplication orbits. No invertibility of the [interval operator](pair_glue.md) is needed.

The distinction between one position and an odd number of positions matters. At $7\cdot11$ we found a sum of three targets that passes every floor equation **and has full upper rank**.

![At product 77 three positions are selected after complementing the raw contrast.](pair_transport.svg)

## 1. The equations

Let $m=ps$, let $a$ be a cutoff modulo $m$, and take $X_j$ in $\mathbb F_2$ for each unit $j$ modulo $m$. Write $f_d(z)=(z\bmod d)\bmod 2$, $H_d(z)=[2(z\bmod d)>d]$, with least nonnegative residues. Put

$$
 B_{d,u}(j)=f_d((u-1)j+a)+f_d(uj)+f_d(j)+f_d(a),\qquad E_d(u)=\sum_j X_j B_{d,u}(j).
$$

These are the original four floors modulo two since $d$ is odd. We require $E_d(u)=T_d(u)$ for every unit $u$ modulo $d$, for $d=p,s,m$. Let $S(z)=H_p(z)+H_s(z)+H_m(z)$. All divisions inside a residue mean modular inverses.

* In the ordinary case $L>1$, use $c=L^{-1}\bmod m$ and $T_m(u)=S(c/u)+S(c)$. The label $L$ in the computations records a residue, so it can equal 1 modulo $m$.
* In the exceptional case $L=1$, use $c=1$ and $T_m(u)=S(e(u^{-1}-1))$, $e=\pm1$.

In both cases, for $r=p,s$ and $l=m/r$,

$$
 T_r(x)=H_r(c/(lx))+H_r(c/l).
$$

All three equations at 1 hold automatically. The pair $3,5$ is a useful control. At $a=5$, $L\equiv7,8\pmod {15}$ both work.

## 2. A table with at most p different columns

Take $z=c/u$ or $z=e(u^{-1}-1)$ respectively. Write $2z=w/u+t$, with $(w,t)=(2c,0)$ or $(2e,-2e)$ modulo $m$. The unit $u$ corresponds to $(i,k)=(u\bmod p,u\bmod s)$. Relabel these coordinates by

$$
 x=(w/i+t)/s\pmod p,\qquad y=(w/k+t)/p\pmod s.
$$

The labels are least residues. They run independently through all residues except the single row $sx\equiv t\pmod p$ and the single column $py\equiv t\pmod s$. Indeed inversion and multiplication by a unit permute nonzero residues, and the Chinese remainder theorem combines any two choices.

Now $2z\equiv sx+py\pmod m$. The identity $H_d(z)=f_d(2z)$ converts the upper bit to $x+y+[sx+py\ge m]$ modulo two, since $0\le sx+py<2m$. The bits at $p,s$ are respectively $x+\lfloor sx/p\rfloor$ and $y+\lfloor py/s\rfloor$. Thus with $b=\lfloor py/s\rfloor$ the full upper column is

$$
 C_b(x)=F(x)+b+[x+b\ge p],\qquad
 F(x)=\lfloor sx/p\rfloor+C. \tag{1}
$$

Here $C=S(c)$ for ordinary targets and $0$ otherwise. The threshold in (1) follows by dividing $sx+py\ge ps$ by $s$. This explains the repetitions. It also gives the useful difference

$$
 C_{b-1}(x)+C_b(x)=1+[x=p-b],\qquad 1\le b<p. \tag{2}
$$

### Why all the rows are independent

First check which classes $b$ occur. For $b=0$ take $y=1$ in the ordinary case and 0 otherwise. For $1\le b<p$ start with $y=\lfloor bs/p\rfloor+1$, so $py=bs+d$ with $1\le d<p$ by coprimality. The missing residue can only interfere if $t=2$ and $d=2$, since $s-2\ge p$. Then $y+1$ works if $s>p+2$. For $s=p+2$, reducing $bs+2$ modulo $p$ forces $b=p-1$.

Suppose all classes occur and a nonempty set $I$ of active rows sums to zero in every column. By (2), membership of **each** positive residue in $I$ must equal $|I|$ modulo two. If $|I|$ is even, $I$ can contain only 0, impossible. If odd, it contains all $p-1$ positive residues and must also contain 0. One row is missing, again impossible.

In the remaining case $s=p+2$, $t=2$, the omitted row is 1 and the last class is missing. Equation (2) still forces membership of every $x=2,\ldots,p-1$ to equal $|I|$ modulo two. The only possibility is exactly these $p-2$ rows. But $C=0$ and their sum in class 0 is one. Indeed the floors at $x$ and $p-x$ sum to the even integer $s-1$, and removing $x=1$ removes $\lfloor s/p\rfloor=1$. This proves full row rank in every case.

A related statement survives arbitrary additions of row and column functions. No nonempty even subset of rows can sum to a constant across columns. The same difference argument applies since those added terms cancel. Equivalently, adding a reference row and a reference column by rectangle differences gives rank $p-2$ after deleting them.

## 3. An exact recognition test for ordinary targets

Fix $c_s=c\bmod s$ and allow $c\bmod p$ to vary. Use the original coordinates $i,k$ and put

$$
 k_0=2c_s/p\pmod s,\qquad k_1=k_0/\lceil s/p\rceil\pmod s,\qquad h=-2c/s\pmod p.
$$

These two columns have $y=1,\lceil s/p\rceil$, hence classes 0 and 1. The row label is $x=-h/i\pmod p$. By (2) their sum $v_i$ is **one everywhere except at $i=h$**. More generally the jump at class $b$ is $v_{bi}$, with the subscript reduced modulo $p$.

As $c\bmod p$ varies, $h$ takes each nonzero value once. In any linear combination of these targets with coefficients $\lambda_h$, the observed contrast is $v_i=\sum_h\lambda_h+\lambda_i$. Since $p-1$ is even,

$$
 \lambda_i=v_i+\sum_jv_j. \tag{3}
$$

This proves linear independence of the $p-1$ ordinary targets for fixed $c_s$. It also lets us recover lower answers without identifying $h$. Put

$$
 R(u)=\sum_{i=1}^{p-1} v_i\big(f_p(i/u)+f_p(i)\big). \tag{4}
$$

The weights sum to zero because division by $u$ permutes the nonzero residues. For a single target this leaves $f_p(h/u)+f_p(h)$. As $h=-2c/s$, negation complements both bits, giving precisely $T_p(u)$. By linearity the same formula recovers the smaller-prime part of any mixture.

**Converse.** Given a candidate $X$, read $v$ from columns $k_0,k_1$ of $E_m$. Compute $R$ by (4). For $b(k)=\lfloor p(k_0/k\bmod s)/s\rfloor$ form

$$
 A(i,k)=R(i/s)+R(i)+\sum_{d=1}^{b(k)}v_{di}.
$$

A solution for some ordinary $c$ with this $c_s$ exists with the given $X$ exactly when

1. $E_s=T_s$ for the fixed $c_s$ and $E_p=R$,
2. $E_m(i,k)=A(i,k)+A(1,1)$ throughout the table,
3. $v$ has exactly one zero.

For necessity, the first two terms of $A$ are $f_p(sh/i)+f_p(h/i)=\lfloor sx/p\rfloor\bmod 2$, because $x=-h/i$ and both complements cancel. The sum telescopes by (2). Normalizing at $(1,1)$ restores the constant. Conversely the unique zero supplies $h$, hence $c\equiv-sh/2\pmod p$. Combine this with $c_s$ and repeat the same calculation to recover exactly the prescribed three targets. For each fixed $c_s$ only the last condition is nonlinear. Replacing it by odd parity admits precisely odd mixtures by (3).

### The failure at 77

Take $p=7,s=11,a=20,c_s=5$. The labels $L=20,31,64$ give $c=27,5,71$ and $h=4,1,3$. The sum of the three complete targets is attained by the indicator of

~~~
1 2 3 8 12 13 16 17 19 27 29 30 36 39 43 47 50 52 58 59 61 64 67 68 72 73 76
~~~

Columns 3 and 7 give $v=(0,1,0,0,1,1)$. The [kernel calculation](Pair77.lean) checks this support against the original equations for the sum. An independent column-span calculation tried all 32 odd subsets in this family. Only this triple worked. The mixed upper table itself has rank six. Thus adding full rank to the parity relaxation still leaves a false positive.

## 4. A different way to remove lower inverse terms

This comparison works at either prime $r$, including for the exceptional orientations. Write $l=m/r$. For each nonzero residue $x$ modulo $r$, sum the upper equations on the unit lifts $u_i=lx+ri$, $1\le i<l$. Put $D_r(x)=E_r(x)+T_r(x)$.

**Claim.** Assuming the upper equations,

$$
 D_r(lx)+D_r(x)=\sum_j X_j\Delta_j(x)+\kappa(x),\qquad
 \Delta_j(x)=f_m((lx-1)j+a)+f_r((x-1)j+a). \tag{5}
$$

The correction is zero in the ordinary case. It is $1+[lx\equiv2\pmod r]$ for $e=+1$ and $[lx\equiv1\pmod r]+[lx\equiv2\pmod r]$ for $e=-1$.

**Coefficients.** Include the omitted lift $i=0$. In each of the two varying terms of $B$, multiplication by $j$ permutes the lifts. The sum of the parities over a full fiber above $z$ is $f_r(z)+(l-1)/2$. The two constants cancel, and the last two terms repeat an odd number of times. This gives

$$
 B_{r,lx}(j)+f_m(j)+f_r(j)+f_m(a)+f_r(a).
$$

Add back the $i=0$ term to remove it in characteristic two. Since $f_m(lxj)=f_r(xj)$, the result is $B_{r,lx}(j)+B_{r,x}(j)+\Delta_j(x)$.

**Ordinary targets.** Put $y=c/(l^2x)\bmod r$. Inversion and scaling send the unit lifts bijectively onto all lifts of $ly$ modulo $r$ except $ly$ itself. The sum of $S$ over the full fiber is zero. Indeed $H_m$ sums to $H_r(ly)+(l-1)/2$ by doubling the lifts and using the parity formula. The $H_l$ terms sum to $(l-1)/2$ and the $H_r$ terms to $H_r(ly)$. The constant $S(c)$ occurs an even number of times on the unit lifts. The surviving value is therefore

$$
 S(ly)=H_r(ly)+H_r(y)=T_r(x)+T_r(lx).
$$

**Exceptional targets.** Compare to the ordinary formula at $c=1$. For $v=p,s,m$ and $w=u^{-1}\bmod v$, moving from $H_v(w)$ to $H_v(w-1)$ changes the bit only at $u=2\bmod v$. Moving instead to $H_v(1-w)$ adds the further difference $1+[u\equiv1\pmod v]$, allowing for zero. On the unit lifts, indicators modulo $r$ repeat evenly and each special residue modulo $l$ occurs once. An indicator modulo $m$ occurs exactly when its residue agrees with $lx$ modulo $r$. This gives the two stated corrections and proves (5).

Consequently one may impose $\sum_jX_j\Delta_j(x)=\kappa(x)$ for all $x$ and check the original lower equation at **one representative per orbit** under multiplication by $l$. The error is constant on each orbit, and the orbit of 1 is already settled. When $l$ generates the units modulo $r$ there are no remaining representatives to check. The comparison equations themselves still have to hold.

## 5. What the computations establish

These counts use the original three levels in the order $m,s,p$. The upper test here differs from the upper interval test in the [one-bit theorem](pair_glue.md), which already uses restored rows. The range includes all 116 pairs with $ps\le600$ and identifies [reflected cutoffs](pair_fold.md).

| Candidates | Initial | Upper | Upper and $s$ | All three |
|---|---:|---:|---:|---:|
| Individual targets including exceptional signs | 5,974,550 | 1,201,649 | 18 | 2 |
| Ordinary families allowing odd mixtures | 738,451 | — | 167 | 2 |

For the second line, simultaneous negation of $c$ preserves the ordinary target, so take $1\le c_s\le(s-1)/2$. Eliminate $X$ with all target columns at once. Restrict the resulting zero-left-side rows to the family. An odd mixture is possible exactly when the all-ones vector is outside their row span, by orthogonality. Thus each rejected family has a single linear combination contradicting every member.

The two individual survivors are the control at 15. The two families are that control at $a=5,c_s=2$ and the triple at 77. The direct audit agrees with the transformed solver on every count in each pair's output. This compares counts, without certifying each rejection.

**Remaining problem.** Prove that the linear conditions of §3 never admit a contrast with exactly one zero for $ps\ge21$, and exclude the two exceptional targets. Full rank by itself cannot give the contradiction. The [arithmetic passage](pair_span.md#2-derivation) from a missing Lucas prime to the simultaneous system also remains a separate draft.

## Checks and scope

* [PairStair](PairStair.lean), [PairRecovery](PairRecovery.lean), [PairJumps](PairJumps.lean) and [PairClasses](PairClasses.lean) prove the coordinate and rank lemmas. In particular, **full_rank** takes the doubled residue congruences as hypotheses and rules out every nonempty zero row sum. **realize** shows that the allowed coordinates occur.
* [PairReadout](PairReadout.lean) proves the coefficient readout under the distinguished-row labeling. **recover** in PairRecovery proves (4) for a prescribed contrast and inverse residue. The [follow-up proof in Lean](PairFits.lean) now verifies the complete equivalence in §3. See [what the single zero can and cannot imply](pair_zero.md).
* [PairOrbit](PairOrbit.lean) checks the fiber sums, local sign differences, comparison given the reindexed upper sum, and orbit propagation. The bijection of unit lifts under inversion and the assembly of the exceptional correction are given here in prose.
* [Lean axiom report](pair-transport-lean.txt) includes [the witness at 77](Pair77.lean). The new declarations use only standard Lean axioms. The earlier [finite Lean exclusion](pair-lean.md) goes through product 300.
* [Transformed solver](pair_transport.py) uses the threshold table and (5). [Direct audit](audit_pair_transport.py) uses the original inverse formulas and all lower rows. Both share the prime list and use binary elimination. [Counts by pair](pair_transport.txt).
* [Rank and reconstruction audit](audit_pair_classes.py) checks the three compressed tables for all 1,356 pairs through product 7,000. It also checks rank on 29,052 direct inverse targets through product 600 and tests §3 on every ordinary one. The larger bound applies only to the rank experiment.

From this directory, with Python 3.10+ and the [Lean project](../../lean/) dependencies prepared, run

~~~sh
bash verify_transport.sh | diff - pair-transport-lean.txt
python3 -B pair_transport.py | diff - pair_transport.txt
python3 -B audit_pair_transport.py
python3 -B audit_pair_classes.py
~~~

Research draft for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, implementation and exposition. No priority claim is made.
