# A stronger torsion test and its limit

[Terminal trace](terminal-trace.md#5-what-remains-at-arbitrary-depth) · [Checker](audit-quartet-torsion.py) · [Output](audit-quartet-torsion.txt)

A nonzero terminal trace does **not** guarantee recovery of the designated formal halves by real signs. The stronger test below retains the entire dyadic square class. At $p=17,31,43$ the homogeneous torsion test succeeds on every quartet with nonzero trace. At $p=41$ there are counterexamples, and even at 17 the separate last-step condition can fail. In all examples other quartets suffice for the terminal test. These are tests of the iteration conditional on alignment and full circular digit rank.

## 1. A linear criterion

Take the elliptic double cover with branch roots $a,b,c,d$ in $K=\mathbb Q(\zeta_p)^+$ from a quartet, writing $d$ here for the fourth root. Assume full circular digit rank. Use the base proof of even valuations of all Kummer pair ratios, with the common rescaling at $p$. As in [the global descent](orbit-descent.md#2-retain-just-the-necessary-square-classes), every class with even valuations is represented by a unit, uniquely modulo squares given its dyadic digit.

Let $r$ count the dyadic places and let $w$ be a mask of those places. For a scalar $u$ of even valuations, select $u$ where the mask is 1 and 1 elsewhere. Recover a global unit class with those digits, denoted $V_w(u)$. Besides its real signs we can use the remaining dyadic bits
$$
 Q_w(u)=\text{local square-class bits of }u^w/V_w(u)\in\mathbb F_2^r.
$$
The quotient has zero digit. After removal of local squares it is $1+4z$, with bit the absolute residue trace of $z$. Thus $Q$ is additive separately in the mask and square class, and zero on constant masks. A necessary condition on every Kummer coordinate of a global point is that all these discrepancies vanish, alongside the adjacent-pair real conditions.

More precisely, at a halving step from formal depth at least two the designated half lies in the first formal neighborhood. It has zero digit but can have nontrivial remaining bits **at depth one**. For iteration via $Q$ require that the designated half have depth **at least two**, so it is itself locally double. At that point the only local contribution comes from a tuple of 2-torsion. For a half of depth one the prescribed remaining bits must instead be added as a right-hand side, as discussed below.

Write $x=(a-b)(c-d)$, $y=(a-c)(b-d)$ and $z=(a-d)(b-c)$. For a torsion class represented by an even subset the three Kummer coordinates relative to $a$ have the following square classes.

| Subset | $ab$ | $ac$ | $ad$ |
|---|---|---|---|
| $ab$ | $yz$ | $-z$ | $-y$ |
| $ac$ | $z$ | $-xz$ | $-x$ |
| $ad$ | $y$ | $x$ | $xy$ |

For instance at a marked root replace its vanishing factor by the inverse product of the other three differences there, using the equation to divide by the square of a local parameter. Multiplying over the two roots gives the table. Each row has product square and the first two generate all choices. Mask those two rows independently. For each resulting column take the three $Q$ vectors and all sign mismatches of the corresponding $V$ classes. Rank $2r-2$ is sufficient to eliminate every nondiagonal tuple when the designated half has depth at least two. Indeed the two constant masks are global torsion, which can be subtracted at each step. When using signs alone, rank $2r-2$ also suffices at depth one.

**Two places.** For the one nonconstant mask modulo constants, abbreviate $Q_w$ by $q$. The three nonzero torsion choices modulo the diagonal pass the dyadic test exactly under the respective conditions
$$
 q(-z)=q(-y)=0,\qquad q(z)=q(-x)=0,\qquad q(y)=q(x)=0.
$$
For example, if at least two among $q(x),q(y),q(z)$ lie outside $\{0,q(-1)\}$, signs are unnecessary for that step. When $q(-1)=0$, two nonzero values suffice and are necessary for dyadic detection alone.

## 2. The last step

In the terminal argument the designated depth-one formal point has remaining coordinate bits
$$
 M=(M_{ab,cd},M_{ac,bd},M_{ad,bc})
$$
by [the disk calculation](terminal-trace.md#5-what-remains-at-arbitrary-depth). If a global half differs from it by masked torsion, the sign mismatches must vanish and the torsion discrepancy must equal $M$. Thus it is enough that the joint matrix have full rank modulo diagonal and that $(0,M)$ lie **outside** its image. At depth three the aligned first half itself is the designated point, so only nonvanishing of $M$ is needed. For $p=17$, $c=\pm2$, the quartet $\{1,2,3,7\}$ has full combined rank but absorbs the prescribed nonzero vector. Each such center has four anchored examples. The output column `absorbed` counts only these full-rank examples with nonzero terminal trace. The last two columns are dimensions of the span of terminal bits from quartets certified for all steps by the sign and combined tests respectively.

## 3. Structural simplifications

At $\infty,2,-2$ both torsion matrices coincide. The transformation $a\mapsto1/(a-c)$ multiplies each of $x,y,z$ by the same inverse product of the four denominators. At $c=\pm2$ this is a global square by $2+\eta_i=\eta_{i/2}^2$ and the square ratios of $2-\eta_i$. The real order changes at most by reversal, so the tested pairs are unchanged. Terminal vectors can differ.

Every quartet preserved by an involution in the doubling subgroup has zero terminal vectors at every center. Such an involution acts freely, hence by a double transposition. It fixes each complementary pair product modulo two, and the relative trace from each residue field to its index-two subfield is zero on fixed elements. This explains all remaining deficiencies at 17.

## 4. Computation

The script works in $(\mathbb Z/8)[X]/\Phi_p$ with zero constant coefficient. At two, $u\mapsto \sigma^2(u)/u^4$ removes the residue and preserves square classes up to Frobenius squared. The coefficient of 2 after subtracting 1 gives the Frobenius translate of the usual digit, so simultaneous use on both sides recovers exactly the same global unit. The discrepancy bit after matching digits is computed by subtracting the two normalized units, dividing by four and tracing, since both reduce to one. Fourth powers of lifts of residue idempotents are idempotent modulo eight. The masks use sums over doubling orbits in the normal trace basis, omitting one direction for the constant mask.

Run `python3 -B audit-quartet-torsion.py`. Every quartet is conjugate to one containing 1. Counts are of such anchored quartets, allowing multiple representatives of an orbit. For $p=41,c=1$, the quartet $\{1,2,7,11\}$ has $M_{ab,cd}=M_{ac,bd}\ne0$, yet the second torsion column is entirely zero including all signs and dyadic bits. The printed hexadecimal coordinates use bit $i-1$ for $\eta_i$. This refutes universal detection. The Lucas assertion is unaffected. The checker and mathematical reductions are not formalized.
