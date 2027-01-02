# A fourth center, and one remaining correction at the fifth

[Two-probe setup](two-probes.md) · [Induction](ZeroSign.lean) · [Local result for arbitrary conductors](local-quartet.md) · [Lean](MinusOne.lean) · [Replay](MinusOne-checks.txt) · [Audit](audit-minus-one.py) · [Output](audit-minus-one.txt)

**Paper theorem with partial Lean certificates.** Let $p=24n+17>30$ be prime, $f=\operatorname{ord}_{\pm p}(2)=(p-1)/4$. At center $-1$ use labels $(2,3,4,6)$. Two fixed unit pairs give the matrix
$$
                           \begin{pmatrix}1&0\\n&1\end{pmatrix}
$$
on the difference of the two local torsion corrections. They force agreement at every halving, even for the zero norm operator. There is no supplementary order, alignment or unit rank test for this matrix. The pairs of labels $(2,4)$ and $(3,6)$ always lie within doubling orbits.

**Lucas application.** Under full circular digit rank, if also $p\equiv65\bmod72$, a failure in the $-1$ row is impossible. In the [earlier prime setup](recursive-norm.md#2-from-a-failure-to-a-single-aligned-orbit) this gives an odd primitive divisor outside the discriminant of odd multiplicity for admissible odd $P,Q$ at index $p$ if $Q\equiv1\bmod4$, and at $2p$ if $Q\equiv3\bmod4$. Indeed the center is the reduction of $s(P^2/Q-2)$ modulo four, for $s=1,-1$ respectively. Depth two is excluded by the odd total trace at the odd centers. For greater depths the aligned pairs give the required branch, full digit rank supplies global division, and the matrix and terminal test below give the contradiction by [noLift](ZeroSign.lean).

At $+1$ on $(2,3,4,5)$ a single row $(n,1)$ leaves only the discrepancy $(1,n)$ besides zero. In particular, **for $p\equiv137\bmod360$ both odd centers have a guaranteed terminal obstruction and aligned labels**. With the same order and rank assumptions the missing step for the odd rows in this subfamily is to rule out that one discrepancy at $+1$. No infinitude of primes with these order and rank conditions is asserted.

## 1. The two observations at minus one

Use the notation and the least-root rules of [the two-probe argument](two-probes.md#1-two-observations-killing-global-points). At the embedding $i$ write $e_j=\sin(j\pi i/p)/\sin(2\pi i/p)$. For the two Kummer coordinates use
$$
             (e_8e_{18}e_{24},\,e_1e_3e_7e_9),\qquad(e_4e_{10}e_{12},\,1).
$$
Every entry defines a unit since the sums of subscripts are even. Replacing $\eta_j$ by $1/(\eta_j+1)$ multiplies all three cubic differences by the same factor $\prod_j(\eta_j+1)^{-1}$. Its sign follows from $\eta_j+1=e_{3j}/e_j$. The Lean check **signs** verifies the real rules on the whole interval by splitting at the zeros of these sines and the difference and unit factors. Hence both observations vanish on global points by Hilbert reciprocity. They also vanish on formal points of positive depth.

In the residue algebra write $Z_j=\bar\eta_j$, $Z=Z_1$, $X_j=1/(1+Z_j)$, $X=X_1$, $Y=1/Z$. As in the [local calculation](local-quartet.md), add $H=X_2+X_3+X_4+X_6$ to the three digits of the original differences. Apply the unit digits to the two torsion columns exactly as in the preceding matrix calculation. Before tracing, the result modulo $B^2+B$ is
$$
             \begin{pmatrix}
                  Y+X^5 & 0\\
                  X+X_3+X^3 & X+X_3
             \end{pmatrix}.
$$
The four rational witnesses for $B$ in the [binary polynomial convention](two-probes.md#2-four-rational-identities) are $(511,1844),(1364,5185),(31,60),(84,187)$. Lean checks the cross products. Denominators of the witnesses in this note have irreducible factors of degree at most four, all among the encodings $2,3,11,25$. The original differences and sine factors are nonzero by the order of the root of unity. The component trace of $Y$ is one by telescoping $s_1+s_2$ up to $2^f=-1\bmod p$, where $s_j=(1+\bar\zeta^j)^{-1}$. The earlier [trace identities](two-probes.md#3-the-traces-without-a-search) give one for $X+X_3$ and $1+n$ for $X^3$.

## 2. Why the fifth power disappears

Set $z=\bar\zeta$. In characteristic two,
$$
 X^5=\sum_{1\le j<p,\ j\bmod24\in E} z^j,\qquad
 E=\{1,3,4,5,12,13,14,16,18,20,21,23\}.
$$
Multiplying by $(1+z+z^{-1})^5$ takes shifts $0,\pm1,\pm3,\pm4,\pm5$. The cyclic result has coefficient one except at zero and evaluates to one. The check at length 41 in **cyclic** handles every interior residue and the ten wrap positions for $p\equiv17\bmod24$.

Select the even exponent from each inverse pair and divide by two. This preserves the quadratic character. The resulting representatives are the integers $k$ up to $p/2$ with residues $2,6,7,8,9,10\bmod12$, numbering $6n+4$. We show that evenly many are nonsquares. This suffices since in the two-place case the component traces of $Z_j$ are the two complementary binary periods distinguished by the square class of $j$.

Write $\chi$ for the quadratic character and $C_i=\sum_{1\le j<ip/24}\chi(j)$. Replace each $k$ by $(k+bp)/12$, choosing $b=7k\bmod12$ in $0,\ldots,11$ for integrality. The change of character by the fixed factor $\chi(12)$ does not affect the parity for an even number of terms. The resulting intervals in units of $p/24$ have width one and left endpoints $4,12,2,16,6,20$. Reflecting above $p/2$ gives precisely the intervals $(2,5),(6,8),(11,12)$ with internal endpoints harmless. Their character sum is
$$
                 C_5-C_2+C_8-C_6-C_{11}.
$$
As in the earlier trace argument $C_8=C_2$, $C_{10}=-C_2$, $C_{12}=0$. Pulling back the intervals of lengths $2,10,6$ by doubling on sign classes gives
$$
 C_2=C_1-C_{11},\qquad C_{10}=C_5-C_7,\qquad C_6=C_3-C_9 .
$$
Tripling gives $-C_3=C_1+C_9-C_7$. Thus the sum is $2C_9$. The nonsquare count is $3n+2-C_9$, even since $C_9\equiv\lfloor9p/24\rfloor=9n+6\bmod2$. This proves the zero trace and the asserted triangular matrix.

**Beyond two places.** For any prime $p=24n+17>30$, the doubling subgroup lies among the squares. Group the dyadic places into the two halves indexed by squares and nonsquares, fixing a primitive residue root. For corrections constant separately on each half, the rows become $(\epsilon,0),(*,1)$ with $\epsilon=[2^{(p-1)/4}=-1\bmod p]$. Indeed the two aggregate traces of $X^5$ still vanish by the same count, summing over each half of sign classes. For $Y$ the sum over square representatives of $s_j+s_{2j}$ counts sign flips under doubling. Multiplying the folded congruences gives precisely $\epsilon$. For $X+X_3$ tripling interchanges the halves and the total trace of $X$ is one. Thus if $\epsilon=1$ these observations exclude every nonconstant correction of this restricted form. They do not settle arbitrary independent corrections at many places.

## 3. Plus one

Use $(2,3,4,5)$ and
$$
                    (e_1e_3e_4e_8e_{18}e_{24},e_1e_3e_4).
$$
At this center $\eta_j-1=(\eta_{2j}+1)/(\eta_j+1)$, so the common digit is $H_0+H_0^2$ for $H_0=X_2+X_3+X_4+X_5$. The real rules and the following row modulo $B^2+B$ are checked by **otherSigns**, **otherFirst**, **otherSecond**:
$$
          (Y^3+Z_3^{-3},\,Y^3+Z_3^{-3}+X_3^3).
$$
The witnesses are $(11193,19924),(40453,1633524)$. Tripling swaps the two places, so the trace of the first entry is the total trace of $Y^3$, previously shown to be $n\bmod2$. The second therefore has trace one. Of the three nonzero discrepancies only $(1,n\bmod2)$ survives. The pairing $(2,4),(3,5)$ is aligned if $\chi(5)=-1$.

## 4. Terminal tests by residue class

The two centers have the same reduced root function. In the binary cyclotomic algebra $X_i=\sum_{1\le k<p,\ k\equiv1\bmod3} z^{ik}$, checked by multiplying by $1+Z_i$ using $p\equiv2\bmod3$. The indicated residues are stable under negation. The trace pairing on the sign-class basis is the identity, so the total trace of $X_iX_j$ is
$$
 b(i,j)=\sum_{k=1}^{(p-1)/2}[ik\bmod p\equiv1\bmod3]\,[jk\bmod p\equiv1\bmod3]\pmod2.
$$
Indeed relabel the shared exponent by $ijk$ as in [the even case](two-probes.md#5-joint-test-at-the-even-centers). A period of this formula is $6\operatorname{lcm}(i,j,2)$, since after cutting the interval for $k/p$ at multiples of $1/i,1/j$ all endpoints shift by multiples of six and the summand has period three within each interval.

For minus one the first terminal product has total trace $b(2,4)+b(2,6)+b(3,4)+b(3,6)$. The common period is 72. At residues $17,41,65$ the answers are $0,0,1$. For plus one the second product gives $b(4,2)+b(4,5)+b(3,2)+b(3,5)$, of period dividing 360 and equal to one at 137. These finite values are kernel checked. At $137\bmod360$ we also have $\chi(5)=-1$. A zero total trace need not mean zero component vector.

## 5. What was measured

For all 54 primes $30<p<3000$ with $p\equiv17\bmod24$ the [audit](audit-minus-one.py) checks the aggregate formula and, for the 25 with two places, the two-place formulas directly by binary cyclic convolution. The separate rank calculation takes all real least-root observations by solving for signatures from the digit basis. The basis is defective at 113, 953 and 2297, marked by negative rank entries.

* At all 51 full-rank inputs the same quartet $(2,3,4,6)$ attains full synchronization rank at **both** odd centers. Among them 41 also have a nonzero terminal vector on that quartet.
* For the alternative plus-one quartet $(2,3,4,5)$ the remaining discrepancy is detected in all 24 full-rank two-place cases. Ten also have the required alignment, and all ten pass the terminal test. The last column counts the real embeddings detecting the remaining discrepancy.

This is experimental evidence for the global restriction at plus one. The file [MinusOne.lean](MinusOne.lean) checks real sign tables, rational identities, cyclic coefficients, the final interval arithmetic, residue cases and binary elimination. The trace interpretations, reciprocity and Lucas descent are paper arguments. Compile [TwoProbes.lean](TwoProbes.lean) first and include its output directory in LEAN_PATH.
