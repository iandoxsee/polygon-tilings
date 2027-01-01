# From a product of Lucas terms to a new prime

[Main Lean theorem](LucasTwist.lean) · [Infinite applications](BothSigns.lean) · [Log](twist-checks.txt) · [Independent checker](check_twist.py) · [Moving tests](smooth-periods.md)

Take $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$, with coprime integers $P,Q$. Write $\Delta=P^2-4Q$. A witness at $n$ means a prime not dividing $\Delta$ which divides no earlier positive term and occurs to odd multiplicity in $U_n$.

## 1. The exact criterion

For $n>12$, put
$$
 B_n=\prod_{d\mid \operatorname{rad}(n)} |U_{n/d}|.
$$
Call a prime $r$ a candidate if $r\mid n$ and
$$
                n/r^{v_r(n)}\le r+1.
$$
There is at most one. Equivalently, every divisor of $n$ prime to $r$ must be at most $r+1$. This second version is used in Lean.

**Theorem (LucasTwist.dichotomy, kernel checked).** There is a witness if and only if $B_n$ is nonsquare and, if a candidate exists, $r B_n$ is also nonsquare. Zero counts as a square. There is no sign restriction on the roots. No nonvanishing, size or nontorsion hypothesis is required for this equivalence.

The statement takes a duplicate-free list of exactly the primes in $n$ and a positive $w$ with $n=w\prod p$. The recursive product starts at $w$ and branches on multiplying or skipping each prime. The two formulations agree by complementing subsets. The formal proof never assumes a factorization of a cyclotomic polynomial. For eligible inputs $B_n$ has the same square class as $|\Phi_n(\alpha,\beta)|$ by Möbius inversion. This last identification is unnecessary in Lean.

The distinction from the [earlier residual test](layer-primitive.md) matters for infinity. The residual is quick to check at a given $n$. Its gcd divisions are hard to predict from congruences in $n$. The product here may be much larger, but a test modulo an auxiliary prime can evaluate it using only a periodic recurrence. It suffices to obstruct at most two square classes, possibly with different tests. This supplies the arithmetic bridge from the local calculations to the witness itself. It does not prove either nonsquareness condition for every $n>30$.

## 2. How the proof fits together

1. **First-order lifting.** [LucasLift.linear](LucasLift.lean) proves by exact polynomial identities that for $a=U_d,b=U_{d+1}$ there are integers $l,x,y$ with
   $$
      U_{dk}=a l,\qquad U_{dk+1}=b^k+a x,\qquad l b=k b^k+a y.
   $$
   Hence if $r\mid U_d$, adjacent terms never vanish together modulo $r$, and $r\nmid k$, the extra factor $l$ is a unit at $r$. This proof also works with negative coefficients and zero terms.

2. **Repeated roots.** [LucasDiscriminant.ramified](LucasDiscriminant.lean) proves that at a prime of $\Delta$, $r\mid U_j$ exactly when $r\mid j$. For odd $r$ use $2^i U_{i+1}\equiv(i+1)P^i\bmod r$ by the recurrence. At 2 use the odd and even recurrences separately. Consequently a prime off the index occurring in the product automatically avoids $\Delta$.

3. **Rank bound and exclusion of the index.** [LucasRank](LucasRank.lean) gives a short projective proof using just integer residues. Suppose $r\nmid\Delta$ and $n$ is the first zero modulo $r$. Then $Q$ is a unit. The slopes $U_{j+1}/U_j$ for $1\le j<n$ are distinct modulo $r$ by the determinant
   $$
        U_{i+j}U_{j+1}-U_jU_{i+j+1}=Q^j U_i .
   $$
   Thus $n\le r+1$. If $r\mid n$, this leaves $n=r$. At $r=2$ this would force $2\mid P$, impossible. For odd $r$ the slope $P/2$ is missing since it would give $U_{2j}=0\bmod r$ and $r\mid j$ by the rank law. Also $P\ne0\bmod r$ since the rank exceeds 2. The slope $(P^2-2Q)/P$ is missing too. At $j=1$ it would imply $2Q=0\bmod r$. At larger $j$ it would force the preceding slope to be $P/2$. The two missing values are distinct since $r\nmid\Delta$. This contradicts the presence of $r-1$ distinct slopes. The Lean file proves the counting and modular division steps as well.

4. **Cancellation for arbitrary support.** Let $d$ be the rank of a prime $r$ appearing in the product, so $d\mid n$. If $q\mid n$ is a prime different from $r$ and $d\mid n/q$, pair the terms in the $q$ direction. In a pair $U_j,U_{qj}$ the quotient $(n/q)/j$ is prime to $q$. Thus $d\mid qj$ implies $d\mid j$ by taking the gcd with $n/q$. Step 1 shows equal valuations whenever a term is divisible by $r$. In [LucasCube.cancel_face](LucasCube.lean) the entire product has form $b^2u$ with $r\nmid u$. This avoids taking a valuation of zero.

5. **The only possible twist.** If $r$ occurs to odd order, every prime dividing $n/d$ must therefore be $r$. Off the index this forces $d=n$ and the only contribution is at the top term. On the index it forces the prime-to-$r$ part of $n$ to divide $d\le r+1$. If $r<q$ were two candidates then $q\le r+1$, so they are 2 and 3. The first condition excludes $9\mid n$ and the second gives $n/3\le4$. At 12 both candidates actually occur in the numerical rule, which explains the hypothesis.

6. **Both directions.** A witness always avoids $n$ by Step 3 and remains odd after multiplication by any candidate. Conversely, choose a prime occurring to odd order in a nonsquare $B_n$. If it is a candidate $r$, switch to $rB_n$. A prime occurring to odd order there must differ from $r$, and uniqueness forces it off the index. Step 4 gives a witness with its exact odd multiplicity.

## 3. A direct infinite application with both root types

**Theorem (BothSigns.criterion).** Suppose $P\equiv3,\ Q\equiv2\bmod257$ and $P,Q$ are coprime. Take primes $p<q$, both $3$ or $5\bmod8$, with $q$ a nonzero square modulo 257. For every $i,j\ge1$ there is a witness at $p^i q^j$. Lean uses the equivalent input $q t^2\equiv1\bmod257$ for some $t$.

Only $q$ could be a candidate because $q>p+1$. The recurrence modulo 257 is the Mersenne recurrence. The [existing kernel table](MersennePair.lean) shows that the product of the four signed terms is nonsquare there for every odd starting factor. Taking absolute values preserves this conclusion since $16^2\equiv-1$. Multiplying by $q$ also preserves it by the supplied inverse square. Apply the dichotomy.

**Fully instantiated example (BothSigns.ray).** For all integers $k\ge0$ the pair
$$
                     (P,Q)=(3,2+771k)
$$
has a witness at every $3^a11^b$, $a,b\ge1$. Here $11\cdot50^2\equiv1\bmod257$. The discriminant is $1-3084k$, positive at zero and negative thereafter. For $k\ge1$ the rational trace $9/Q-2$ is nonintegral, excluding torsion. The proof of the witness itself requires no separate eligibility result. It uses no analytic supply theorem or Return draft.

## 4. Audit

Run `sh verify_twist.sh` here with Lean 4.24.0 and Python 3.10 or newer. The seven new files and their three existing dependencies build with warnings as errors. Printed axiom sets are contained in propext, Classical.choice and Quot.sound.

The Python cross-check strips primes shared with **all** earlier terms and the discriminant. Across 18,720 cases with $1\le |P|,|Q|\le6$, coprime, and $13\le n\le220$ up to the first zero, it agrees with the divisor product rule. The 322 squares and 108 twists include repeated-root inputs or small indices. All 16,720 eligible cases above 30 in this check have witnesses. This small sweep checks the implementation. It is not an expansion of the older census.
