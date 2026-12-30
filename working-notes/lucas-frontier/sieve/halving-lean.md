# Integral halving at arbitrary depth

These Lean files verify the algebraic descent and the synchronization step of [the binary criterion](half.md). They also give a direct way to iterate without the formal doubling series.

## The scaling trick

Work in a domain $R$ integral at the dyadic places, with surjective reduction $\rho:R\to B$ of kernel $2R$. Assume $2\ne0$ in $R$ and $B$ a reduced ring of characteristic two. Write $r,t$ for the nonzero roots on the cubic. At depth $n+1$ multiply the abscissa by $4^{n+1}$ to obtain $X$ with $\rho X$ a unit. The new equation says

$$X(X-4^{n+1}r)(X-4^{n+1}t)\text{ is a square.}$$

The three factors are congruent modulo four, hence all square modulo four. Indeed, multiply a square root of the product by any lift of the inverse of $X$ modulo two. Its square is $X$ modulo four. The global Kummer criterion is needed here to conclude that all three factors have square roots $U,V,Z$ in $R$.

At depth at least two, $i=\rho((U-V)/2)/\rho U$ and $j=\rho((U-Z)/2)/\rho U$ satisfy $i^2=i$ and $j^2=j$. The obstruction on the corresponding half, together with the column rank test, forces **each choice to be constant across the places**. Thus changing the signs of $V,Z$ globally makes $V\equiv Z\equiv U\pmod4$. Set

$$P=(U+V)/2,\qquad Q=(U+Z)/2,\qquad C=(V+Z)/2.$$

Here $P,Q$ are temporary names for the two sums. The new abscissa $X'=PQ$ satisfies

$$X'-4^n r=PC,\qquad X'-4^n t=QC,\qquad \rho X'=\rho X.$$

The product of the three new coordinates is $(PQC)^2$. This reduces the depth by one while preserving the leading residue. For example, at depth two take $r=-3,t=-5,X=1$, with roots $1,-7,9$. Then $P=-3,Q=5,C=1$ and the new coordinates are $-15,-3,5$. At depth one the two Artin–Schreier equations have right sides $\rho r/\rho X,\rho t/\rho X$. The final binary rejection test applies unchanged.

## What is checked

* [BinarySync](BinarySync.lean) verifies additivity of the digit pair after substituting the Artin–Schreier equations, synchronization of the sign and torsion masks, and the shallow test for all roots given one rejection certificate.
* [SyncRank](SyncRank.lean) proves that vanishing on the three constant columns and the image size $|F|^3/8$ force precisely the constant kernel, where $F=\ker(x\mapsto x-x^2)$. This is the rank $3(g-1)$ test for $|F|=2^g$.
* [IntegralHalving](IntegralHalving.lean) proves the residue equations, sign adjustment and scaled step. [UniformDescent](UniformDescent.lean) iterates for every natural depth. Its main theorem is `uniform_of_rank`.
* [HalvingChecks](HalvingChecks.lean) also verifies the chord-and-tangent polynomial identity, including multiplicity at the proposed half, and the integer example above.

The main theorem has **two explicit arithmetic inputs** in `Arithmetic`. The first lifts square classes at the scaled point from squares modulo four to actual squares. The second asserts that every corresponding choice of roots has zero obstruction. These require the global and local arguments in the draft. The formalization does not supply number-field data, evaluate ranks for concrete conductors, or derive the first scaled point from the approximation near a center. The mixed-depth and shallow residue criteria are proved separately from the uniform iteration.

Run `bash verify_halving.sh` with the repository Lean 4.24.0 and mathlib environment in `../../lean`. With the compiled mathlib already on `LEAN_PATH` and matching Lean on `PATH`, use `LUCAS_PREBUILT=1 bash verify_halving.sh`. The [recorded output](halving-lean.txt) includes axiom reports and the precise hypotheses. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and Lean verification.
