# A recurrence proof of the neighboring contradiction

[The factor-of-four draft](four-complex.md) obtains a signed prime times a square if a witness is missing. The Lean argument below checks how to rule out those two signs **given the residue tests**. It uses only ordinary recurrence identities after establishing the tests. In particular, it does not need to construct a common power of the characteristic roots in a finite extension.

![At P equal to 3 and Q equal to 20, two positive contributions force V6 to be positive. Its residue modulo 11 is a nonsquare.](four-complex.svg)

## What is checked

Write $U_{i+2}=PU_{i+1}-QU_i$ and $V_{i+2}=PV_{i+1}-QV_i$, with initial pairs $(0,1)$ and $(2,P)$. Let $\Delta=P^2-4Q$. For integers $A,x$, the predicate `Tested A x` says $x\ne0$ and, at each prime $\ell$ dividing $|x|$, the prime is odd and $A$ is a nonzero square modulo $\ell$.

[FourBridge.lean](FourBridge.lean) proves `incompatible`. For $q$ prime, $P>0$ and $A\equiv5\bmod8$, assume $P$ passes this test. Then each of the following sets of hypotheses is impossible.

* $A=qy^2$, $q\mid U_j$ and both $V_j,V_{j+1}$ pass.
* $A=-qy^2$, $\Delta<0$, $Q=4D$, $q\mid U_{k+1}$ and all of $D,V_{k+1},V_k,U_k$ pass.

Here $y,D$ are integers and the indices are natural numbers. No particular formula for $j,k$ is required. Reduction modulo eight gives $q\equiv5,3\bmod8$ respectively, so two is a nonsquare in both cases. [FourTests.lean](FourTests.lean) cancels the square factor and uses quadratic reciprocity to show every prime of a tested integer has Legendre symbol $+1$ modulo $q$. [FourNeighbors.lean](FourNeighbors.lean) extends that conclusion to the absolute value of each tested integer.

In the first case $(-1/q)=1$, so tested integers have symbol one even when negative. The identity
$$
 2V_{j+1}=PV_j+\Delta U_j
$$
gives $2V_{j+1}\equiv PV_j\bmod q$. The symbols of the two sides disagree.

In the second case $(-1/q)=-1$, so a tested integer has symbol equal to its sign. Now $D>0$, whence $P$ and $Q$ have symbol one. Since $q\mid U_{k+1}$, the trace formula $V_k=2U_{k+1}-PU_k$ and one recurrence step give
$$
 V_k\equiv-PU_k,\qquad V_{k+1}\equiv-2QU_k\pmod q.
$$
Thus $V_{k+1}$ and $U_k$ have the same sign, opposite to $V_k$. This is impossible because both summands in $2V_{k+1}=PV_k+\Delta U_k$ have the sign of $V_k$.

## Scope of the reduction

The separate theorem `stride_two` verifies the transfer from $2m$ in a sampled sequence to $4m$ in the original for $Q\equiv2\bmod4$, assuming the $2m$ witness statement for coprime pairs with second coefficient congruent to four modulo eight. [FourNormalize.lean](FourNormalize.lean) also proves that changing the sign of the first recurrence coefficient preserves every strict witness. The theorem `stride_two_positive` therefore needs the sampled claim only for positive first coefficients. The transfer uses the [strict odd-valuation transfer](../../lean/FirstPrimes/Transfer.lean).

The [Lean residue calculation](cyclotomic-chain.md) now verifies the mod-eight test and neighboring residues away from $H$. It gives the remaining odd-prime tests under coprimality and a signed square class, and proves the divisibility at $q$ given the order and index relation. The signed square class, coprimality, order, sign restrictions and index relation still need to be derived from failure. The arithmetic statements also need to be connected to the contradiction here.

Run the [rebuild script](verify_four_neighbors.sh) from the sieve directory with the adjacent Lean project available.

```sh
bash verify_four_neighbors.sh | diff - four-neighbors.txt
```

See the [checks](FourChecks.lean) and [Lean output](four-neighbors.txt). The platform in the version banner can vary. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and formalization.
