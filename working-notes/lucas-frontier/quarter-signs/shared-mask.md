# One real pair per curve at 307

[Common branch variable](closed-orbit.md#5-a-global-restriction-on-branches-shared-by-different-curves) · [Independent script](audit-shared-mask.py) · [Output](audit-shared-mask.txt) · [Lean](SharedMask.lean) · [Lean report](shared-mask-lean.txt)

**Paper application.** A single adjacent pair at the identity real embedding, on each of three curves, suffices for the common branch argument at $p=307$. Individually each of these observations leaves a free branch bit. At one shallow center even every two of them are consistent but all three are incompatible. This is a reduction in the number of real observations needed. The full separate tests have no branch-rank deficiency on these curves, as checked by a separate control in the script.

## The certificate

Keep the notation and hypotheses of [the closed formulas](closed-orbit.md). Here $G$ has order 153, $D_2=\langle2\rangle$ order 51, $H=\{1,17,18\}\subset D_2$, $M=K^H$, $J=G$, $U=J/H$. The checker verifies full digit rank on $-1$ and $(\eta_j-\eta_1)/(2-\eta_1)$, $2\le j\le153$, giving the starting square ratios at failure and global halving of points with zero projected digits. At two there are three places of $M$ and no rational local 2-torsion. Each of $11,21,23$ generates $U$ and cycles the three places.

Use the common $z_0$ of §5. At deep inputs write $z_0=w$. At depth two write $z_0=z_*+w$, where $z_*$ is the particular solution of $A(z_*)=s+\sum_{k\in U}k(s)$ returned by elimination in the script. In both cases $w$ is idempotent. Its three binary coordinates below use the basis $\sum_{d\in D_2}\eta_{id}$ for $i=1,5,7$ in that order. Adding 111 has no effect. These are independent by the cyclotomic basis and sum to one.

On the curve for $k$, write $R_k$ for the single sign mismatch between its two smallest real roots evaluated by equation (2) of the closed formulas. Write $C_k(u)$ for the solution of (1) for the tangent $ue$. Define
$$
 L_k(w)=R_k(0,(1+k)w),\qquad
 d_k=R_k(C_k(1)).
$$
For the finite shallow centers $c=\pm1$, $S$ is a unit on these curves. Set $q_k=R_k(C_k((1+k)z_*/S))$. The shallow necessary condition is $L_k(w)=q_k$. Indeed changing the solution by $w$ changes the local point by the selected copies of $D$ up to sign modulo the second neighborhood. The formula for the half of $D$ gives exactly $L_k(w)$. At infinity the shallow case already contradicts the unequal absolute traces of $\eta_1,\eta_{11}$.

All tuples in the table are ordered by $k=11,21,23$.

| Center | Coefficient rows of $L_k$ | Deep final mismatches $d_k$ | Shallow offsets $q_k$ |
|---|---|---|---|
| $\infty$ | 110, 110, 011 | 100 | trace |
| $1$ | 101, 011, 110 | 101 | 010 |
| $-1$ | 110, 110, 101 | 101 | 100 |
| $2,-2$ | 011, 110, 011 | 001 | unused |

At depth two the rows for $1$ sum to zero but their offsets sum to one. At $-1$ the first two coincide with contrary offsets. For deep inputs the homogeneous system has exactly the constants as kernel in every row. Thus all $z_k=(1+k)w$ vanish. Repeated halving is now forced by local uniqueness, and the nonzero $d_k$ in each row contradict the required real pair at the final step. Each single observation has a nonzero row and a two-dimensional kernel, including a nonconstant mask. Since $k$ cycles all places, a nonconstant mask yields a nonzero reversal even after the single-symmetry normalization.

Together with the [one-unit test](trace-screen.md) for $Q\equiv2\pmod4$ at multipliers $26,64,76$, this gives an alternative derivation of the base assertion at 307 and 614 for every admissible pair. The reduction uses the earlier unformalized arithmetic arguments. Run `python3 -B audit-shared-mask.py` with assertions enabled. The checker uses only standard Python, represents residue elements by primitive powers and solves the global sign map using the trace-difference units. At both shallow centers it also checks the [marked-half formula](shared-halves.md) on the offset and every basis direction. Indeed the residue $b=z_*+A^{-1}(e_H a_1)$, taking the inverse on $e_H B$, satisfies $\sum_{i\in H} i(b)=z_*$ and $A(b)=a_1+\sum_{i\in G}a_i$. Applying the marked formula to $i(b+w)$ gives the same scalar equations. A common sign can normalize the total sum without affecting this comparison. [Lean](SharedMask.lean) checks the resulting binary implications and the separate multiplier screen after `TraceScreen.olean`. It does not compute the field or verify the Jacobian argument.

## When can shallow sharing matter?

For any odd squarefree conductor $N$ write $D_2=\langle2\rangle$ in $G$. Assume initial square ratios throughout the odd subgroup $J$ and some $j\in J\setminus D_2$. Thus the shared action moves dyadic places. At depth two these ratios require $\mathcal T(a_i)=\mathcal T(a_1)$ for all $i\in J$, where $\mathcal T=\sum_{d\in D_2}d$ is the componentwise trace. At infinity this is impossible by normality of the traces $\eta_i$.

For $c=\pm1$, assume $3\nmid N$ and full projected rank for the [circular seed](composite-orbit.md#1-a-rank-criterion-with-an-exact-converse) of $J$. The trace equality then holds **exactly when $3\in D_2$**. Indeed in characteristic two, writing $r_i=1/(1+\zeta^i)$ gives $a_i=r_i+r_{3i}$. Project by $e_J$. The seed $v=e_J r_1$ uses the unique odd lift of $J$ and is real because inversion adds 1 to $r_1$. Its translates span $e_J B$ by assumption. Since $B$ is a regular binary $G$-module, the map $e_J\mathbb F_2[G]\to e_J B$ sending $x$ to $xv$ is an isomorphism by equal dimensions. Trace equality gives
$$
 (1+j)(1+[3])\mathcal T v=0.
$$
The operator belongs to $e_J\mathbb F_2[G]$ since $j\in J$. Thus it vanishes in the group ring, which says $(1+\bar j)(1+\overline{[3]})=0$ in $\mathbb F_2[G/D_2]$. Translation by the nonidentity odd-order $\bar j$ cannot preserve a two-element set, forcing $3\in D_2$. Conversely if $3=\pm2^l\bmod N$, the trace of $r_i+r_{3i}$ is independent of $i$ by telescoping, using $r_{-i}=1+r_i$. At 307 we have $2^{42}=-3\bmod307$. Hence the finite shallow equations there survive the entire initial trace test.
