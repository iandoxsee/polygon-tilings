# Recovery for every real-root square above 30

[Previous threshold](blocks31.md) · [Norm inequality](Real32.lean) · [Box reduction](RealTail32.lean) · [Exact residual calculation](real32.py)

**Result.** For every admissible real-root pair and every $n>30$,
$$
  T=m^2 \quad\Longrightarrow\quad m>8B^2,
  \qquad B=\max(P^2/4,|Q|).
$$
Thus the residue of $P^2/Q\bmod m$ in any hypothetical failure identifies the ratio uniquely among pairs of height at most $B$, by [half_unique](HalfDepth29.lean). This eliminates the small-modulus branch for all real-root squares. It leaves open whether a uniquely reconstructed pair can pass its square lift. The proof does not need a splitting condition or ABC.

In fact $T>64B^4$ holds except for precisely the three rows below, all nonsquares. Here $T$ is the full primitive part and the sign of $P$ has no effect.

| $n$ | $\lvert P\rvert$ | $Q$ | $T$ |
|---:|---:|---:|---:|
| 42 | 1 | −9 | 275773 |
| 42 | 1 | −2 | 337 |
| 42 | 5 | 6 | 92233 |

## A product inequality

Put $\Delta=P^2-4Q>0$, $d=\varphi(n)/2$, $D=|Q|$, and
$$
 A=\begin{cases}
 \Delta & Q>0,\\
 P^2 & Q<0.
 \end{cases}
 \qquad Y=A+D.
$$
Then $Y\ge2$ and $B\le Y$. Let $x$ be the sign of $Q$. Over **all** primitive $n$th roots $\zeta$, let $c_\zeta=|x-\zeta|^2$. Their product equals $|\Phi_n(x)|^2\ge1$ since the cyclotomic polynomial takes a nonzero integer value there. Each trace factor is
$$
 P^2-(2+2\operatorname{Re}\zeta)Q=A+D c_\zeta.
$$
Multiplying gives $L^2$, where $L$ is the magnitude of the last cyclotomic layer. The square comes from counting conjugate pairs twice.

Apply weighted arithmetic-geometric means to $1,c_\zeta$ with weights $A/Y,D/Y$. The resulting lower bound is
$$
 L^2=\prod_\zeta(A+D c_\zeta)
 \ge Y^{\varphi(n)}\left(\prod_\zeta c_\zeta\right)^{D/Y}
 \ge Y^{\varphi(n)} .
$$
[Real32.real_layer](Real32.lean) proves this directly for the existing integer last layer. In particular no choice of argument or real logarithm is needed.

## One finite calculation

Suppose $T\le64 B^4$. Since $L=\gcd(n,L)T\le nT$ we have
$$
 Y^d \le 64n B^4,\qquad 2^{d-4}\le Y^{d-4}\le64n.
$$
For $n\ge256$, the [totient inequality](Slope28.lean) gives $n^5\le128(2d)^6=8192d^6$. Hence $d\ge20$ and $n\le d^2$. But $2^{d-4}>64d^2$ from $d=20$ onward by induction. Thus $n<256$. Since [the degree is at least six](PhiTwelve.lean), $Y^2\le64n<128^2$. [Real32.tiny](RealTail32.lean) proves the full reduction to $n<256$ and $Y<128$.

It remains to check only $1\le |P|\le22$ and $1\le |Q|\le127$ since $P^2\le4Y$. The sign symmetry follows from $U_j(-P,Q)=(-1)^{j-1}U_j(P,Q)$ for positive $j$. The [standard-library calculation](real32.py) scans this whole rectangle across all $31\le n<256$. The program uses only integer arithmetic. It discards nonadmissible pairs and entries already settled by the inequalities above. For the remaining 207 normalized cases it computes
$$
 L=|U_n|/\operatorname{lcm}_{p\mid n,\ p\ {\rm prime}} |U_{n/p}|,\qquad
 T=L/\gcd(n,L),
$$
checks divisibility and $L\ge Y^d$ again, and verifies the exact list of exceptions and their nonsquareness. The three-row classification uses this independent enumeration. The implication from squareness to unique recovery is now also proved end to end in Lean without relying on Python.

## Full formal implication

[Small32.degreeTest](Small32.lean) checks the degree cutoffs by kernel reduction. A possible small value must have $n\le120$. If $Y\ge8$ then it further requires $n=36$ or $42$, hence $Y\le51$. In the first box $Y\le7$ implies $|P|\le5$ and $|Q|\le7$, and the second has $|P|\le14$ and $|Q|\le51$. [Cases32](Cases32.lean) checks both signs of both coefficients in those boxes, with the exact integer last-layer definition. Its decisions use kernel reduction. [AllReal32.everyReal and recoverEveryReal](AllReal32.lean) connect those certificates to every admissible pair, the norm inequality and the determinant. They establish that any actual square at a real-root pair above 30 must have $T>64B^4$ and give the stated recovery implication. There is no hypothesis supplying a height bound or table from outside Lean.

## Independent audit of the preceding reductions

* **Separation.** In [the quadratic partition](blocks31.md), the odd-$n$ grid includes even $j$. The characters used there have odd conductors dividing $n$, so all such evaluations are units. The parity multiplier changes by precisely the sign of the image of $\sqrt Q$ when a multiple of $n$ is added. At even $n$ every permitted $j$ is odd and $j+n\equiv j(1+n)\pmod{2n}$. The kernel character has the required flip. Using the square of the block product correctly handles the possible negative sign of its Galois image. Taking a common prime above $p$ is essential for comparing distinct blocks. Only primitive support is separated by the argument.
* **Real bounds.** The previous $90$ cutoff holds, with $h^{20}/(h-1/2)^8>64\cdot90$ at $h=(1+\sqrt5)/2$. In the split estimate, $N/f$ is odd even when $N=2n$ since $f\mid2n$ but $f\nmid n$ then forces the full two-part of $N$. The constants bounding the loss are $1+(5/2)\sqrt{2/3}<3.05$ and $1+5/\sqrt3<3.90$. This checks the use of 2048 under the split condition. The new proof above concerns a single reconstruction.
* **Nonreal bounds.** When unsmoothing, an index at circular distance $j$ from the nearest point has angular distance at least $(j-1/2)\pi/n$. At most two terms pay the loss $2/j$ at each distance. The linear forms estimate is only needed at the nearest point. The four-block claim at $10^{10}$ therefore guarantees three distinct primes. No claim on their exponent parity follows.
* **Angular separation.** In [the two-multiplier argument](geometry31.md), the two retained cuts must have the same coefficient row and the same correction prime or both have no correction. The trace at the correction need not be identical because each local sign is unchanged by the chosen difference. When the reduced order is one, the two Jacobi symbols cancel each other. Primes where the second basis vector has zero first coordinate are handled by the first coefficient since the first coordinates have gcd one. Each remaining sieved prime is at least five. The phase window after translation has width bounded above by $1/5+16/100<1/2$, preserving the sign at every label except the first. The unrepresented last cut costs one per row.
* **Counting.** In the collision bound, normalization and coprimality rule out a zero determinant. For fixed positive $P_1,P_2$ and $h=\gcd(P_1,P_2)$ the allowable determinant spacing is $h^2$ and the solution step is $(P_1^2,P_2^2)/h^2$. Thus the factor $h^2$ cancels in the pair count. The resulting bound controls an occupancy average. It does not control a fixed coefficient ratio at all indices.
