# Independent replay of the two-orbit arithmetic

Run `python3 -B audit-orbit-descent.py` with standard Python 3. A list of primes selects a subset. The script uses the five triples $(p,h,k)$ of [the orbit calculation](orbit-descent.py). It does not import that program. All checks are exact. Sampling only chooses candidate generators. Full rank is required, and after reaching it six additional generators must give the same interpolation.

## What was checked

* The residue algebra uses the power basis in $X=\eta_1$ of degree $d=(p-1)/2$ with modulus $1+\sum_{j=1}^d C_j(X)$, $C_0=0$, $C_1=X$, $C_{j+1}=XC_j+C_{j-1}$ in characteristic two. Powers of Frobenius are permutations in the $\eta$ basis. Every $\eta_i$ for $1\le i\le d$ has odd trace, so parity of the weight in that basis computes the trace of any element. This checks the [remaining $Q\equiv2\bmod4$ case](trace-screen.md) by actual division by $1+\eta_1$ followed by all $d+1$ prefix tests. For prefix step $t$, the bit for $i$ changes by the sign at $ti^{-1}$.
* For $Q\not\equiv2\bmod4$, the transfer from projected binary digits to real signs uses the trace differences $\eta_i-\eta_j$ for reference $j=2$, checked also against every difference with reference $j=3$. The matrix has the full projected dimension $d-d/h$.
* As an independent check on the input digits, lift all branch values modulo four by cyclic convolution, subtracting the constant coefficient by the cyclotomic relation. Use one Newton step for reciprocal branches. This gives $\delta(a)=(a^2-\sigma_2a)/2\bmod2$ directly, including $\delta(\sum a_i)$ for the second test. For each triple and center, the script also constructs the first accepted sample in the full ring modulo four and checks every normalized branch digit there.
* For unrestricted residue $x$ let $u_i=x+a_i$, $w_i=\prod_{j\ne i}u_j$. The script requires both $f=\prod u_i$ and $f'=\sum w_i$ to be units. It computes $z=\sqrt f/f'$ directly. Clearing $f^2$ in $\sum L_i=0$ gives
$$
 D_i=\delta(a_i)+a_i u_i,\qquad
 D_x=\frac{\sum_i w_i^2D_i}{(f')^2},\qquad
 L_i=\frac{w_i^2(D_i+D_x)}{f^2}.
$$
For every triple the script traces these samples to $H$-invariants, including at 163 and 491. It interpolates on the augmented vector $(1,z,xz,\ldots,x^{h-2}z)$ after taking the trace. Full affine rank is $1+(h-1)d/h$. This recovers both the shift at tangent zero and the map on differences. The projected outputs on each of the two orbits determine all the other components by equivariance.
* It tests every Artin–Schreier kernel choice, allowing a product of fields at two. With $e$ the componentwise inverse of $S=\sum a_i$ on its support, zero elsewhere, the last-coordinate digit at $e$ must equal the constant shift on that support. Where $S=0$ the first shallow tangent uses 1, and the shift choices supply the remaining ambiguity. In particular this does not divide by a global nonunit. The deep test uses last coordinate 1. If that test passes, the second test requires $S=1$ and uses final two coordinates $(1,\sqrt{\delta(\sum a_i)})$.
* For each resulting digit the script counts **all** failures of equal signs on consecutive sorted pairs at all real embeddings, divided by the orbit size $h$. Hence a positive count rules out the tested pattern. The reported shallow counts include every shift. `AS` means the Artin–Schreier equation has no solution. `-` means no shallow test was requested.

This is an audit of the finite implications on the supplied tangent and Kummer formulas. It does not establish the geometric interpretation of those formulas, the global divisibility argument or the necessity of the particular second test.

## Results

The center order is unchanged traces, then reciprocals with $c=1,-1,2,-2$ respectively. A star means that the first deep test gave **zero** mismatches and the number shown is from the second test. The shallow column gives the minimum over all shift choices at each of the first three centers. The rank column is the dimension on differences, excluding the affine coordinate.

| $(p,h,k)$ | Rank | Deep mismatches | Minimum shallow mismatches | Prefixes excluded |
|---|---:|---|---|---:|
| $(163,3,8)$ | 54 | 42, 34, 50, 40, 40 | 44, 44, 36 | 82 |
| $(491,5,12)$ | 196 | 122, 106, 104, 126, 126 | 126, 120, 110 | 246 |
| $(277,23,2)$ | 132 | 88, 64, 64, 64\*, 64\* | 64, 64, 64 | 139 |
| $(349,29,8)$ | 168 | 76, 88, 88, 68\*, 68\* | 72, 88, 88 | 175 |
| $(397,11,27)$ | 180 | 100, 106, 90, 90, 90 | AS, AS, AS | 199 |

The distinction at $277,349$ matters. The arithmetic at centers $\pm2$ on these two rows only supplies a contradiction if the second tangent is justified. The zero-support case also occurs in practice, for instance at $277$ with $c=\pm1$.
