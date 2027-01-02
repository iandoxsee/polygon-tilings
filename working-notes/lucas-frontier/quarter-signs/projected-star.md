# An orbit test when the full ordinary class group is unavailable

[Sign graph](sign-graph.md) · [Split orbits](split-orbit.md) · [Computation](audit-projected-star.py) · [Output](audit-projected-star.txt)

The following paper argument moves the joint test to pairs of odd orbits. It can work even with nontrivial ordinary 2-class group. It uses projected class information and a different curve. It does not prove that formal points on the original elliptic curve have global halves.

## 1. A rank formula independent of signs

Use the [split-orbit notation](split-orbit.md#1-test-for-one-pair-of-cosets) at any of the five centers, with $D=\langle2\rangle$, $f=|D|$, $r=[G:D]$ and an odd subgroup $H$ of order $h>1$. Let $B=\mathcal O_K/2$, $M=K^H$, $b=[G:HD]$, $e=|H\cap D|$ and $n=f/e$. Write $x_i$ for the reduced roots and $A_k=\sum_{i\in kH}x_i\in B^H$. Fix the first orbit $H$. Each candidate $kH\ne H$ gives a second orbit and a curve of genus $h-1$.

For a chosen collection of candidates assume the initial square ratios and projected global division of [the earlier proof](orbit-descent.md#2-retain-just-the-necessary-square-classes). For example one may take $H<J$ of odd orders and all $k\in J\setminus H$ if the circular digits span the $e_J$-projection. This removes the invariant component of the class obstruction. There is no assumption that the ordinary class number of $K$ is odd or that its missing signatures have a specified period.

Accept a candidate if the sign test of [Split orbits §2](split-orbit.md#2-a-matrix-for-all-choices-of-halves) has rank $2r-b-1$, sufficient for the entire iteration. The shallow trace test when applicable must be supplied separately. It suffices to do this for any one candidate with initial square ratios, even if its sign test fails.

Define $Z_k=1+A_1+A_k$. All accepted edges in a deep failure must satisfy
$$
 \Psi(Z_k)=0,\qquad
 \Psi(z)=\left(\operatorname{tr}_{B/\mathbb F_2}^{\rm comp}
                      ((x_i+x_1)z)\right)_{i\in H},\qquad z\in B^H.
$$
Indeed each entry is a necessary last trace on the two-orbit curve, using only pairs in the first orbit. The trace here is separate at every dyadic place of $K$. Let $V$ be the span of the accepted $Z_k$.

**Rank theorem.** At each dyadic place $v$ of $M$ choose a place $w$ of $K$ above it and put
$$
 y_i=\operatorname{Tr}_{k_w/k_v}((x_i)_w),\qquad
 \ell_v=\dim_{\mathbb F_2}\langle y_i+y_1:i\in H\rangle.
$$
Then the rank of $\Psi$ is $\sum_v\ell_v$. In particular
$$
 \operatorname{codim}_{B^H} V < \sum_v\ell_v
$$
forces one accepted curve with a nonzero terminal trace. It even suffices that the projection of $V$ at **one** $v$ have dimension greater than $n-\ell_v$.

Indeed at $w$ the tests are trace pairings with $y_i+y_1$ on $k_v$. The other places over $v$ permute all the labels in $H$, so only the base point of the differences changes. Their span is unchanged. Perfectness of the finite-field trace and independent inputs on the $b$ factors prove the formula.

If $H\cap D=1$, the $h$ elements $y_i$ are distinct since the original roots remain distinct and the relative trace is the identity. Thus $2^{\ell_v}\ge h$ at every place. In particular the right side is at least $b\lceil\log_2 h\rceil$. For $h=3$ it is exactly $2b$.

**Restricted candidate set.** Put $U=\langle Z_k:\text{all candidates}\rangle$. If $q=\dim\Psi(U)$, the accepted terminal rank is at least
$$
                    q-(\dim U-\dim V).
$$
This follows by extending a basis. It tolerates arbitrary missing edges of total rank cost less than $q$. The calculation of $q$ can precede all sign tests. This version is useful when the projected class certificate restricts the second orbit to a small subgroup.

## 2. Dimension estimates with all second orbits

Suppose the initial conditions allow all second orbits and $H\cap D=1$. Put $m$ equal to the number of rejected second orbits. At infinity the vectors $A_k$ on $G/H$ are a basis of $B^H$, by the normal trace basis. Their differences thus span a hyperplane. At a finite center let $L$ be the circular digit span, $\delta_H=\operatorname{codim}_{B^H} (\sum_{u\in H}u)L$ and $a=2,3$ for even and odd centers respectively. Then all $A_k+A_l$ span $(1+\sigma_a)(\sum_{u\in H}u)L$ by applying the orbit sum to the [root differences](terminal-trace.md#the-span-bound). Their codimension is at most $[G:H\langle a\rangle]+\delta_H$, since the fixed space on $B^H$ has dimension $[G:H\langle a\rangle]$.

Temporarily include $Z_1=1$ to recover every difference. Deleting this artificial vector and the $m$ rejected ones costs at most $1+m$ dimensions. Hence sufficient bounds are
$$
\begin{array}{ll}
m+2<b\lceil\log_2 h\rceil & (\infty),\\
m+1+[G:H\langle a\rangle]+\delta_H<b\lceil\log_2 h\rceil & (\text{finite}).
\end{array}
$$
No claim is made that the accepted set always meets these thresholds.

## 3. A genus-two replacement at 397

The [earlier application](orbit-descent.md#1-result-and-scope) used genus ten at 397. Take $h=3$ and $|J|=33$ instead. The projected digit test holds on $J$ and on $H$, with $f=22$, $r=9$, $b=3$. At each center the ten second orbits in $J/H$ other than $H$ give ten independent $Z_k$ and terminal rank six. Thus any five sign successes suffice independently of which five. All ten pass. For infinity and both odd centers the shallow obstruction already appears within the first orbit. This yields the same proposed Lucas conclusion via genus two, with the separate $Q\equiv2\bmod4$ row and sampling as in the earlier proof.

The [Python check](audit-projected-star.py) adapts the existing split-orbit arithmetic and uses SymPy. Its columns are $p,h$, center, candidate count, accepted count, $\dim U,\dim V,\dim\Psi(U),\dim\Psi(V)$. It also tests 127 as a comparison. The number field, geometric and numerical applications are outside Lean.
