# Paired traces and signs at conductor 3q

[Arithmetic hypotheses and reduction](relative-norm.md) · [Prime argument](zero-window.md) · [Pair audit](audit-composite-pairs.py) · [Output](audit-composite-pairs.txt)

**Paper proof with finite checks.** Under the hypotheses of [§1](relative-norm.md#1-general-criterion) for $3q$ before choosing a quartet test, let $f\ge9$. The first terminal vectors on admissible paired quartets span at least $r-1$ dimensions at each center. There is a sign test entirely in the smaller field, independent of the dyadic norm operator $H$. It works at all five centers for $q=1601,1889$, where $H=0$. With the [prime certificates](zero-window.md) this gives the odd-multiplicity rule for every admissible pair at
$$
                2^a3^b q^c,\qquad a,b\ge0,\quad c\ge1,
                \quad q\in\{1601,1889\}.
$$
The sign test is sufficient. Its universal success remains open.

## Paired terminal vectors

Use $K=\mathbb Q(\zeta_{3q})^+$ and $F=\mathbb Q(\xi)^+$ with $\xi$ of order $q$. Write $u_i=\tau\xi^i+\tau^{-1}\xi^{-i}$, with $\tau$ of order three, and $v_i=\xi^i+\xi^{-i}$. The involution of $K/F$ sends $i$ to $-i$. Each dyadic place of $F$ has one extension, of relative degree two. Doubling sends $i$ to $-2i$. Use the labels
$$
                  1,-2,j,-2j,\qquad j\notin\pm\{1,2,2^{-1}\}
$$
in $\mathbb F_q^\times$. These are distinct even modulo antipodes, as required for the valuation argument. They are two doubling pairs, as required for the initial aligned product.

Let $x_i$ be the reduced roots $u_i$ at infinity or $1/(u_i-c)$ at the four finite centers. Their relative traces $z_i=x_i+x_{-i}$ are
$$
 v_i,\quad y_i,\quad y_i+y_i^2,\qquad y_i=1/(1+v_i)
$$
at infinity, odd centers and even centers respectively. This follows from $u_i+u_{-i}=v_i$ and $u_i u_{-i}=(1+v_i)^2$ modulo two. Let $M_j$ be the component trace of $(x_1+x_1^2)(x_j+x_j^2)$ in $K$. Transitivity gives
$$
 M_j+M_{-j}=\operatorname{Tr}_{F,\mathrm{comp}}
                   ((z_1+z_1^2)(z_j+z_j^2)).
$$
The right side has rank at least $r-1$ over valid labels at infinity and the odd centers by the [prime paired theorem](zero-window.md#how-many-independent-terminal-vectors-survive).

For even centers it equals the component trace of $(y_1+y_1^4)(y_j+y_j^4)$. Put $B=\mathcal O_F/2$. The $y_j$ span $B$. Indeed their differences span $(1+\sigma_3)B$ by [the span calculation](terminal-trace.md#the-span-bound), which is the total-trace kernel since $3$ generates the real Galois group. The total trace of $y_1$ is one by [the odd-center calculation](recursive-norm.md#shallow-inputs-and-trace-one). By Frobenius invariance the pairing is the component trace of $(y_1^4+y_1^{1/4})y_j$. The coefficient is nonzero in every component since $y_1$ has degree $f>4$ there. Thus the unrestricted vectors span all $r$ dimensions. The label 1 contributes zero, and 2 and its inverse have equal vectors by simultaneous Frobenius and symmetry. Removing them loses at most one dimension. Downstairs labels are taken up to sign, so both upstairs lifts of each remaining label are valid. This proves the bound at every center.

## A sufficient sign test downstairs

Use $R,T$ of the [split cubic](zero-window.md#1-setup) on this quartet. Let $J$ be the real embeddings of $F$ where **both** extensions to $K$ have $R,T>0$. Set $D_R=L_F(N_{K/F}R)$ and similarly $D_T$. With $\mathcal S_F$ the digit-to-sign map in $F$, require rank $2r-2$ on masks $s,t$ for
$$
 (s,t)\longmapsto\mathcal S_F(s(D_R+D_T)+tD_R)|_J .
$$
The first Kummer coordinate of every global point has norm positive on $J$, since it is positive on both extensions. Its norm has even valuations. The digit of the norm is the relative trace of the digit by additivity and equivariance, and the masks are constant over each relative fiber. Thus this observation kills global points and formal points and gives exactly the displayed columns on local torsion. It detects all torsion tuples modulo diagonal by the rank test.

For global division use [the composite argument](relative-norm.md#4-divisibility-on-usable-quartets). We must check the least cubic root changes without assuming norm-operator rank. Since $r>1$, $J$ is nonempty, so zero is least somewhere. If it were always least, $R,T$ would be totally positive, and both norms would be totally positive. In $F$ full digit rank and reciprocity make the unit signature map invertible (its Gram matrix on a digit basis is the perfect trace pairing). Odd ordinary class number reduces every even-valuation class to a unit. Thus $D_R=D_T=0$, contradicting the rank test. The changing least root forces global division for formal points, since their three Kummer coordinates have constant signs and product square. Now [the sign induction](ZeroSign.lean) applies whenever $M_j\ne0$. The starting and shallow arguments are exactly [§3](relative-norm.md#3-starting-on-the-orbit), and [power descent](PowerDescent.lean) gives arbitrary positive powers of both odd factors.

## Audit

The code uses $j=4$ successfully throughout. It checks the two orders, a basis of unit digits in $F$ from $1+v_i$, and signature rank $q-2$ in $K$ from conjugates of one sine unit and $-1$. It uses the relative edge identity
$$
 N(u_i-u_k)=(v_{i-k}-2)(1+v_{i+k}).
$$
The first factor has digit 1 and cancels between the two edges. At finite centers each denominator contributes $N(u_i-c)=v_i^2+c v_i+c^2-3$. This is a square for $c=\pm2$, and $(v_i-c)(v_i+2c)$ for $c=\pm1$. The latter digit after discarding a constant 1 is $y_i$ at $-1$ and $y_i+y_i^2$ at $1$. Terminal vectors are checked directly upstairs via relative pair traces as in [the earlier audit](relative-norm.md#7-direct-certificates-and-controls). The real comparison uses the folded exponents $q+3ki$ modulo $3q$ at $k$ and $-k$, accounting for poles before comparing reciprocals.

Run `python3 audit-composite-pairs.py` with assertions enabled. The observation ranks are six in all ten cases. The printed terminal words use the four orbit sums starting at $1,3,9,27$ in the trace basis downstairs. These are paper and Python checks, without a Lean formalization of the relative descent.
