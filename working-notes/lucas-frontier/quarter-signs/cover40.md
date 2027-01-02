# A degree-30 estimate that accounts for fourth powers

**Research draft.** This is a proposed application of [OpenAI, EMW, Theorem 3.5](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf). The degree-30 cover and its gain of about 0.324 are already described in [Pham's work](https://github.com/robertkohahimn/cyclotomic-hexagonal-kummer). The application here allows a variable cyclotomic twist of the Lucas ratio, handles lack of rotation and separates exact doubles from higher even powers. See [the earlier draft](spectral39.md) for notation. The proof below uses the correct parentheses in EMW (3.6), page 16, with $R$ multiplying **all** terms on the right.

## Statement

Let $a=\alpha/\beta$, $D=P^2-4Q$, $h=\log\max(|\alpha|,|\beta|)$ for the admissible Lucas pair. Take **any squarefree** $m\mid n$, $k=n/m$, $X=a^k/\zeta_m$ with $\zeta_m$ primitive. Put $K=\mathbb Q(\zeta_{30})$, $F=K^+$, $B_0=K(a,\zeta_m)$. If $X$ lacks a thirtieth root in $B_0$, take $d=1$. Otherwise choose $d\in\{3,5,15\}$. Assume $k\ge30d$.

Retain the roots $y^d=X$ lacking a thirtieth root in $B_0$. We retain the unique branch for $d=1$, and at least $d-1$ branches otherwise. For each retained branch let $u=h(y)=kh/d$. Write $C_y$ for the total weighted log valuation of $y-1$ at places over $p\nmid30mQD$ where the multiplicity is at least two. Use normalized weights $n_v=[E_v:\mathbb Q_p]/[E:\mathbb Q]$ and $\nu_v(p)=\log p$. Define $T_y$ analogously with multiplicity at least four. Then the proposed inequality is
$$
 C_y+0.249T_y \le 0.6761u+20.3\log m+10.15h+K_d,
 \qquad (K_1,K_3,K_5,K_{15})=(110,143,159,192).
$$

For $d=15$ this leaves more than $0.302 kh$ before other costs, versus $kh/6$ in the degree-12 draft. If all primitive valuations are even, a valuation that is not exactly two contributes the fourth-power bonus. No extra charge is justified when every primitive valuation is exactly two. This is a limitation of this estimate.

## Rotation and fields

The intersection of $\mathbb Q(\zeta_{30d})$ with $\mathbb Q(\zeta_{\operatorname{lcm}(30,m)})$ is $K$, since $m$ is squarefree. Adjoining the quadratic or rational $a$ increases the intersection degree by at most two. The group $\mu_{30d}\cap B_0$ contains $\mu_{30}$ and has order $s$ with $\varphi(s)\le16$, so $s\mid60$. If $d>1$ all the $y$ are in $B_0$ since $d\mid30$. The quotient of two discarded thirtieth roots belongs to $\mu_{30d}\cap B_0$. Its thirtieth power has order dividing both two and the odd integer $d$, hence the labels agree.

In particular $5\mid m$ forces $d=1$. An automorphism of $B_0$ fixing $a$ moves $\zeta_5$ since $[\mathbb Q(a):\mathbb Q]\le2$. For a putative thirtieth root, the quotient by its image has thirtieth power of order divisible by five. This forces $\mu_{25}\subset B_0$, impossible by the same intersection calculation with $d=5$. Likewise $3\mid m$ forces $d=1$ if $\mathbb Q(a)\ne\mathbb Q(\sqrt{-3})$.

Take $r=30d$, $E=\mathbb Q(\zeta_{rm},a^{1/r})$ containing each $z$ with $z^{30}=y$. The field is totally imaginary and Galois, of degree $e\le2r\varphi(r)m$. For retained $y$, an automorphism over $B_0$ rotates $z$ by a nonidentity thirtieth root of unity. In the coordinates given by
$$
 P_0=\begin{pmatrix}1&\zeta_{30}\\1&\zeta_{30}^{-1}\end{pmatrix},
 \qquad \lambda=(z,1)P_0,
$$
the conjugate directions over $F$ therefore have rank two. The determinant is a unit since $\Phi_{15}(1)=1$. The relative discriminant of $K/F$ is trivial by the basis $1,\zeta_{30}$, so $|\operatorname{disc} F|=1125$ by the cyclotomic discriminant formula. The Minkowski bound is below four. No prime ideal has norm two or three, since the residue degree in $K$ at 2 is four and at 3 is four, and $[K:F]=2$. Hence $\mathcal O_F$ is principal.

## Local estimates

Use the flags $[(t,1)P_0]$ for $t\in\mu_{30}$, defined over $F$ by conjugation. As in EMW §15.3, every flag admits a primitive basis completion over $\mathcal O_F$. At a place counted in $C_y$, all roots are unramified locally since the extensions adjoin prime-to-$p$ roots of units over an unramified field. Exactly one flag reduces to the point. The flag coordinate $s$ has $\nu_v(s)=c_v=\nu_v(y-1)$ by unimodularity and distinct reductions. EMW Lemma 15.12 gives first-order allowance $d_v=c_v/2$ for multiplicity two or three, $3c_v/4$ for multiplicity at least four.

At all inactive places one may take $w_v=c_v=0$, with an integral coordinate $s$. The total cost $D_0=\sum_{\rm inactive}n_v(-d_v)$ is at most
$$ \log(rm)+h+\tfrac32\log 2 . $$
Here is the derivative calculation in EMW §§15.4's notation. Work in units $V(p)=1$. Invert $a,z$ together if necessary so $z$ is integral and $z^{rm}=a^n$. The chart change from $z$ to $s$ is fractional linear with unit denominator and integral unramified coefficients over the completion of $F$, so it preserves defect bounds. At $p\nmid Q$, $a,z$ are units. Taking powers preserves a nonnegative defect allowance and recovering $z$ from $a^n$ adds at most $V(rm)$ by the expansion in (15.13).

For $p\nmid QD$ the unit $a$ is unramified. At odd $p\mid D$ write $D=p^j b$ for a unit $b$. Removing square powers leaves a square root of a unit or $pb$. The latter has defect at most $1/2$ by dividing the integral first-order discrepancy by twice the root. The two original roots are units so their ratio inherits the same bound. At $2\nmid Q$, only even $P$ can require an allowance. Then use the integral roots $P/2\pm\sqrt{D/4}$ and remove square powers. The derivative costs at most $3/2$ there. Summing odd allowances costs at most $\frac12\log |D|$ if $P$ is odd and $\frac12\log(|D|/4)$ if $P$ is even. Since $|D|\le4e^{2h}$ this gives the stated allowance in both cases.

At $p\mid Q$, Hensel lifting gives rational local roots and $V(a)\ge1$ in the integral orientation. Thus $V(z)\ge k/r\ge1$. Use the canonical unramified lift of $a^n$ and the $(rm)$-th power of the bracket of $z$ as in EMW Lemma 15.12 and (15.13). Their Gauss valuations are $rm V(z)$. Dividing their difference by $\xi$ and then $rm z^{rm-1}$ leaves valuation at least $V(z)-1-V(rm)\ge -V(rm)$. This completes the sum.

## Spectral calculation

Use band $[a_0,b]$ with $b=19/10$, $a_0 b=3/16$, $R=2738/285$, $Y=2-2/b=18/19$, $B=\log(b/a_0)<3$. In EMW Definition 3.1 take $\Theta=-1$. Indeed $19<x=b/a_0<20$, $\gamma>1/2$, $\log(x/(x-1))<0.1$, $\log(x-1)<3$, giving $\psi(x)<0.4$, whereas $\log(2\pi e)>2.8$.

Choose $w_v=t_v c_v$ with $t_v=1$ at depths two and three, $\sqrt5/2$ at depth at least four. The split height $h_{\rm sp}\le u/30+\frac12\log2$. As in EMW Lemma 15.8 the largest weight on one line is at most $(\sqrt5/2)(h_{\rm sp}+\frac12\log2)$ by the determinant product formula. The determinant cannot vanish by rotation. If the stability margin is at most $R/4$, then $C_y\le R/2+\sqrt5(h_{\rm sp}+\frac12\log2)$, giving the claimed upper bound even after multiplying by 1.249.

Otherwise apply EMW Theorem 3.5. For clarity, the frame limit in Lemma 15.9 here has no modulus restriction. At each archimedean embedding the split row projections over $F$ have scalar average. The off-diagonals cancel on rotation orbits, and complex conjugation interchanges the diagonal entries in the average. Scale the integral representative as in Lemma 15.9 to split log norms $T+o(1)$ at infinity. Writing $b_E=e/4$, this gives $j_\lambda=2T-4B/e+\log(b_E/2)+o(1)$, $\sum n_v\delta_v=T-h_{\rm sp}+o(1)$, and $S_v=\frac12\log 2+o(1)$ on active flags. Thus (3.6) gives
$$
 \sum_{\rm active} n_v(\Psi_v-w_v\log4)
 \le R(2 h_{\rm sp}+\log(e/8)+D_0+B/2+\tfrac12\log1125+4\Theta).
$$
In particular the $4B/e$ terms cancel exactly. The last three terms inside the parentheses total less than $1.02<1.5\log2$.

For $q=d_v/c_v$ the integral of Definition 3.4, after subtracting the flag cost, divided by $c_v$, equals
$$ t_v\log\left(\frac{q(2-q)}{4a_0 b\,t_v^2}\right)+2t_v-2/b $$
by splitting at $q/t_v$ and $(2-q)/t_v$, both inside the band. The logarithm vanishes at our choices. The gains are $Y$ and $Y+\sqrt5-2>1.249Y$. This proves
$$ Y(C_y+0.249T_y)
 \le R\left(u/15+2\log m+h+\log(4r^2\varphi(r))\right). $$
Dividing and rounding outward gives the statement.

## Scope of checks

[Cover40.lean](Cover40.lean) proves the same-label implication from the roots-of-unity bound, the price and margin arithmetic, and an implication bounding the higher multiplicity mass given a total error budget. Run **python3 audit-cover40.py** for a separate rational check of the constants. The field, local and spectral arguments above require independent review.

I rechecked the [Ercan DOI](https://doi.org/10.5281/zenodo.25482904) and queried OpenAIRE and DataCite. Zenodo still returned HTTP 403 and I found no alternate full text. The earlier priority caveat remains.
