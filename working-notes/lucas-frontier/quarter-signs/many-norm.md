# Many dyadic places and two tests on edge colours

[Previous two-place proof](recursive-norm.md) · [Arithmetic and applications](relative-norm.md) · [Matrix checks](ManyNorm.lean) · [Graph checks](ColourRigidity.lean) · [Pattern checks](PatternNorm.lean)

**Proof draft for independent review.** The number of places over two can be arbitrary in the synchronization argument. The price is a pair of binary rank conditions. The tests depend on the edge colours and the arithmetic of the dyadic norms. They are independent of the Lucas coefficients, the depth, and the number of vertices once an extension property holds. There is also a simpler sufficient condition requiring only a collection of matrices with $r$ rows for $r$ places.

The application covers prime and some two-prime odd supports. The [arithmetic note](relative-norm.md) gives the precise hypotheses, proofs of the arithmetic inputs and separate finite applications. No assertion of universal rank, density, or full coverage above 30 is made.

## 1. The operator for the corrections

Work in $B=\mathbb F_2^r$ with coordinatewise products. Write $\mathbf1$ for the all-ones vector. On local square classes of even valuation take the norm to $\mathbb Q_2$ after removing even powers of two. Write its odd part modulo eight as $(-1)^{d_v}5^{n_v}$. Both bits are additive. Assume that for every global class of even finite valuations, the vectors satisfy
$$
                              n=Hd
$$
for one binary linear map $H:B\to B$. Assume even local degree, so $d(-1)=0$. A local $1+4u$ has first bit zero and second bit the absolute trace of the residue of $u$.

For a global scalar of first bits $z$, use that scalar where a mask $x$ has a one and use the identity elsewhere. Its discrepancy $n+Hd$ is
$$
                   L_z(x)=H(zx)+(Hz)x .
$$
In particular $L_z$ kills constants. This is linear in each variable. Using just $H(zx)$ would miss the correction from the second bits of the masked scalar.

For a quartet of roots $a,b,c,e$ use the cubic $Y^2=X(X-R)(X-T)$ of the [two-place proof](two-place-norm.md#2-the-iteration-with-an-arbitrary-torsion-discrepancy), with
$$
 R=(a-c)(b-e),\quad T=(a-e)(b-c),\quad S=R-T=(a-b)(c-e).
$$
The edge colour is $D_{ab}=d(a-b)$. For a single difference we need only the local dyadic units. The global even valuation hypothesis applies to $R,T,S$. Put
$$
 z_R=D_{ac}+D_{be},\quad z_T=D_{ae}+D_{bc},\quad z_S=D_{ab}+D_{ce}.
$$
Write $L_R=L_{z_R}$ and likewise for the other two. The two Kummer coordinates on the two torsion generators are $(RT,-R)$ and $(R,RS)$. Therefore the discrepancy on local torsion masks $(x,y)$ is
$$
 \mathcal A(x,y)=
 \big(L_R(x+y)+L_T x,\ L_R(x+y)+L_S y\big).                 \tag{1}
$$
This includes tuples with independently chosen corrections at every place. The matrix has rank at most $2r-2$. Call a pattern **usable** if equality holds. Its kernel then consists exactly of global torsion.

For an edge let $m_{ab}$ be the vector of absolute residue traces of $ab$. Denote opposite-edge sums by $m_R,m_T,m_S$ in the same order as the $z$'s. The designated last formal half has discrepancy
$$
                     M=(m_R+m_T,\ m_R+m_S).                 \tag{2}
$$
This follows by expanding the disjoint pairings in the [terminal calculation](terminal-trace.md#5-what-remains-at-arbitrary-depth).

Assume that failure supplies the initial global point with prescribed local branches, and that a global point in the first formal neighbourhoods on a usable quartet admits a global half. Then failure implies
$$
                  M\in\operatorname{im}\mathcal A
                    \quad\text{on every usable quartet}.    \tag{3}
$$
Indeed while the designated half has depth at least two, it is a local double and has discrepancy zero. The difference between any global half and the designated one lies in the kernel of (1). Subtract the corresponding global torsion point and continue. At the final step we allow **all** masks in (1). This is the arbitrary-depth induction [descend](RecursiveNorm.lean). It suffices at a single index to find one quartet with augmented rank $2r-1$. The next two sections give a different test independent of finding individual quartets.

## 2. Two rank tests

Let $C\subseteq B$ be the available colours. Vertices can be partitioned into parts, with edges precisely between different parts. A valid quartet has four different parts. Assume one can add a vertex in a fresh part prescribing its colours to up to five old vertices. For two old vertices in the same part we need only prescriptions of the same colour to both. In the application below such prescriptions will also be available. See §4 for a version using just four old vertices.

A pattern consists of the six colours, ordered as
$$
 (i,j,k;i',j',k')=(D_{be},D_{bc},D_{ba};D_{ac},D_{ae},D_{ce}).
$$
For each usable pattern take any left null vector $(u,v)$ of (1). By (2) and (3) the resulting scalar relation has weights
$$
                     (\alpha,\beta,\gamma)=(u+v,u,v)
$$
on the two edges of the $R,T,S$ matchings respectively, using ordinary binary dot products. On an unknown table $h:C\to B$ form two rows
$$
 \begin{aligned}
 P(h)&=\alpha\cdot h(i)+\beta\cdot h(j)+\gamma\cdot h(k),\\
 Q(h)&=P(h)+\alpha\cdot h(i')+\beta\cdot h(j')+\gamma\cdot h(k').
 \end{aligned}
$$
Stack the $P$ rows separately from the $Q$ rows, using as many patterns and null vectors as desired. Both stacks kill constant tables.

**Pattern theorem.** If both stacks have rank $r(|C|-1)$ then (3) implies that **every disjoint trace pairing is zero** on valid quartets. Thus one nonzero pairing anywhere contradicts failure. The quartet with a nonzero pairing need not itself be usable.

### Proof

Fix two distinct vertices $b,d$, possibly in the same part. For $e$ in a different part from both with $D_{be}=D_{de}=i$, write
$$
                        \delta_e=m_{be}+m_{de}.
$$
First we show that this depends only on $i$. For a row using $i$ on the first edge and any two choices $e,e'$ of that colour, choose $c$ with colour $j$ to $b,d$ and $k'$ to $e,e'$. Then choose $a$ with colour $k$ to $b,d$, $j'$ to $e,e'$ and $i'$ to $c$. All four quartets obtained by choosing $b$ or $d$ and $e$ or $e'$ have the same usable pattern. Compare first the two quartets at $e$. The three opposite edges cancel, giving
$$
                   \alpha\cdot\delta_e+
                   \beta\cdot\delta_c+\gamma\cdot\delta_a=0 .
$$
Repeating at $e'$ gives $\alpha\cdot(\delta_e+\delta_{e'})=0$. Permuting the names of the three neighbours gives the same comparison for every occurrence of $i$ in the first triple, including repeated colours. For example, when varying $c$, first choose $e$ prescribing $D_{ce}$ and then $a$ prescribing its edges to all five old vertices. A table supported at $i$ with value $\delta_e+\delta_{e'}$ is thus killed by the $P$ stack. For $|C|\ge2$ the rank forces it to be zero. We assume $|C|\ge2$ throughout.

Now the table $i\mapsto\delta_e$ is well defined and the displayed equation puts it in the kernel of $P$ too. Hence it is constant, say $q_{bd}$. For three old vertices a common neighbour with the same colour to all gives $q_{bd}+q_{dh}=q_{bh}$. This includes repeated vertices with $q_{bb}=0$. Fix an anchor $o$ and set $u_b=q_{bo}$. After replacing $m_{be}$ by $m_{be}+u_b+u_e$, any two edges of equal colour sharing an endpoint have the same value. Two separated edges of that colour can be joined through a new common neighbour by two more edges of the colour. Consequently
$$
                          m_{ab}=u_a+u_b+h(D_{ab}) .          \tag{4}
$$
This step is [split](ColourRigidity.lean). In the multipartite version the hypotheses on equal colours are understood only at genuine edges. Use the preceding direct proof on genuine edges in that case.

Every pattern can be realized by adding four vertices successively. The vertex terms in (4) cancel in (2), so (3) now gives $Q(h)=0$ for every row. The second rank makes $h$ constant. Equation (4) gives zero on every disjoint pairing, as required.

## 3. Using the tests

[The pattern audit](audit-pattern.py) chooses patterns with a reproducible seed and takes the entire left kernel on each usable one. It computes exact ranks by binary elimination. A full rank is a certificate because every additional row kills constants. A deficient sample is only a lower bound. The input matrices and colours are taken from actual fields by [the norm audit](audit-many.py).

| Field data from $q$ | Palette | Places | Colours | Vertex rank | Edge rank | Target |
|---:|---|---:|---:|---:|---:|---:|
|353|$3q$|4|4|9|9|12|
|641|$3q$|10|10|90|90|90|
|641|prime|10|92|910|910|910|
|4481|$3q$|8|8|56|56|56|
|4481|prime|8|58|456|456|456|
|257|$3q$|16|16|240|240|240|

These test only the operator and colour hypotheses. The examples are far below the sufficient size bound for the extension property. In particular the ranks at 257 do not certify the Lucas theorem at 771. Direct arithmetic examples have their own tests in the [companion note](relative-norm.md).

## 4. A smaller sufficient condition

Suppose $z=s+t$ with $s,t\in C$, and $L_z$ has rank $r-1$. Choose the nonzero left null vector $w_z$. For any matching with $z_T=z_S=z$ and arbitrary $z_R$, (1) has kernel the constants. Add its two equations to see that $x+y$ is constant, then either equation forces the two masks constant. If both right sides are the same $m$, the same addition shows $w_z\cdot m=0$. See [synchronize and terminal](ManyNorm.lean).

**Scalar criterion.** It suffices that the available $w_z$ span $B$. This version needs extension to at most four old vertices.

Indeed for fixed $b,d$ and neighbours $e,e'$ as in §2, now of possibly **different** matching colours to $b,d$, choose $c$ with colour $s$ to all four. At $e$ choose $a$ with $D_{ac}=D_{be}$ and colour $t$ to $b,d,e$. Then $z_R=0$, $z_T=z_S=z$. In particular $w_z$ kills the first right side. Replacing $b$ by $d$ gives $w_z\cdot\delta_e=w_z\cdot\delta_c$. Repeat with a fresh $a$ at $e'$. This holds for all available $w_z$, giving the common difference and hence (4). Now set $(D_{ae},D_{bc})=(D_{ab},D_{ce})=(s,t)$ and let $D_{ac},D_{be}$ be arbitrary $i,j$. The two right sides coincide at $h(i)+h(j)+h(s)+h(t)$. Taking $i=j$ first and then arbitrary $i,j$ gives $w_z\cdot(h(i)+h(j))=0$. Spanning again forces constancy.

For example, if $H$ has all entries one, every odd-weight $z$ gives $L_z x=x+\mathbf1(z\cdot x)$ with $w_z=z$. For the prime palette below, the available differences include a basis of odd weight, so this works for any number of places with this operator. This special case need not hold for the composite palette. The two larger stacks can succeed even when the scalar test fails.

## 5. Verification boundary

[ManyNorm.lean](ManyNorm.lean) checks the mask discrepancy, scalar synchronization, last correction and all-ones calculation. [ColourRigidity.lean](ColourRigidity.lean) checks the equal-neighbour comparison, splitting on a complete graph and matched-colour cancellation. [PatternNorm.lean](PatternNorm.lean) checks linear implications, vertex cancellation, and two relative trace steps used in the companion note. The extension constructions, matrix rank computations, arithmetic geometry and proof assembly are on paper or in Python. No end-to-end Lean proof is claimed.

Run [check-many.sh](check-many.sh) with the arguments of [check-recursive.sh](check-recursive.sh) and its output directory as argument 15. See the [axiom report](many-checks.txt), [kernel replay](many-kernel.txt) and [sample ranks](audit-pattern.txt).
