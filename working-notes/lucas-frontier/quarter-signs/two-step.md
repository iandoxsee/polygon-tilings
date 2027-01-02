# Using both terminal coordinates to join disconnected quartets

[Earlier graph](sign-graph.md) · [Lean results](TwoStep.lean) · [Audit](audit-two-step.py) · [Numerical log](audit-two-step.txt) · [Index census](index-census.md)

**Paper result with Lean checks.** Previously the connectivity test used only one terminal coordinate. The other coordinate supplies a second connection, even between vertices in different components of that graph. With even orbit length we can prescribe just half as many quartets as there are spectator vertices. If they pass the sign and global division tests, their terminal span contains the entire paired span. At infinity a separate character-sum argument gives a sufficient bound using the degree of a single vertex.

The unresolved question is whether arithmetic always supplies enough sign observations. This result applies after the starting square classes and alignment have been justified. It does not assert universal coverage above 30.

## 1. A new connection through the middle label

Use the hypotheses and notation of [the joint theorem](sign-graph.md#1-joint-theorem) at any of the five centers. Keep the anchors $1,2$ fixed. Write $x=x_1$, $y=x_c$, $z=x_e$ in the binary residue algebra, and use componentwise trace. Put
$$
 v(c)=\operatorname{tr}((x+x^2)y).
$$
A spectator edge $c,e$ is accepted if the quartet supports the aligned product, global division of formal points, and synchronization by real signs. These tests do not use the terminal vectors. Their two terminal vectors are
$$
 A(c,e)=v(c)+v(e),\qquad
 B(c,e)=\operatorname{tr}((y+x^2)(x+z)).
$$
The [arbitrary-depth obstruction](ZeroSign.lean) works with either vector. A failure forces both to vanish on each accepted edge.

**Two-step edges.** Take $e=4c$. As $z=y^4$, expansion and Frobenius invariance give
$$
 B(c,4c)=v(2c)+H_O,\qquad
 H_O=\operatorname{tr}(x^3)+\operatorname{tr}(y^5)
$$
with $O$ the doubling orbit of $c$. Indeed $\operatorname{tr}(x^2y^4)=\operatorname{tr}(xy^2)$ and $\operatorname{tr}(xy)=\operatorname{tr}(x^2y^2)$. The value $H_O$ is constant along the orbit. In the graph give each part one extra vertex with value $H_O$. Each accepted two-step edge now gives the connections

* $c$ to $4c$ from $A$,
* $2c$ to the extra vertex from $B$, whenever $2c$ is a spectator.

**Other edges.** For any two accepted edges $c,e$ and $2c,2e$ the two second vectors sum to $v(2c)+v(e)$ since $\operatorname{tr}(yz)=\operatorname{tr}(y^2z^2)$. This also joins $c$ to $2c$ and $e$ to $2e$ by paths using the original edges. Both quartets keep the same anchors.

Let $b'$ count the excess components in this enlarged graph, counting only components containing spectators and subtracting the number of nonempty parts. If the paired first vectors have rank $s$, the combined terminal rank on accepted edges is at least $s-b'$. Indeed every added connection has vector in the combined span. The [path proof](sign-graph.md#1-joint-theorem) with $b'$ auxiliary connections now applies literally. In particular $b'<s$ forces a quartet passing both tests. This statement allows arbitrary failures of individual sign tests subject to the component bound.

## 2. A predetermined schedule at all centers

Assume $f\ge 9$ is even. Each orbit has $f$ spectators except the orbit of the anchors, which has $f-2$ consecutive spectators. Write the labels in doubling order as $c_0,\ldots,c_{n-1}$, omitting the anchors at the beginning of their orbit. A test starting at $i$ uses $(1,2,c_i,c_{i+2})$. In the absence of a nonzero terminal vector we have
$$
     v(c_i)=v(c_{i+2}),\qquad v(c_{i+1})=H_O .
$$
Partition the list into blocks of four with one final block of six if needed. Use these starts relative to each block.

| Size | Starts | Links obtained in the original graph | Middle vertices joined to the common value |
|---:|---|---|---|
|4|0, 1|0–2, 1–3|1, 2|
|6|0, 2, 3|0–2, 2–4, 3–5|1, 3, 4|

Within every block all vertices are thereby connected to the orbit's extra vertex. No tests between blocks are required. The number of tests is exactly $(d-2)/2$ in total, compared with $d-2-r$ for a spanning forest in the earlier graph. Even a single missing paired equality now forces a nonzero terminal vector somewhere in this schedule if all its sign tests pass. The schedule is chosen before looking at terminal values. It can be supplemented by additional edges if some tests fail.

[TwoStep.lean](TwoStep.lean) proves the identities, the block construction for every even length at least four, and the simultaneous conclusion given the sign tests and unequal values. A list of length $m$ can impose at most $2m$ independent binary conditions. For unrestricted scalar vertex values and an extra unknown common value, forcing every vertex to equal the common value needs $n$ conditions, so the schedule of $n/2$ tests is optimal for this stronger linear problem. This dimension argument does not claim optimality for proving the Lucas assertion.

## 3. A separate estimate at infinity

Here is an alternative sufficient criterion independent of finding a prescribed pattern. It uses both coordinates and just one spectator vertex. Let $t_i=\operatorname{tr}(\eta_i)$. These are the basis vectors indexed by the cosets of $D$ in $G$, since they are orbit sums in the normal basis. For fixed $c$ put
$$
 P(e)=t_{e+1}+t_{e-1},\quad Q(e)=t_{e+2}+t_{e-2},\quad U(e)=t_{e+c}+t_{e-c}.
$$
The two terminal equations at $c,e$ are
$$
 P(e)+Q(e)=v(c),\qquad U(e)+Q(e)=P(c)+\operatorname{tr}(x_1x_2).
$$
These follow by expanding each pair product. Each subscript is nonzero for a valid edge. Define $m(q)$ to count ordered pairs of basis vectors with sum $q$. It is $r$ at zero, 2 on weight-two vectors and zero elsewhere. The six colors of $e\pm1,e\pm2,e\pm c$ therefore have at most
$$
 \sum_q m(q)m(q+v(c))m(q+P(c)+\operatorname{tr}(x_1x_2))
 \ \le\ \sum_q m(q)^3 = r^3+4r(r-1)
$$
assignments consistent with both zeros. This uses $3uvw\le u^3+v^3+w^3$ and translation invariance of the sum. The inequality is formalized in the multiplicities lemma.

The color of $e$ itself must be that of $c$. Prescribing these seven colors on the seven distinct linear forms gives at most $p/r^7+6\sqrt p+6$ residues by the standard Weil multiplicative character sum bound. To see this use a character of order $r$ with kernel the lift of $D$. Exclude the seven zeros before expanding the indicators. Each nonconstant term has a nonzero exponent modulo $r$ at a distinct root, hence is not an $r$th power. With $u$ active roots its sum has absolute value at most $(u-1)\sqrt p$ with at most $7-u$ further deletions. The constant term contributes at most $p/r^7$ after averaging. Each allowed spectator is counted with both signs.

Consequently failure would force **every** accepted degree to be at most
$$
             \frac{r^3+4r(r-1)}2\left(\frac p{r^7}+6\sqrt p+6\right).
$$
For fixed $r$ the limiting upper bound as a fraction of $f$ is $1/r^3+4(r-1)/r^5$, e.g. $1/4$ at $r=2$ and $7/256$ at $r=4$. This is an asymptotic sufficient threshold. At small primes the error term can exceed the whole orbit. No lower bound on accepted degree is assumed to follow from Weil.

## 4. Checks and limits

The [script](audit-two-step.py) adapts the [earlier dual-probe computation](audit-sign-graph.py). It tests all available two-step starts, uses the prescribed blocks, then adds successful two-step edges if needed. It computes the excess components before and after adding the middle links, and independently evaluates the two terminal vectors by multiplication in the binary cyclotomic algebra. The three sign cases are infinity (also both even centers), $-1$, $+1$. Residue cases 0, 2, 3 denote infinity, even and odd centers.

| Prime | Scheduled tests per sign case | Worst original excess on those edges | Worst enlarged excess | Minimum observed combined terminal rank |
|---:|---:|---:|---:|---:|
|137|33|31|0|1|
|521|129|127|0|1|
|953|237|223|0|13|
|1601|399|395|0|3|
|1889|471|467|0|3|
|2297|573|571|0|1|

All the indicated scheduled tests passed in those six examples. The earlier rank argument applied to these same sparse edge sets alone gives no positive lower bound. At 113 the fixed schedule misses tests. Supplementing it leaves at most one excess component, which suffices by the [paired rank audit](audit-pair-fields.txt). At 41 the infinity sign case leaves one extra component against paired rank one at infinity, so the component bound alone is inconclusive. Direct evaluation still finds nonzero terminal vectors. None of the eight examples is used to infer universal success.

Run [check-two-step.sh](check-two-step.sh) with the arguments of [check-sign-graph.sh](check-sign-graph.sh) and its output directory as argument 17. See [Lean checks](two-step-checks.txt) and [kernel replay](two-step-kernel.txt). The geometry, class group inputs, numerical graphs and character sum application remain outside Lean.
