# Adversarial checks on the two squareful drafts

This is an internal AI-assisted review for Ian Doxsee's project, which used Astra 6.3 extensively. I checked the paper arguments below and found no counterexample to the stated asymptotic results. The external inputs and an end-to-end Lean proof remain outside this review. Independent expert review is still needed.

**Scope.** Fix the recurrence before taking the limit. In [the real draft](squareful-real.md) the headline condition is $t\ge\varphi(m)$, where $m=\operatorname{rad} n$ and $t=n/m$. In [the complex draft](squareful-complex.md) it is $t\ge c\varphi(m)$ for fixed $c>1/(4\log_2 Q)$ with $PQ$ even or $3\mid t$. The thresholds can depend on the recurrence. Neither estimate covers growing squarefree indices.

## Where the argument could have failed

* [Polarization](polarization.md) needs surjectivity of restriction to the ordinary class field and control over the opposite directions of two group actions. The ordinary class field splits at real places, while the unique real quadratic subfield of $F/K$ ramifies over two. Hence the intersection is trivial over $K$. The auxiliary norm formula has no residual root of unity since $\ell\equiv1\pmod{4N}$. At the ramified primes the parity of the Hilbert 90 element is exactly the reduction sign, while paired split primes and inert primes contribute even norm valuations. Conjugating only the first input sends $x$ to $gx$ but $b$ to $g^{-1}b$, so polarization gives $(g^2-1)bC=0$. For prime conductor a nontrivial invariant quadratic character would give a totally real abelian extension of $\mathbb Q$ with an everywhere unramified quadratic subfield by taking inertia invariants. The resulting contradiction permits cancellation even for even group order.
* In the real case the sign row on the dual is the reversal of the row on ordinary classes. In the complex case the first application pairs $i(v)$ with $u$ by reciprocity. The finite symbols vanish because $u$ is a unit and the quadratic extension of $i(v)$ is unramified at finite places. Only after this step can the ordinary dual argument apply. Squaring a row can cancel terms when the group order is even. The torus argument works since $q\mid a+bw$ and $w^2=-1$ imply $q\mid a^2+b^2$ for any fixed Fourier mode.
* [The reciprocal estimate](reciprocal.md) needs a nonzero adjacent determinant and averaged bounds in growing fields. Nonempty symmetric support modulo $q$ gives a linear coefficient which is a unit at some dyadic place. Otherwise the support polynomial over $\mathbb F_2$ would be a multiple of $\Phi_q$ with zero constant term and degree at most $q-1$. The triangular determinant comparison only requires this one place normalized by $v(2)=1$. Reversal keeps the adjacent determinant a nonzero monomial. The average logarithmic cost $O(\varphi(k)\sqrt q\log q)$ divided by the selected degree tends to zero even if $k$ grows arbitrarily. The real optimization uses $0<\eta<\rho/2$. For complex roots taking the limit from below avoids the degenerate optimum $B=0$.

## A simplification for both sign arguments

One can remove the codimension loss entirely. On the preimage of $RI$ or $R^2I$ use pairs $(S,Y)$ with $Y^2=F_S(z)$ and sum
$$
 (S,Y)+(T,Y')=(S\triangle T, YY'/F_{S\cap T}(z)).
$$
This is a binary vector space. For example, associativity follows by counting the multiplicity of each factor modulo two and dividing once for every pair of copies. Galois acts on the pairs. The local sign bits are linear at both ends by reciprocity of each $F_i$. For $\ell\mid Q$, apply $1+h_\ell$ in the real case or $1+h_\ell^{-2}$ in the complex case **to the pairs**. Every place above $\ell$ is fixed by the relevant automorphism. This kills its sign bit, and subsequent factors preserve vanishing at all those places since they permute the places above $\ell$. The image under the whole product projects onto $V$. For $|Q|>1$ this projection is also injective since $(\varnothing,-1)$ fails the positive finite signs. Thus all of $V$ has compatible positive finite branches and its original weight variance bound applies directly.

## An explicit rank estimate

Fix $B$ as in the two drafts. Consider the dilates $f_B(ix)$ for $1\le i\le M$, with group-ring squaring applied **after** dilation in the complex case. For any nonempty sum let $i$ be its largest multiplier. The first jump is at $1/(3Bi)$ and its contribution is unique. The gap to any next jump is at least $1/(3BM^2)$ by comparing to the possible second jump at $2/(3Bi)$ and the first jumps for smaller multipliers and proper divisors of $B$. The sum is zero on $(0,1/(3BM^2))$.

In the real case and the odd-degree complex case $q>3BM^2$ suffices for rank at least $M$, since a grid point lies strictly in the first interval of ones. In the even-degree complex case it suffices that $q>18B^2M^4$. Indeed the extra collision from squaring pairs $j$ and $wj$, $w^2=-1$ modulo $q$. We need a point $(j/q,wj/q)$ modulo one in the first interval of ones times the initial interval of zeros. Write $q=x^2+y^2$ by Fermat's two-squares theorem and choose signs so $y\equiv wx\pmod q$. Both $(x,y)/q$ and $(-y,x)/q$ belong to the grid, so it contains the square lattice they span. Its covering radius is $1/\sqrt{2q}$, strictly less than half the side length $1/(3BM^2)$ of the desired box. This proves independence and avoids equidistribution.

## Downstream coefficient count

In [escape](escape.md), the corrected bound $L^2<2W<6+4\sqrt2<35/3$ gives $|Q|\le10$. Indeed $11^7=19487171>2^{24}$ gives $(\log_2 11)^2>576/49>35/3$.
