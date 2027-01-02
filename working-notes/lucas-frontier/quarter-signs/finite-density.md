# Almost all first terminal vectors at all five centers when the doubling order is small

[Infinity by a different method](composite-density.md) · [Quartet setup](sign-graph.md) · [Direct computation](finite-density.py) · [Log](finite-density.txt)

**Paper theorem.** Let $N>30$ be odd, $f=\operatorname{ord}_{\pm N}(2)>4$, $q=2^f$. Write $z$ for a primitive $N$th root of unity in characteristic two. Use the reduced functions
$$
 X(u)=u+u^{-1},\qquad (u+u^{-1})^{-1},\qquad (1+u+u^{-1})^{-1}
$$
for infinity, both even centers, and both odd centers respectively. Put $x_i=X(z^i)$. The first terminal vector at $(1,2,c,2^a c)$ has components
$$
 \operatorname{Tr}_{\mathbb F_q/\mathbb F_2}
 ((x_j+x_{2j})(x_{jc}+x_{2^a jc}))\qquad (j\in (\mathbb Z/N)^\times)
$$
where repetitions of components are harmless. We allow all unit $c$ including degenerate quartets in the count. Use $a=2$, or any $1\le a<f$ with $f\nmid 4a$.

At each center the proportion of unit $c$ giving zero vector is at most
$$
                 2^{-f}+O\left(\frac{ f^3\, 2^{\omega(N)}\sqrt q}{\varphi(N)}\right).       \tag{1}
$$
There is no squarefreeness restriction in (1). For any fixed $0<\delta<1/2$ and $N\ge q^{1/2+\delta}$, the exceptional proportion is at most $N^{-2\delta/(1+2\delta)+o(1)}$. By a union bound this remains true **simultaneously at all five centers and all the indicated ratios**, since $f=O(\log N)$ in this range. The bound can be vacuous if $f$ is large. No assertion about arithmetic acceptance is implicit in this count.

**Entire doubling orbits.** In the stated power range also take the union over $c\mapsto 2^i c$, $0\le i<f$. The extra factor $f$ is absorbed in $N^{o(1)}$. Discard the orbit of the anchors, costing at most $2f/\varphi(N)$ of the labels. Thus for all but the same order of exceptional orbits, every vertex of the orbit has a nonzero first terminal vector with every other vertex at all centers, except possibly at gaps with $f\mid4a$. These omit at most $\gcd(f,4)-1$ neighbors per vertex, none for odd $f$. Here vertices are taken up to sign, so all orbits have size $f$. A single arithmetically accepted edge of allowed gap anywhere in one such orbit would suffice at the given center, subject to the starting hypotheses of the quartet argument. The edge can vary by center.

## Transfer the trace

The Frobenius $\sigma$ on $\mathbb F_q$ sends $x_i$ to $x_{2i}$. For $j$ a unit, $x_j$ has exact degree $f$ over $\mathbb F_2$. The trace $z^j+z^{-j}$ determines the unordered pair of inverse roots, and each finite transform is invertible. Fix $z$ and put $w=z^c$. The component at $j$ equals
$$
 \operatorname{Tr}(H_j X(w^j)),\qquad
 H_j=(1+\sigma^{-a})(x_j+x_j^2).
$$
This is trace invariance. Crucially, $H_j\notin\mathbb F_2$. Otherwise $b=x_j+\sigma^{-a}x_j$ satisfies $b+b^2\in\mathbb F_2$, so $b\in\mathbb F_4$. Summing four translates of $b$ by $\sigma^{-a}$ gives zero, hence $\sigma^{-4a}x_j=x_j$. This is impossible for $f\nmid4a$. For $a=2$ the action on $b$ is already trivial, so even two translates suffice and we would have $f\mid4$.

## Independent poles

Use $f$ distinct odd primes $j$ not dividing $N$ and bounded by $O(f^2)$. They exist by the prime number theorem since $N\le q+1$ has at most $f+1$ prime factors. We only need these $f$ tests. Their indices can represent repeated components at small conductors. The estimate below remains valid in that case.

The elements of order $N$ lie in the cyclic group $T$ of size $Q=q-1$ in the split case $q\equiv1\pmod N$, or $Q=q+1$ in the nonsplit case $q\equiv-1\pmod N$. In the latter case $T$ is the norm-one subgroup of $\mathbb F_{q^2}^\times$. In both cases the maps $X$ are rational over the base on the compactified torus. Explicitly in the nonsplit case use
$$
                    v=(t+\theta)/(t+\theta^q),\qquad
                    \theta\in\mathbb F_{q^2}\setminus\mathbb F_q,
$$
which identifies $\mathbb P^1(\mathbb F_q)$ with $T$. Conjugating the coefficients replaces $v$ by $1/v$, leaving all the functions below unchanged.

For any nonempty subset $I$ of the chosen primes and any odd $k\mid Q$, consider
$$
                F(v)=\sum_{j\in I} H_j X(v^{kj}).
$$
Its total pole degree is $O(k\sum_{j\in I}j)$. It cannot equal $G^2+G+$ constant over the algebraic closure, for the following reasons.

* At infinity the largest $j$ gives a pole of odd order $kj$ at $v=0$.
* At the odd centers take $j=\max I$ and a primitive $3kj$th root. Only that term has a pole there, a simple one.
* At the even centers write $s=1/(1+v^{kj})$. Then $X(v^{kj})=s+s^2$. Adding $(\sqrt{H_j}s)^2+\sqrt{H_j}s$ leaves $(H_j+\sqrt{H_j})s$ with nonzero coefficient. For $j=\max I$ a primitive $kj$th root now gives a simple pole, and no smaller term has a pole there. This is a geometric argument, so $s$ need not be defined over the base field.

The additive character Weil bound on the projective line therefore gives
$$
 \left|\sum_{v\in T}(-1)^{\operatorname{Tr}(F(v))}\right|
                         \ll k\sqrt q\sum_{j\in I} j ,
$$
omitting the poles of all the participating functions. The number of extra deletions is bounded by the same pole-degree estimate. Equivalently, apply Hasse–Weil to the geometrically connected Artin–Schreier double cover $Y^2+Y=F$, whose genus is at most the total pole degree by the pole formula. Away from poles each rational base point has $1+(-1)^{\operatorname{Tr} F}$ rational lifts.

## Restriction to primitive elements

For each $d\mid N$, the subgroup of order $d$ is the image of $v\mapsto v^k$ on $T$, with $k=Q/d$ preimages per element. Thus the character sum on that subgroup for $\sum_{j\in I}H_j X(w^j)$ is bounded by $O(\sqrt q\sum_{j\in I} j)$ after division by $k$. Use the same pole exclusions as above. Möbius inversion for the elements of exact order $N$ loses at most $2^{\omega(N)}$. There are no poles at these elements since the $j$ are coprime to $N>30$.

The product of the $f$ zero-bit indicators expands into $2^f$ such sums with weights $2^{-f}$. The constant term contributes $2^{-f}$ to the proportion. Every other term after normalization costs at most $O(2^{\omega(N)}\sqrt q f^3/\varphi(N))$. This proves (1). For the exponent use $\sqrt q\le N^{1/(1+2\delta)}$, $2^{\omega(N)}=N^{o(1)}$ and $\varphi(N)=N^{1-o(1)}$.

## An infinite squarefree application

For $N=2^m-1$ the estimate is directly nonvacuous as $m$ grows, with no outside height input. To get an unbounded squarefree family take instead $N_m=\operatorname{rad}(2^m-1)$. The [height input from OpenAI family 383](granville-proof.md#why-one-root-is-enough) over the rational field, at $x=2^m$, gives for every fixed $\epsilon>0$
$$
               m\log2\le (1+\epsilon)\log(2N_m)+O_\epsilon(1).
$$
Thus $N_m=2^{m(1-o(1))}$ and $f=m$ eventually, because $f\mid m$ and $N_m\le 2^f+1$. Formula (1) gives exceptional proportion $N_m^{-1/2+o(1)}$. The radical growth uses the cited input separately from the finite-field argument. For instance take $m$ a multiple of $3,4,5$ so the distinct factors $7,5,31$ of $N_m$ guarantee that all complementary conductors exceed five. For collision density tending to zero one may take $m$ through factorials, for then every fixed odd prime eventually divides $N_m$. The [real observations and collision estimate](composite-density.md#3-real-observations-on-the-same-quartets) thus apply alongside the five terminal tests at ratio four. The missing starting square classes, global division hypotheses and synchronization rank remain separate problems.

## Audit

The [script](finite-density.py) constructs each binary field using a verified full power cycle and an order-$N$ root trace via Dickson recurrences. It compares the direct trace product with the transferred form, checks $H_j\notin\mathbb F_2$, and tests that vanishing of the full vector forces vanishing on the selected dilations in split and nonsplit examples. The columns after the number of checks give counts passing the dilation zero test and the full zero counts by center type. Neither the character estimate nor the earlier Lucas reduction has been formalized here.
