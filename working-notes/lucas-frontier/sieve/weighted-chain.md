# A weighted variant of the chain argument

Draft for review. Use the notation of [the prime-power argument](towerupper.md) §§1–4, with $p$ in place of $q$. Let $p$ be an odd prime, $h=(p-1)/2$, $f=\varphi(p-1)$, $A=2^{\omega(p-1)-1}$ and $B=1+(4A+1)\lceil\sqrt h\rceil$. Let $L$ be a power of $p$ and $X$ have order $d=p^w$, $w\ge1$, in the algebraic closure of $\mathbb F_2$. The directions $b_u$ are representatives of the $(p-1)$st roots of unity modulo $Ld$ up to sign, with lifts $\alpha_u$ in $\mathbb Z[\zeta_{p-1}]$. Let $t\ge1$ be prime to $p$. Consider
$$
 \sum_u Y^{a_u}\left(\sum_{0\le i<t} c_{ui}Y^{i b_u}\right)
       \prod_{v\ne u}(1+Y^{t b_v})=0\pmod {Y^L-X}.
$$
The shifts $a_u$ are arbitrary integers. Coefficients may be arbitrary scalars in the same field, with at least one nonzero entry per row.

**Explicit obstruction.** The relation is impossible if
$$
 L>\big[t(2B+2h/\sqrt f)\big]^f.
$$
Indeed a normalized position from row $v$ has the form
$$
 W=\gamma+(i/t)\alpha_v,
$$
where $\gamma$ uses only directions different from $v$. All coordinates therefore lie in $[0,1]$. The difference of any two such positions still has root-mean-square norm at most $h/\sqrt f$ by odd-exponent orthogonality, and absolute normalized trace at most $A$ in each direction. To lift a congruence involving these differences multiply by $t$ first, obtaining an algebraic integer. The norm criterion applies, after which division by $t$ is legitimate in the number field.

In a chosen direction $u$ fix any nonzero coefficient $c_{ui}$ and the unique maximizing subset $\beta$ from towerupper.md §3. Follow slots with step $t b_u$ from the corresponding monomial. A contribution of the same row at slot $k$ would give, after lifting,
$$
 t(\gamma-\beta-k\alpha_u)+(j-i)\alpha_u=0.
$$
The imaginary-part functional forces the same subset. Then $j-i=tk$ forces $j=i$ and $k=0$. This is not an argument by reducing the original congruence modulo $t$.

At all remaining rows remove $1+Y^{t b_u}$. The same coefficient recurrence forces a chain of $B$ nonzero slots. Label each by its row, regardless of its numerator index. Sampling every $4A+1$ slots, equal labels on one chain would force $k\alpha_u=W-W'$ for $|k|\ge4A+1$, impossible by the trace bound. Reusing an unordered pair on two chains would force $k\alpha_u-k'\alpha_{u'}$ equal to the difference of two normalized differences. The bigger displacement has size at least $4A+1$ and at most $B$, so the absolute trace along that direction exceeds $2A$. These two lifts cost at most $t(2B+2h/\sqrt f)$ in norm. The pair count of towerupper.md §4 is unchanged.

**Qualitative alternative for fixed $p$.** For each $\epsilon>0$ the relation forces
$$
 L\ll_{p,\epsilon} t^{2+\epsilon}.
$$
This estimate is ineffective in general. Use $B'=1+h(A+1)$ and run the isolation and chain argument as a dichotomy, without assuming the explicit bound. An isolation collision gives $t\beta\equiv r\pmod L$ after dividing by the unit direction of that row, with $|r|<t$. If there is no collision, sample $h+1$ slots at spacing $A+1$. Two labels agree. Subtracting eliminates their shift and again gives $t\beta\equiv r\pmod L$ with $|r|<t$, after division by the repeated direction. In either case $\beta$ ranges over a fixed finite set of algebraic integers depending only on $p$, consisting of signed combinations of the root directions and the bounded displacements divided by a root of unity. Equality $\beta=r/t$ in the number field is excluded by isolation or by the one-chain trace bound above.

There are only finitely many embeddings of this field into $\mathbb Q_p$, and each reduction of the generator lifts to one of them. For a rational $\beta$ we have an ordinary nonzero multiple $t\beta-r$ of $L$, giving $L\ll_p t$. For an irrational $\beta$, the $p$-adic Roth theorem (Ridout) gives
$$
 L^{-1}\ge |\beta-r/t|_p\gg_{p,\beta,\epsilon} H(r/t)^{-2-\epsilon}\ge t^{-2-\epsilon}.
$$
Here $H$ denotes the ordinary multiplicative height on reduced rational numbers. The constant absorbs the finitely many exceptional approximants.
A stronger conclusion $L\ll_{p,S,\epsilon} t^{1+\epsilon}$ holds when the denominator $t$ is supported on a fixed finite set $S$ of rational primes away from $p$. For clarity, both conclusions follow by applying the $p$-adic Subspace Theorem to the coprime coordinates $(r',t')$ of $r/t$. Use the forms $r'-\beta t',t'$ at $p$ and the coordinate forms at infinity. The product of the two absolute values over both places is at most $t'^2/L$. When the support is restricted, add the coordinate forms at each place of $S$. Their product is $1/t'$, leaving at most $t'/L$. If either asserted bound fails with unit constant, the corresponding product is below $t'^{-\epsilon}$. The theorem puts those rational vectors in finitely many proper linear subspaces, hence gives finitely many exceptional rational values. Each has finite $p$-adic accuracy since exact equality was excluded.

**Why a bound independent of $t$ is false.** For $p\equiv1\pmod4$ take an odd $t\ge dL$ satisfying $t^2=-1\pmod{dL}$. Multiplication by $t$ exchanges the directions in disjoint pairs up to sign. For one pair write $b_u=\pm t b_v$ modulo $dL$. Give row $u$ all coefficients one. After division by the common denominator its term is $Y^{a_u}/(1+Y^{b_u})$. This is $Y^{a_u+\delta}/(1+Y^{t b_v})$, with $\delta=0$ for the positive sign and $\delta=t b_v$ otherwise. In row $v$ take just one coefficient one, at $i$ satisfying $a_v+i b_v\equiv a_u+\delta\pmod{dL}$. This is possible because $t\ge dL$ and $b_v$ is invertible. All denominators are units, since each root of $Y^L=X$ has order $dL$. The two terms cancel pairwise, even with prescribed shifts.

This last example uses arbitrary coefficients. It does not supply a counterexample for the more restricted character rows in [the Lucas application](large-layer.md). The optional qualitative estimates use the standard Subspace Theorem with places, as in H. P. Schlickewei, *The p-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. 29 (1977). The explicit obstruction uses no Diophantine approximation theorem. Ian Doxsee used Astra 6.3 extensively.

[Direct checks](audit_weighted_chain.py) verify twelve instances of the arbitrary-shift counterexample.
