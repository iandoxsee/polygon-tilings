# One quarter at every conductor 12p

**Proof draft for review.** The [one-unit obstruction at 60](fewer-twists.md) has a uniform version. Let $p\ge5$ be prime, $\epsilon=(-1/p)$ and let $2d$ be the exact power of two dividing $p-\epsilon$. Then $d\ge2$. Put $r=3p+d$, coprime to $12p$. We claim
$$
 \sum_{\substack{0<j<3p\\(j,12p)=1}}\left\lfloor\frac{rj}{12p}\right\rfloor
 \equiv1\pmod2. \tag{1}
$$

For Lucas sequences as in [the index 60 proof](forty-sixty.md), suppose $P$ is even or $4\mid Q$, and that $v_p(C)$ is even for $C=\Phi_{12p}(\alpha,\beta)$. If there is no witness then the real factors
$$
 (P^2-2Q)^2-Q^2(2+2\cos(2\pi j/(6p))),\qquad (j,6p)=1,
$$
cannot all be negative. This requires no signature rank test. The valuation condition is automatic when $p\not\equiv\pm1\bmod12$. Other sign patterns remain open by this argument.

Indeed a prime dividing $C$ sees reduced root ratio of order $12p$ divided by that prime's full power in $12p$. Among index primes only $p$ can occur, and then order 12 divides $p\pm1$. Other primes appear first there outside the discriminant with their full valuation. Thus all odd valuations of $C$ are even at failure. With $z=\zeta_{12p}$ put $A_j=P^2-2Q-Q(z^j+z^{-j})$. As [at 60](fewer-twists.md), all odd valuations of $A_1$ are even by the degree-one argument. Divide by a constant-sign unit if needed so it is one modulo four, using $\Phi_{12p}(-1)=1$. The proposed negative factors are $A_j A_{6p-j}$, forcing one half of the embeddings negative by monotonicity, with a cut at $3p$. Pairing by reciprocity with $E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z)$ contradicts (1). Its full sign is positive, so either half gives the same contradiction.

To check the full sign pair $j$ with $6p-j$. Their two floor bits at denominator $12p$ sum modulo two to $(r-1)/2+\lfloor rj/(6p)\rfloor$. There are $\varphi(12p)/4=p-1$ pairs, even. The residual sum on $0<j<3p$ is the permutation sign on the units modulo $6p$ by counting reversals of sides in $\{j,-j\}$. This is zero since the group has noncyclic Sylow two subgroup.

## Counting the crossings

![At p equal to five, the four floors in the first quarter have odd sum.](quarter-12p.svg)

Write $p=2dm+\epsilon$, $m$ odd. Define
$$
 G(b,D)=\sum_{0<j<b,\ j\text{ odd}}\left\lfloor\frac{j+Dj/b}{4}\right\rfloor .
$$
The sum in (1) is congruent to
$$
 G(3p,d)+G(p,-d)+\left\lfloor\frac{p+d/3}{4}\right\rfloor .
$$
Indeed start with odd positions, remove multiples of three and the single position $p$. At $3j$ use $\lfloor j-(j-dj/p)/4\rfloor\equiv\lfloor(j-dj/p)/4\rfloor$ since $j$ is odd and $dj/p$ is nonintegral.

For odd $b$, $G(b,0)\equiv[b\equiv7\bmod8]$ by grouping every four odd positions. When the argument changes by $\pm dj/(4b)$, a crossing occurs for each odd $0<t<d$ with $j>bt/d$ and $j\equiv\mp t\bmod4$. Thus at each such $t$, setting $z=pt/d$, the combined crossing count modulo two is
$$
 \left\lfloor\frac{3p-1+t}4\right\rfloor+
 \left\lfloor\frac{p-1-t}4\right\rfloor+
 \left\lfloor\frac{3z+t}4\right\rfloor+
 \left\lfloor\frac{z-t}4\right\rfloor .
$$
The first two sum to $[t\equiv p\bmod4]$ modulo two by reducing their numerators modulo four. In the last two write $z=2mt+\epsilon t/d$. Before adding the perturbation their sum is $2mt-1$, odd. Only the third floor can change, exactly when $t>d/3$ and $t\equiv\epsilon\bmod4$, since $6mt+t\equiv3t\bmod4$. Thus the contribution is $1+[t<d/3,\ t\equiv\epsilon\bmod4]$.

The $d/2$ copies of one cancel $dm/2$ from the removed position $p$. We are left with
$$
 [3p\equiv7\bmod8]+[p\equiv7\bmod8]+
 \#\{0<t<d/3:t\equiv\epsilon\bmod4\}
 +\left\lfloor\frac{\epsilon+d/3}{4}\right\rfloor .
$$
For $d=2$, the cases $p\equiv5,3\bmod8$ give $1,-1$ respectively. Otherwise the first two terms sum to $[\epsilon=-1]$. The count is $\lfloor(d/3+2+\epsilon)/4\rfloor$. Since $d\equiv4,8\bmod12$, the last two terms sum to one modulo two for $\epsilon=1$ and zero for $\epsilon=-1$. This proves (1).

[Finite check](audit_quarter_12p.py). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
