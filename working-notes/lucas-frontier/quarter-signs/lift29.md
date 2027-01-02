# Rigidity of the last coefficient class

[Exact primitive part](audit28.md) · [Real approximation and gap](Rigidity29.lean) · [Newton update and single-failure theorem](Newton29.lean)

For an admissible Lucas pair $(P,Q)$ and $n>30$ write
$$
 O=\operatorname{lcm}_{p\mid n,\ p\text{ prime}} |U_{n/p}|,\qquad
 L=|U_n|/O,\qquad T=L/\gcd(n,L),\qquad
 B=\max(P^2/4,|Q|),\qquad h=\varphi(n)/2-1\ge5.
$$
The odd-multiplicity rule fails exactly when $T=m^2$ for some positive integer $m$. The last round showed how one possible failure restricts *other* pairs that have the same residues modulo its primitive primes. We can now constrain a **single** failure, even in the surviving residue class.

## The single-point theorem

Write $u_j(x)=U_j(1,x)$. Given $m$ and a residue $x\equiv Q/P^2\pmod m$, compute the unique residue $z$ modulo $m^2$ satisfying
$$
 n u_{n-1}(x)(x-z)\equiv(1-4x)u_n(x)\pmod{m^2}.
$$
The slope $n u_{n-1}(x)$ is a unit. At failure, $z\equiv Q/P^2\pmod{m^2}$. Choose an integer $\alpha$ with $\alpha z\equiv1\pmod{m^2}$. The following conditions hold for at least one of the real numbers $\rho=2+\zeta+\overline\zeta$, where $\zeta$ ranges over primitive $n$th roots of unity:
$$
 P^2=\alpha Q + m^2 k,\qquad \gcd(k,Q)=1,\qquad
 \xi=\frac{\rho-\alpha}{m^2},\qquad
 |k-\xi Q|\,B^h\le 2^n .
$$
In particular **the right side has no dependence on the size or factorization of the square**. This cancellation uses all prime powers, including higher even multiplicities. The formulas allow $m=1$, with congruences modulo one interpreted as vacuous.

Here is the separation this forces. For every pair of integers $u,v$ with $kv\ne uQ$,
$$
 2^{n+1}|v|< B^h\quad\Longrightarrow\quad |u-\xi v|\,|Q|>1/2 .
$$
If $B^{h-1}>2^{n+1}$ then $|\xi-k/Q|<1/(2Q^2)$. By Legendre's continued fraction theorem, $k/Q$ must be a convergent of $\xi$. The Lean theorem [single_failure](Newton29.lean) includes the strict inequality and the separation for **all** competing integer pairs. The invocation of Legendre's classical theorem is on paper. At a given $m,x,\rho$, one can therefore check convergents for the exact square recovery $P^2=\alpha Q+m^2k$ and then verify the primitive part. Replacing $\alpha$ by $\alpha+t m^2$ shifts $k$ by $-tQ$ and $\xi$ by $-t$, giving exactly the same test.


## Proof of the real bound

Let $a,b$ denote the characteristic roots, $H=\max(|a|,|b|)$, and choose a primitive $\zeta$ minimizing $|a-\zeta b|$. Then $H^2\ge B$. For every other primitive $\eta$, the triangle inequality gives
$$
 H |\zeta-\eta| \le 2 |a-\eta b|.
$$
For the $|b|$ estimate subtract the two linear factors. For the $|a|$ estimate subtract $\eta(a-\zeta b)$ from $\zeta(a-\eta b)$. The product of distances from $\zeta$ to the other $n$th roots is $n$, by evaluating the derivative of $X^n-1$. Each nonprimitive root contributes at most two. Consequently
$$
 n H^{\varphi(n)-1}|a-\zeta b|
 \le 2^{n-1}\prod_{\eta\text{ primitive}} |a-\eta b|
 = 2^{n-1} L.
$$
The equality uses the [exact cyclotomic identification](Audit28.lean). The other factor $|a-\overline\zeta b|$ is at most $2H$. Multiplying and using $L\le nT$ gives
$$
 |P^2-\rho Q| B^h\le 2^n T.
$$
This works for real and nonreal characteristic roots, with arbitrary signs of $P,Q$. Because $Q$ is coprime to $U_n$, there are integers $\alpha,k$ with $P^2=\alpha Q+Tk$. Dividing by $T$ gives the claimed error. For a competing pair, use
$$
 1\le |kv-uQ|\le |k-\xi Q|\,|v|+|u-\xi v|\,|Q|.
$$
These steps are [close_exists, coefficient_lift, reduced_error](Rigidity29.lean) and [linear_gap](Newton29.lean).

## Why the local update is exact

Every prime dividing $m$ has first rank $n$, is prime to $nPQ$, and misses $U_{n-1}$. Scaling and the congruence $xP^2\equiv Q\pmod m$ show that $n u_{n-1}(x)$ is a unit modulo $m$ and hence modulo $m^2$. The [discriminant-cleared Taylor identity](Lift28.lean) based at $(P,xP^2)$, with increment $Q-xP^2$, gives
$$
 n u_{n-1}(x)(xP^2-Q)\equiv P^2(1-4x)u_n(x)\pmod{m^2}.
$$
The terms discarded are multiples of $U_n(P,Q)$, $(Q-xP^2)^2$, or $(Q-xP^2)U_n(P,xP^2)$. Each is divisible by $m^2$. Cancelling $P^2$ is legitimate even when $m$ contains repeated primes. This proves the update. [update_iff and update_unique](Newton29.lean) also work whenever $m^2\mid T$, without assuming failure. [inverse_update](Newton29.lean) shows that, for $m^2=T$, every inverse $\alpha$ of $z$ supplies the required integral $k$.

## A gap between two solutions

Suppose two distinct normalized ratios $P^2/Q$ and $R^2/S$ have the same primitive part $T$, the same residues modulo every prime of $T$, and the same approximating root $\rho$. If $B_1\le B_2$ are their ordered heights, then
$$
 B_2\ge B_1^h/2^{n+1}.
$$
Indeed [deep_lift](Rigidity29.lean) uses the prior uniqueness theorem at each full prime power to show $T\mid P^2 S-R^2Q$. Its absolute value is therefore at least $T$. The two real error bounds give at most $2^{n+1}TB_2/B_1^h$. This proves [branch_gap](Rigidity29.lean) without a lower bound on the radical of $T$.

## Independent audit and remaining obstruction

The full-depth lift and the real bound apply to general primitive parts. Failure supplies the special relation $T=m^2$, which makes one Newton update from the half-depth residue sufficient and imposes the integral square recovery. The real bound alone cannot detect parity of valuations. Also, $m$ and the root label are unknown, and the shifted real number depends on both. Holding $\rho$ fixed while varying $m$ does not give a gap between those different moduli. The surviving possibility is a single convergent with the exact square numerator and primitive part required above. This work neither produces such a point nor excludes it for every modulus.

## Separating an unknown modulus from the real test

There is also a useful alternative that **does not require enumerating the shifted real numbers**. [Fork29.lean](Fork29.lean) proves the following split for $B^{h-3}>2^{n+4}$, without any prior bound on $m$.

* If $T\le8B^2$, then $|P^2/Q-\rho|<1/(2Q^2)$. In this case $P^2/Q$ itself is a convergent of a real trace determined solely by $n$. This follows by substituting $T\le8B^2$ in the real estimate and using $|Q|\le B$. One can enumerate the ordinary convergents and check integer square recovery before calculating any primitive part.
* If $T>8B^2$, then $P^2/Q$ is uniquely determined among ratios $R^2/S$ of height at most $B$ by its residue modulo $T$. Indeed the determinant $P^2S-R^2Q$ is at most $8B^2$ in absolute value. Divisibility by the full $T$ forces equality. This branch still requires local data, including the value of $T$.

The first case uses exponent $h-3\ge2$, so this split becomes available at a finite height for every index above 30. The split also holds for admissible pairs with witnesses. Applying it to a failure adds $T=m^2$ and the Newton update on the second branch.

[Half-depth reconstruction](half-depth.md) rules out the smaller alternative at sufficiently large indices and shows when the first residue already identifies the ratio.
