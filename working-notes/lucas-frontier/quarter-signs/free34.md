# Six displacements of one putative square

[Exact primitive part](audit27.md) · [Signs and height bound](signs33.md) · [Lean implications](Free34.lean)

## Result

Let $n>30$, $d=\varphi(n)/2$, and let $t$ count the distinct **odd** prime divisors of $n$. Write $H=\max(P^2,|Q|)$ for admissible integer coefficients and $\omega(a)$ for the number of distinct prime divisors of $|a|$, with $\omega(1)=0$. Assume $t\ge3$ and the [index correction](audit27.md) is one. For $u\ge4$ integral define
$$
 H_*(u)=5\left(4(64n^2)^{24u+6}\right)^{2(2u-1)d}.
$$

**Paper theorem.** If the odd-multiplicity rule fails and $H>H_*(4)$, then **each** of
$$
        Q,\quad P,\quad P^2-Q,\quad P^2-2Q,\quad P^2-3Q,\quad P^2-4Q
$$
has at least $1+\max(0,t-4)$ distinct prime divisors. For $H>H_*(2^{t+1})$ the bound becomes
$$
                 2^{1+\max(0,t-4)/2}-1 .
$$
For $Q$ and $P^2-4Q$ with real roots, replace $t-4$ by $t-2$ in these bounds. With $t$ odd primes all $1\bmod4$ the respective rank terms can be raised to $t-2$ and $t$.

This excludes an individual failure if a single displacement is too smooth, uniformly in the prime factorization and prime exponents. It requires no second failure, no rank hypothesis on a cyclotomic class group, no prescribed prime factors of the coefficients and no parity row. The height threshold is deliberately very large. For $t\ge3$ all the displacements are nonzero by admissibility and coprimality (at $P^2=2Q,3Q$ coprimality forces $|P|=1$). Distinct entries have no common prime above 3 by coprimality and subtraction.

## Six normalizations

Use $K=\mathbb Q(\zeta_n)^+$, $G=\operatorname{Gal}(K/\mathbb Q)$, $s=2+\zeta_n+\zeta_n^{-1}$ and $s_i=i(s)$ for $i\in G$. Put $F(X,Y)=\prod_i(X-s_iY)$.

For every $j=0,1,2,3,4$, $F(j,1)=1$. Indeed $j=2+\xi+\xi^{-1}$ for a root of unity of order $2,3,4,6,1$ respectively. The two factors of $j-s$ up to a root of unity are $1-\zeta_n/\xi$ and $1-\zeta_n\xi$, units since their orders retain at least two distinct prime factors above 3. Thus $F(j,1)=\pm1$. For any odd $p\mid n$ write $n=p^e h$. Here $h>2$ and reduction gives
$$
          F(X,Y)\equiv F_h(X,Y)^{\varphi(p^e)}\pmod p ,
$$
where $F_h$ denotes the analogous form at $h$. This follows by reducing the root labels, whose projection has constant fiber size $\varphi(p^e)$. Hence every nonzero value mod $p$ is one, proving the sign assertion. The same congruence implies $F(P^2,Q)=+m^2$ at a failure with correction one. Indeed every prime of $m$ is primitive and congruent to $\pm1\bmod n$ by the order of the root ratio over the prime field or its quadratic extension. Hence $m^2\equiv1\bmod p$.

For the first displacement use $a=Q$, $B=P^2$, $A_i=P^2-s_iQ$ and $\lambda_i=s_i$. For the five finite centers take
$$
 a=P^2-jQ,\quad B=Q,\quad
 A_i=(P^2-s_iQ)/(j-s_i),\quad\lambda_i=-1/(j-s_i).
$$
The displacement $a=P^2$ counts the same primes as $P$. In all six cases
$$
    A_i/B=1-\lambda_i a/B,\qquad \prod_i A_i=m^2 .
$$
Every $A_i$ has even valuations by the [one prime over each divisor argument](margin33.md) and the unit denominators. Every $\lambda_i$ is integral of house at most $U=4n^2$, since each nontrivial root difference above is at least $4/(6n)$ in absolute value. The $\lambda_i$ are distinct and nonzero, $\gcd(a,B)=1$ and $M=\max(|a|,|B|)\ge H/5$.

## Two homomorphisms from real quadratic characters

Take the binary vector space $X$ of real quadratic subfields with odd discriminant supported on $n$, including the trivial character. Equivalently take subsets of odd prime divisors whose product $D$ is $1\bmod4$, with symmetric difference. The discriminant character $\chi:G\to\mathbb F_2$ denotes the sign of the action on $\sqrt D$ in additive notation. This parametrization follows from the quadratic Gauss sum or quadratic conductor formula. Its dimension is $t$ or $t-1$.

For nonzero $\chi$ put $I_\chi=\{i:\chi(i)=1\}$ and $y_\chi=\prod_{i\in I_\chi} A_i$. It lies in $L_\chi=\mathbb Q(\sqrt D)$ and has norm $m^2$. Its ideal in $L_\chi$ is a square. Indeed every prime supporting it misses $n$ and so is unramified in $K$, and all the valuations upstairs are even.

Fix $b\in\{+1,-1\}$. Choose $u_\chi\in L_\chi^\times$ with
$$
    \frac{u_\chi'}{u_\chi}=\frac{b m}{y_\chi}.
$$
One choice is $y_\chi+bm$, replacing it by $\sqrt D$ when the sum vanishes. Put $C_{\chi,b}=u_\chi^2/y_\chi\in\mathbb Q^\times$. Its rational square class $f_b(\chi)$ is independent of the choice. It is supported only on the primes of $D$ and a possible sign by even valuations off ramification. Take $u_0=y_0=C_{0,b}=1$. Switching $b$ multiplies the class by $D$, since one can multiply $u_\chi$ by $\sqrt D$.

**The map $f_b$ is linear.** For $\chi,\psi$ set $\theta=\chi+\psi$, $Y=\prod_{i\in I_\chi\cap I_\psi} A_i$. Thus $y_\chi y_\psi=y_\theta Y^2$. The element
$$
            \frac{u_\chi u_\psi}{u_\theta Y}
$$
is rational. To check invariance under $\sigma\in G$, set $e_\chi=\chi(\sigma)$ and likewise for the other characters. The change in the numerator divided by the change in $u_\theta$ is
$$
        (bm)^{e_\chi+e_\psi-e_\theta}
        y_\chi^{-e_\chi}y_\psi^{-e_\psi}y_\theta^{e_\theta}.
$$
The exponent of $bm$ is even. This is exactly $\sigma(Y)/Y$, obtained by changing each membership bit $r$ to $r+e-2re$ in the integer identity $2\,1_{I_\chi\cap I_\psi}=1_{I_\chi}+1_{I_\psi}-1_{I_\theta}$. Squaring proves linearity.

Consequently at each odd prime coordinate the valuation bit of $f_b$ is either zero or the corresponding bit of $D$. Indeed the linear functional vanishes whenever the latter bit is zero. The choices for $b=+1,-1$ are complementary at every active coordinate. If $s_b=\dim\ker f_b$, the two ranks sum to at most $t+2$ including the two possible sign bits. Hence
$$
                  s_+ + s_- \ge 2\dim X-t-2.
$$
If all $A_i$ are positive, both sign bits disappear and the right side increases by two. This happens for real roots at the first center and at $j=4$.

## One pattern per rational place within each sign

For $\chi\in\ker f_b$, $v_\chi=u_\chi/\sqrt{C_{\chi,b}}$ belongs to $L_\chi$, with $v_\chi^2=y_\chi$ and $v_\chi'=bm/v_\chi$. The full-set square root is $m$. Select independent kernel characters and the full set. Their indicator vectors are independent since nontrivial linear combinations of the kernel characters take both bit values on $G$.

Use the [weighted sign theorem](signs33.md) on these rows and their binary span. The proof applies unchanged with $E=4$, $U=4n^2$ and possibly negative $B$ by using $|B|$ for absolute values. The square denominator there was used for integrality and normalization. Here every row has even size, since $4\mid d$ by $t\ge3$, and each nonconstant row has size $d/2$. Thus for each subset $I$ the normalization of a root is division by $B^{|I|/2}$, and multiplying back gives an algebraic integer. Roots for the basis can be chosen independently by flipping signs of individual roots using binary linear independence.

At the places of positive weight, compare each normalized root with the analytic branch of constant term one. Where the real comparison is outside the convergence range, use the trivial character as in the earlier argument. The full-set sign is the same at all places over one rational place, since the full polynomial and its normalized root are rational. Restrict to places with full-set sign $b$. **Each rational place there supplies only one pattern on $\ker f_b$.** Indeed an automorphism either preserves $I_\chi$ and its root or exchanges it with the complement. In the latter case it sends the normalized root $v$ to $b m/(B^{d/2}v)$. The analytic root $x$ is sent to the complementary branch, equal to the full analytic root divided by $x$. Their sign ratio is unchanged exactly because the full-set sign is $b$. Transitivity on places above a rational place proves the assertion, also at infinity. This argument would fail if both full-set signs were counted in one group.

## Counting and checks

The normalized mass of each branch is at least $(1-1/u)/2$. Every nonzero binary combination of its $s_b$ coordinates has signed mass within that branch bounded by $1/u$, since restriction is half the sum or difference of the corresponding row and its complement. Thus for $u=4$ both signs of every such combination have mass at least $1/16$. The occupied patterns span the binary affine space, requiring at least $s_b+1$ rational places. Otherwise their differences would lie in a proper linear subspace, annihilated by a nonzero linear functional. For $u=2^{t+1}$, $(2^{s_b}-1)/u<(1-1/u)/2$ and Walsh inversion forces every pattern, requiring $2^{s_b}$ places. Summing the two branches and allowing one place at infinity gives the stated bounds by arithmetic-geometric mean.

This conclusion survives independent replacement of $P,Q$ by a sampled Lucas pair $V_k,Q^k$ whenever the index is simultaneously lowered to $n/k$ with the same prime divisors. Indeed $\Phi_n(X,Y)=\Phi_{n/k}(X^k,Y^k)$ by comparing primitive roots, so the signed layer, correction and square test agree. The sampled pair stays coprime and nontorsion. The degree and height thresholds are then those at the smaller index, while the distinct prime count of $Q$ is unchanged.

**An index-only threshold for bounded support.** Write $n_0=\operatorname{rad}(n)$ and $k=n/n_0$. Evaluate $H_*(u)$ at $n_0$ and $d_0=\varphi(n_0)/2$. Suppose
$$
                k>\log_2 H_*(u;n_0).
$$
Then the corresponding necessary lower bound on $\omega(Q)$ holds for **every** coefficient height, provided $t\ge3$ and $g=1$. Indeed $H'=\max(V_k^2,|Q|^k)\ge2^k$ for $k\ge2$. For $|Q|\ge2$ this is immediate. For $Q=1$ admissibility gives $|P|\ge3$, hence a root of magnitude at least $(3+\sqrt5)/2$ and both roots of the same sign. For $Q=-1$ the larger magnitude is at least $\gamma=(1+\sqrt5)/2$ and $|V_k|\ge\gamma^k-\gamma^{-k}\ge2^{k/2}$ for $k\ge2$ by division by $2^{k/2}$ and monotonicity. For real roots the sampled roots remain real so the sharper $t-2$ bound applies.

One can even dispense with the coefficient-dependent correction test when $n/p^{v_p(n)}>p+1$ for every prime $p\mid n$. Indeed a correcting prime $p$ would force the order $n/p^{v_p(n)}$ of the reduced root of unity to divide $p-1$ or $p+1$ since its trace is rational over the prime field. In particular at any fixed radical containing $t\ge3$ odd primes this gives an eventual witness uniformly in **all** admissible pairs below the stated support bound as the minimum prime exponent grows. For instance the higher threshold with $t=12$ and real roots excludes all $Q$ with fewer than $63$ distinct prime factors, with no bound on $|Q|$ or $|P|$.

[Free34.lean](Free34.lean) checks the norm identity, the complementary branch sign calculation, branch bias and spread, and the full-coverage place count from the sign assumptions. The global argument including rationality of the character map and the number-field height estimates is on paper. The correction-one condition is essential to this proof. If $F=\pm g m^2$ with $g$ prime the quadratic subfield norm need not be square, so the two displayed homomorphisms need not exist. Even at correction one a sufficiently large input with many distinct prime divisors in all six displacements can still pass.
