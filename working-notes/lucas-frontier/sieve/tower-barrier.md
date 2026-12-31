# All proper-divisor Jacobi tests can pass together

Proof draft for independent review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex contributed to the argument. This limits what a particular method can prove about Granville’s conjecture.

Fix coprime nonzero integers P,Q with nontorsion characteristic-root ratio, roots a,b of X²−PX+Q, and the Lucas sequences $U_j=(a^j-b^j)/(a-b)$, $V_j=a^j+b^j$. Write $\Delta=P^2-4Q$.  Real and nonreal roots are both allowed. Fix H≥3, a finite list D of positive integers containing H, any finite set S of rational primes and any E≥2. For an odd prime q larger than all the fixed data, put
$$
 A_{d,j}=C_{d q^j}=\Phi_{d q^j}(a,b),\qquad d\in D,\quad 1\le j\le E.
$$

**Claim.** There exists a subfamily of primes q of positive relative density passing the following simultaneous tests, for **every** target $Z=A_{H,j}$ with $2\le j\le E$.

1. Z is positive and a local square at all primes in S, and at every prime dividing any of the fixed terms $U_d,V_d$ with $d\in D$. In fact $Z\equiv1\pmod8$.
2. Z is a local square at **every** prime dividing any $A_{d,i}$ with $1\le i<j$, including $d=H$. This is a prime-by-prime test on moving Lucas numbers of exponential size.
3. For $d\ne H$ the moving, same-height factors $A_{d,j}$ are positive odd, coprime to Z, and
$$
                   (Z/A_{d,j})=(A_{d,j}/Z)=1
$$
in Jacobi notation. This last claim is an aggregate statement. It need not give a square modulo each separate prime divisor of a same-height factor.
4. Nevertheless the term at each target index has a prime outside the discriminant occurring there for the first time with odd valuation, by the density-one result for a moving prime with fixed cofactor ([moving prime](moving-prime.md)). This last input is separate from the elementary arithmetic and equidistribution used in 1–3.

For all proper-divisor tests, take D to contain **every divisor of 2H**. The factorization $U_r=\prod_{c\mid r,c>1} C_c$ and $V_r=U_{2r}/U_r$ gives both Jacobi directions against absolute odd parts of all $U_r,V_r$ for $r\mid Hq^j$, omitting factors containing Z itself. Remove Z from $U_{Hq^j}$ itself. In particular if $r=Hq^j/2$ is integral, $V_r$ contains Z, so remove Z before testing. Factors at height zero can be included directly (adjoin the prime factors of all fixed $C_c$ with $c>1$ to S). One can prescribe arbitrarily many additional fixed cofactors. Taking H squarefree and j=2 puts $n=Hq^2$ inside $t\le m^3$, with $m=Hq,t=q$. H may itself grow by diagonal selection, with no uniform density assertion. The prime q can be much larger than H.

![Three types of arithmetic test on moving divisors](tower-barrier.svg)

## Choosing the primes

Use $B_d(u)=\Phi_d(a^u,b^u)$ for $d\ge2$ and $B_1(u)=U_u$. For $u=q^{i-1}$,
$$
                 A_{d,i}=B_d(qu)/B_d(u)
$$
by cyclotomic factorization. At $d\ge3$ write
$$
 X_u=(a/b)^u+(b/a)^u,\quad c_d=\varphi(d)/2,\quad
 B_d(u)=Q^{u c_d}F_d(X_u)
$$
where $F_d$ is the monic minimal polynomial of $\eta_d=\zeta_d+\zeta_d^{-1}$. For use below put $\eta_1=2,\eta_2=-2$.

Enlarge S to include primes of $2P Q\Delta$, the fixed indices, nonzero fixed values $B_d(1)$ and $U_d,V_d$, and the norms of $F_H(\eta_d)$ for $d\ne H$. Choose q congruent to 1 modulo 8, modulo every $2d$, and modulo a sufficiently large fixed integer, as follows.

* At each prime of S not dividing Q, both roots are local units. Make all $a^{q^i},b^{q^i}$ arbitrarily close to $a,b$ at these places by making q congruent to one modulo a fixed multiple of their orders modulo suitable prime ideal powers. Include i=0 in these approximations. Thus all $A_{d,i}$ are as close to 1 as needed. For $d\ge3$ the same holds for
$$
        W_{d,i}=\frac{X_{q^i}-\eta_d}{X_{q^{i-1}}-\eta_d}
$$
at every place above those primes. The fixed denominators are nonzero by nontorsion. In particular W is locally square there.
* At a prime of Q one root is a unit and the other is small. For $i\ge2$ both input powers tend to infinity. The dominant terms of the B quotients give a unit raised to an even power, times a factor tending to one. This includes $d=1,2$ by the sum and difference of the roots, exchanging them if needed. The roots lie in the rational local field since they are distinct modulo this prime. Impose also $q\equiv1$ modulo the residue unit order, and modulo 8 at two. Thus $A_{d,i}$ is 1 modulo each such odd prime and modulo eight at two. The dominant terms of W give the same square conclusion, allowing a negative valuation as the exponent difference is even.
* For real roots the signs of $B_d(q^i)$ are fixed by the dominant real root and odd exponents. All $X_{q^i}$ lie on the same side of $[-2,2]$. For nonreal roots choose the phases $q^i\arg(a)$ arbitrarily close to $\arg(a)$ modulo $2\pi$ simultaneously for $1\le i\le E$. Thus all A are positive and all W are totally positive. This choice has positive relative density in the prescribed progression by the classical equidistribution theorem for polynomials on the primes with irrational leading coefficient, applied by Weyl's criterion and additive character orthogonality. Indeed the leading nonconstant coefficient of every nonzero integral combination of the phases divided by $2\pi$ is irrational, even after adding a rational linear phase. Here one can use the polynomial version of Vinogradov's theorem due to Hua. Only fixed progressions and finite E are involved.

For all sufficiently large q the primes of $A_{d,i}$ have exact rank $d q^i$. Indeed at a non-index prime this is cyclotomic reduction. At a prime dividing d the required order would be divisible by q and cannot divide that fixed prime plus or minus one. At q it would equal d, excluded by $q\nmid U_d$ for large q (for $d=1$ exclude $q\mid\Delta$ separately). No prime of Q divides these factors. In particular different factors are coprime and all their prime divisors tend to infinity. The prime q itself is harmless as a local test on Z: $B_H(q^j)\equiv B_H(q^{j-1})\not\equiv0\pmod q$ by Frobenius.

## Lower levels, one prime at a time

Fix $u=q^{j-1}$ and a prime $l\mid A_{d,i}$ with $1\le i<j$. Then $x=(a/b)^u$ reduces to order d. In $Z=B_H(qu)/B_H(u)$ remove the common homogeneous factor $b^{u(q-1)\varphi(H)}$. It is a square in the rational residue field: since $q\equiv1\pmod{2d}$, $b^{u(q-1)}=Q^{u(q-1)/2}$ there, with even exponent. The remaining polynomial $\Phi_H(X^q)/\Phi_H(X)$ at x gives 1 if $d\ne H$, and q if $d=H$ by cancellation or differentiation at a simple root. But $l\equiv\pm1\pmod q$ by the order condition, so $(q/l)=(l/q)=1$ by $q\equiv1\pmod4$. This proves the prime-by-prime assertion. The same argument gives a square for $A_{d,j}$ at every prime of $A_{H,i}$ if $d\ne H$, now also using $(X^q-1)/(X-1)$ at d=1.

## The same-height tests

Fix $d\ne H$, $A=A_{d,j}$. First
$$
                     (B_H(u)/A)=1 .
$$
Indeed $B_H(u)=B_H(1)\prod_{1\le i<j}A_{H,i}$. The preceding argument handles all the moving factors by reciprocity, as A is positive and 1 modulo eight. The fixed factor follows from the choice of S, including the supplements at two and $-1$.

It remains to check $(B_H(qu)/A)=1$. For $d=1,2$ every prime of A sets $X_{qu}=\eta_d$ in its residue field. Thus $B_H(qu)$ has the square class of the fixed integer $Q^{c_H}F_H(\eta_d)$ at those primes. Its Jacobi symbol is one by reciprocity and our choice of S.

For $d\ge3$ work in $L=\mathbb Q(\eta_d)$ with the constant $J=Q^{c_H}F_H(\eta_d)$. Apply quadratic Hilbert reciprocity to $J,W_{d,j}$. At all places over S and at the real places W is square. Elsewhere J is a unit and W is integral. Indeed $X_{qu}=L_q(X_u)$ with $L_q(z+1/z)=z^q+z^{-q}$ and $L_q(\eta_d)=\eta_d$. Hence W is a polynomial in $X_u$ integral away from Q, and
$$
             N_{L/\mathbb Q} W_{d,j}=A Q^{-u(q-1)c_d}.
$$
At a prime of W outside S we have $\eta_d=X_{qu}$ in the residue field, so the local quadratic residue symbol of J equals that of the rational integer $B_H(qu)$ there. Passing from a rational residue field to a residue extension of degree f raises the quadratic symbol to the power f. The product of these local symbols with their valuation multiplicities is therefore exactly $(B_H(qu)/A)$. Hilbert reciprocity makes this product one, as required.

## Scope

This is a fixed-sequence obstruction to an entire class of universal proofs by combining Jacobi tests at divisors. It does not control individual prime factors at the same height, archimedean sign comparisons at all embeddings of a growing field, or tests involving a further cofactor chosen after seeing q. The existing fixed-list constructions in [finite tests](finite-tests.md) and [local limits](local-limits.md) vary coefficients or impose only fixed finite tests. Here the coefficients are fixed, and the moving lower-level tests work even before aggregating their primes.

**Diagnostics.** The accompanying [Python script](audit_tower_barrier.py) checks primes of the fixed U and V terms, exact congruences and Jacobi symbols for H=3, j=2, q=73 and D={1,2,3,6} (four lower and three other top factors). The real pair (1,-8) yields an 18,436-bit target, and the nonreal pair (151,22800) a 76,097-bit target. These checks do not prove positive density.
