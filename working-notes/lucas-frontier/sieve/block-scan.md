# A one-variable test using ordinary Jacobi symbols

**Proof draft.** At any index $n>12$ and for any admissible coefficients, one negative value certifies a witness. Conversely, if a witness exists, exactly half the nonzero tests are negative over a complete period. This is an exact reformulation. The period can be enormous and depends on the value we are studying. The open question is how to force a negative value without already assuming a witness.

![At a period of the test there are either no negative signs or exactly half among the nonzero values.](block-scan.svg)

## 1. The recipe

Use the definitions of the [block theorem](block-dichotomy.md). Let $q$ be the largest prime dividing $n$, $F=\mathbb Q(\zeta_q)^+$, $\xi=\zeta_q+\zeta_q^{-1}$. For $q=2$ use $F=\mathbb Q,\xi=-2$. Embed $F$ in $K$ using $\zeta_q=\zeta_n^{n/q}$. Let $B=N_{K/F}D_1$, with $D_1=P^2-Q(2+\eta_1)$. Write $B=b(\xi)$ with $b\in\mathbb Z[X]$.

For any integer $u\ge2$ put
$$
 A=1+8q(u-\xi),\qquad M=M_q(u)=N_{F/\mathbb Q}A,\qquad
 J(u)=\left(\frac{b(u+(8q)^{-1})}{M}\right).
$$
The inverse in the numerator is taken modulo $M$. The modulus is positive, odd and coprime to $q$, since all conjugates of $A$ are positive and $A\equiv1\bmod 8q$. If $f$ is the monic minimal polynomial of $\xi$, then $M=(8q)^{\deg f}f(u+1/(8q))$. Thus reduction at $u+(8q)^{-1}$ makes sense independently of the representative $b$. Neither $P,Q$ nor the other index factors enter the modulus.

For example, at $n=q$ one can take $b(X)=P^2-Q(2+X)$. At $n=pq$ with distinct odd primes $p<q$, use the monic polynomial quotient
$$
 \frac{T_p(X)-\xi}{X-\xi_{1/p}},\qquad
 T_j(v+v^{-1})=v^j+v^{-j}.
$$
Homogenize to degree $p-1$ and evaluate at $(P^2-2Q,Q)$. This gives $B$ by the block product in §3 of the linked note. For general $q\ge5$ the same operation uses the product of $(T_{n/(qd)}(X)-\xi_{1/d})^{\mu(d)}$ there. The negative powers cancel by the primitive-root factorization. **Divide the monic polynomials before evaluating at the coefficients** because the denominator value could be a nonunit. The [implementation](block_scan.py) works directly modulo $M$.

## 2. What the test measures

Let $R$ be the product of the distinct rational primes dividing $|C_n|$ other than $2,q$. For each $l\mid R$ set
$$
 t_l=T_{n/q}(P^2/Q-2)\pmod l,\qquad e_l=v_l(C_n).
$$
Then
$$
             J(u)=\prod_{l\mid R}\left(\frac{1+8q(u-t_l)}l\right)^{e_l}.       \tag{1}
$$
The Legendre symbol at zero is zero. We need no factorization of $C_n$ to compute the left side.

**Proof.** In $\mathcal O_F/(A)$ the element $\xi$ equals $u+(8q)^{-1}$. Since $\mathcal O_F=\mathbb Z[\xi]$ and the quotient has size $M$, it is precisely $\mathbb Z/M$. Thus the symbol of $B$ modulo the ideal $(A)$ is the ordinary Jacobi symbol in the recipe. In particular this also holds when $M$ is composite or not squarefree.

Apply quadratic Hilbert reciprocity over $F$ to $A,B$. At real places $A$ is positive. At places over two it is a square by Hensel lifting since $A\equiv1\bmod8$. At odd $q$ it is also a square because $A\equiv1\bmod q$. At any other odd place where exactly one argument has nonzero valuation the local symbol is the residue character of the unit to the valuation of the other argument. Consequently for coprime ideals the Jacobi symbol equals the product of the residue characters of $A$ at the places dividing $B$ away from $2q$, with multiplicity.

By the proof of the block theorem, above $l\mid R$ only one place divides $B$. It has degree one, valuation $e_l$, and $\xi$ reduces to $t_l$, since $\eta_1$ reduces to $P^2/Q-2$ at the place dividing $D_1$. This proves (1). A common divisor of $A,B$ is equivalent to one of these local numerators being zero, so the equality also holds in that case.

## 3. A dichotomy and its limit

Each $l\mid R$ excludes exactly one residue of $u$ and gives equally many positive and negative values before exponentiation among the other residues. The Chinese remainder theorem gives $\varphi(R)$ nonzero values per period of length $R$, with $R=1$ allowed. If no $e_l$ is odd, every nonzero value is positive. If any $e_l$ is odd, precisely $\varphi(R)/2$ are negative. By the order argument those odd exponents are exactly the witnesses.

The same identity shows why density alone cannot finish the proof. The assertion that the negative values have positive density **already implies the desired witness**. The proof of that density here assumes one exists.

Moreover no fixed finite list of parameters at any given $n>12$ suffices uniformly in $P,Q$. Take $P=1$ and a negative $Q$ divisible by all the moduli on the list. Then $B$ reduces to one at every test. To force a witness too, take a fresh prime $l\equiv1\bmod n$ avoiding those moduli, and a primitive $n$th root $v\bmod l$. Require
$$
                   Q\equiv v/(1+v)^2\bmod l .
$$
This is a simple zero of $C_n(1,Q)$ because the traces of primitive roots up to inversion are distinct and none equals $-2$. Choose a lift avoiding the unique zero modulo $l^2$. Dirichlet's theorem and CRT give the required prime and infinitely many such negative $Q$. The order argument gives a witness of exponent one, while every prescribed test is positive. This is a limitation of tests selected before the coefficients are known.

**A useful control.** If we work over the rationals instead, testing $C_n$ against the moduli $1+8qu$ already gives a similar dichotomy by ordinary quadratic reciprocity. So the existence of an exact character test is not the hard part. The reason to keep a nontrivial field is to vary the grouping of the factors, see individual conjugate reductions, and compare the tests with the quartic equations. We have no bound here that makes the search uniformly efficient.

## 4. Reproduction

At $n=607$ take $P=1$ and
$$
                   Q=-1422\cdot8\prod_{p\le607,\ p\ \mathrm{prime}}p .
$$
All factors have positive real signs and are local squares at all primes through 607 by lifting from one. Yet the test at $u=2$ is negative. Independently the recurrence gives $U_{607}\equiv105\cdot3643\bmod3643^2$ with no earlier zero modulo the prime 3643. It avoids $\Delta$.

Run `python3 audit_block.py` and `python3 block_scan.py` with SymPy. The latter compares 2,112 evaluations for $q\ge5$ with a computation from first appearances in $U$. There were 1,015 negatives, 18 zeros and three index instances without a witness. It also prints the first negative found for four sequences at each of 607, 667, 1155, 10125 and 1214. All twenty were found by $u=8$. This last observation supplies examples only. See the finite-list obstruction above.

This is an application of standard quadratic Hilbert reciprocity and the odd-place Hilbert symbol formula, as in Neukirch, *Algebraic Number Theory*, Chapter VI. The implementation and this arithmetic argument are outside the [Lean checks](block-dichotomy.md#5-checks-and-limits). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, testing and exposition.
