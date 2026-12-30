# Eliminating a returning prime by testing both neighbors of an auxiliary prime

**Proof draft for review.** Let $P,Q$ be coprime nonzero integers with nontorsion ratio of the roots $\alpha,\beta$ of $X^2-PX+Q$. In $U_0=0,U_1=1,U_{i+2}=PU_{i+1}-QU_i$, a witness at $n$ is a prime outside $P^2-4Q$ that first divides there and has odd valuation.

**Application.** Suppose $Q\equiv2\bmod4$. Take
$$
 n=2^c p_1^{a_1}\cdots p_k^{a_k},\qquad
 c\ge0,\quad k\ge2,\quad a_i\ge2,
$$
with distinct odd primes, largest $q$. A witness exists if $q\le11$, or $q\not\equiv\pm1\bmod8$, or **any one of $3,5,7,11$ is a quadratic nonresidue modulo $q$**. No upper bound on $k$, the primes or their exponents is required.

Among the 960 reduced residue classes modulo 9240 satisfying the previous restriction $q\equiv\pm1\bmod8$, the four tests leave 60. This counts residue classes only. The classes are not equiprobable after imposing a particular earlier index, and surviving the filter gives no evidence of an actual failure.

![The four tests halve the number of surviving congruence classes at each step](return-filter.svg)

For example $q=141961$ is prime and $q-1=840\cdot13^2$. The old divisibility and mod-eight tests permit a return at $13^2q^b$ for $b\ge2$. The first three symbols are positive, but $(11/q)=-1$. Thus the new test works at every $2^c13^a q^b$ with $a,b\ge2$, $c\ge0$.

## 1. A criterion independent of the coefficients

Write $n=Hq^b$ with $b\ge1$, $q$ prime, $q\nmid H$ and $H>2$. Put $\epsilon=(-1)^{(q-1)/2}$ and $q^*=\epsilon q$. The only arithmetic hypothesis needed in this section is
$$
 C_n=\Phi_n(\alpha,\beta)=q^* z^2,\qquad z\in\mathbb Z\setminus\{0\}.
$$
Here $\Phi$ is homogeneous. This hypothesis may also arise in other coefficient classes.

Let $\ell$ be an odd prime less than $q$. If $\ell\nmid H$ and $H$ divides neither $\ell-1$ nor $\ell+1$, the following implication holds.
$$
 q\equiv\pm1\bmod(\ell-1),\quad q\equiv\pm1\bmod(\ell+1)
 \quad\Longrightarrow\quad (\ell/q)=1 .
$$
The signs can differ. If instead $\ell\mid H$ and $H\mid q-\epsilon$, the conclusion is immediate since $q^*\equiv1\bmod\ell$.

To prove the implication, if $\ell\mid Q$ then $C_n\equiv P^{\varphi(n)}\bmod\ell$ is a nonzero square. Otherwise put $\gamma=\alpha/\beta$ in the residue field. Frobenius fixes or exchanges the two roots, so $\gamma$ has order dividing one of $\ell-1,\ell+1$. This includes equal or opposite roots.

Use the integral trace polynomial $R_j$ defined for $j>2$ by
$$
 R_j(x+x^{-1})=x^{-\varphi(j)/2}\Phi_j(x,1).
$$
Its integrality follows by pairing inverse powers in the reciprocal polynomial. Put $w=\gamma^{q^{b-1}}$. Factoring the cyclotomic quotient gives
$$
 C_n=Q^{\varphi(n)/2}\,
 \frac{R_H(w^q+w^{-q})}{R_H(w+w^{-1})}.
$$
Here the equality is in the residue field. The denominator cannot vanish because $\ell\nmid H$ and the order of $w$ cannot be $H$. The quotient is one since $w^q=w^{\pm1}$. The exponent $\varphi(n)/2$ is even since both $\varphi(H)$ and $\varphi(q^b)$ are even. Hence $C_n$ is a nonzero square modulo $\ell$, so quadratic reciprocity gives $(\ell/q)=(q^*/\ell)=1$.

## 2. The four tests

Assume $q>11$, $q^*\equiv1\bmod8$ and $H\mid q-\epsilon$. Suppose $H>12$ or an odd prime square divides $H$. Either condition prevents $H$ from dividing any of the neighbors of $3,5,7,11$. Apply §1, using its immediate case whenever $\ell\mid H$.

| $\ell$ | Neighbor moduli | Reason the tests hold |
|---|---|---|
| 3 | 2, 4 | $q$ odd |
| 5 | 4, 6 | $q$ prime above 11 |
| 7 | 6, 8 | $q\equiv\pm1\bmod8$ |
| 11 | 10, 12 | The first two rows and $q^*\equiv1\bmod4$ |

For the last row, $(3/q)=1$ gives $q^*\equiv1\bmod3$, hence $q^*\equiv1\bmod12$. Also $(5/q)=1$ gives $q\equiv\pm1\bmod5$, hence $q\equiv\pm1\bmod10$. The Chinese remainder theorem gives the class counts in the illustration.

For the application, use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots. For nonreal roots [the squareful proof draft](squareful.md) excludes signed squares. Its order argument leaves $C_n=q^* z^2$ with $q^*\equiv1\bmod8$ since $C_n\equiv1\bmod8$. The [return calculation](two-routes.md#1-which-primes-can-return) gives $H\mid q-\epsilon$. In detail every prime of $-\Delta=4Q-P^2$ sees a square by the equal-root calculation since $\Phi_n(1,1)=1$. No such prime is $q$. Thus $(-\Delta/q)=1$ by reciprocity, and the Frobenius sign is $(-1/q)$. The reduced ratio has order $H$, giving the divisibility. As $H$ contains an odd prime square it divides neither neighbor of any $q\le11$. Otherwise §2 applies.

This also restricts the odd old-valuation branch for arbitrary multiplicities whenever the same signed square class and divisibility hold with $H>12$. Without an independent exclusion of signed squares, that branch restriction alone does not imply a witness.

## 3. Combining different primes in the index

Keep only the arithmetic hypothesis in §1. Let $L$ be either $\ell-1$ or $\ell+1$. Choose a subset $S$ of the primes in $n$ coprime to $L$, reserving at least one prime $r>\ell+1$ dividing $n$ outside $S$. In the binary group algebra of $G_L=(\mathbb Z/L)^\times/\{\pm1\}$ test whether
$$
                     \prod_{p\in S}(1+[p])=0 .
$$
If this succeeds for **both** $L$, using potentially different subsets and reserved primes, then $(\ell/q)=1$. In particular one factor congruent to either sign of one suffices in each test. Several factors can also force cancellation even when no individual factor does.

Indeed suppose $\ell\nmid Q$ and take the neighbor $L$ divisible by the order of $\gamma$. Write $s=\prod_{p\in S}p$, $N=n/\prod_{p\in S}p^{v_p(n)}$, $t=n/(Ns)$. For $e\mid s$ put $x_e=\gamma^{te}+\gamma^{-te}$. Cyclotomic factorization as in §1 gives
$$
 C_n=Q^{\varphi(n)/2}\prod_{e\mid s}R_N(x_e)^{\mu(s/e)}.
$$
To see this, start with $\Phi_{Ns}(X,1)=\prod_{e\mid s}\Phi_N(X^e,1)^{\mu(s/e)}$, substitute $X=\gamma^t$ and center the powers, using $\sum_{e\mid s} e\mu(s/e)=\varphi(s)$. All trace values lie in the prime field by Frobenius. None vanishes because the order required in characteristic $\ell$ would be $N/\ell^{v_\ell(N)}$, divisible by $r>\ell+1$. The product test says that for every class up to sign, the number of divisors $e$ in that class is even. Equal classes give equal trace arguments. Their signed multiplicities therefore sum to even integers, proving the square claim. As before, $\ell\mid Q$ is immediate.

**Example at 31.** If at least eight other distinct primes greater than five divide $H$ and $q>32$, then $(31/q)=1$. Reserve $q$. Both neighbor groups have order a power of two, respectively 4 and 8. In the binary group algebra of an abelian 2-group of size $D$, any $D$ factors $1+[p]$ have zero product. Indeed, decompose the group into cyclic factors of orders $d_i$. With variables $X_i=1+[g_i]$ for generators $g_i$ we have $X_i^{d_i}=0$. Every factor has zero constant term in these variables, and $\sum_i(d_i-1)\le D-1$. Thus the claimed product vanishes. The same proof works in the subgroup generated by the selected classes when it has 2-power order.

## Checks and scope

Run `python3 audit_return_filter.py` with SymPy. It checks the four congruence counts, the example, all products of the specified lengths at the two neighbor groups of 31, and sample trace calculations. No density of actual failures or unconditional exclusion of all returns is claimed.

The [earlier quartic-return draft](quartic-return.md) already used 3, 5 and 7 under its own hypotheses. The square-class principle also appears in [the divisor-angle argument](divisor-angle.md). The purpose here is to package the two neighbor moduli together, iterate the constraints through 11 and combine index primes before testing the residue. See [the later Lean checks](neighbor-compression.md#what-lean-checks) for local implications. No literature priority is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.
