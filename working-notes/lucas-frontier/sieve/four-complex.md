# A factor of four and two neighboring indices

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$ and put
$$
 U_0=0,\quad U_1=1,\quad U_{r+2}=P U_{r+1}-Q U_r,\qquad
 \Delta=P^2-4Q.
$$
A witness at $n$ is a prime outside $\Delta$ dividing $U_n$ to odd valuation and dividing no earlier positive-index term.

**Claim.** For every odd squarefree $m$ with at least two distinct prime factors, there is a witness at each indicated index.

| Condition | Indices |
|---|---|
| $Q\equiv4\pmod8$ | $m,2m$ |
| $Q\equiv2\pmod4$ | $4m$ |

Both real and complex roots are allowed. The [real-root congruence argument](squarefree-signs.md) already covers the first row for real roots. The new feature here is the treatment of complex roots with no threshold or angle restriction. The second row complements the [squarefree argument](squarefree-complete.md) in that family.

**Idea.** If there is no witness, the last cyclotomic factor has to be a signed prime times a square. This prime sees two as a nonsquare but sees every prime factor of three nearby Lucas values as a square. For complex roots, the signs of those values matter. A single addition identity rules out the only sign reversal that could make the symbols consistent.

![At index 33, a negative U5 and a positive V5 force V6 to be positive. Failure would require it negative.](four-complex.svg)

## 1. The old prime would have to see two as a nonsquare

We prove the first row. Take $P>0$ by alternating signs. Write $\alpha,\beta$ for the roots of $X^2-PX+Q$, $\gamma=\alpha/\beta$ and $V_r=\alpha^r+\beta^r$. The ratio has infinite order since its trace $P^2/Q-2$ is rational and nonintegral. In particular $U_r,V_r$ are nonzero, and both are odd for $r\ge1$ by the recurrence. Put $n=m$ or $2m$, $q$ the largest prime of $m$, $H=n/q>2$ and
$$
 C=\beta^{\varphi(n)}\Phi_n(\gamma).
$$
This is an integer by symmetry and integrality, and $4\mid\varphi(n)$.

We have $C\equiv5\pmod8$. Indeed the roots can be taken modulo eight as $P-4,4$ since their product is $4\bmod8$. Evaluate the homogeneous polynomial with the odd root factored out. Its even-to-odd ratio is $4\bmod8$. The odd root raised to the totient contributes 1, while the constant and linear terms of $\Phi_n$ contribute $1-4\mu(n)\equiv5\bmod8$ since $n$ is squarefree.

Suppose there is no witness. Any prime $\ell\mid C$ avoids $Q$, by reduction with one vanishing root. The order of $\gamma$ in the residue field is $n$ if $\ell\nmid n$ and $n/\ell$ otherwise, by cyclotomic reduction. Both orders exceed two, so the roots remain distinct and the order divides $\ell-1$ or $\ell+1$ by Frobenius. Thus $\ell\mid n$ is possible only for $\ell=q$, since $C$ is odd and neither neighbor of a smaller odd prime is divisible by $q$. A prime away from $n$ is primitive outside $\Delta$ and has unchanged valuation in $U_n$ by the cyclotomic factorization. Its valuation must be even.

Neither sign of an odd square is $5\bmod8$. Consequently, with $e=(-1/q)$ in Legendre notation,
$$
 C=e q y^2,\quad e q\equiv5\pmod8,\quad (2/q)=-1. \tag{1}
$$
The sign follows by reduction modulo four. Also $\gamma$ has order $H$ modulo $q$, so $q\nmid PQ\Delta$.

## 2. Which numbers have only square prime factors modulo q?

Whenever $C$ is a nonzero square modulo an odd prime $\ell$, (1) and quadratic reciprocity give
$$
 (\ell/q)=(e q/\ell)=1. \tag{2}
$$
In particular this holds at every odd prime of $P Q\Delta$. At a prime of $Q$ the residue is $P^{\varphi(n)}$. At the other primes the ratio reduces to $-1$ or $1$, and $\Phi_n(\pm1)=1$ since $n$ is squarefree with at least two odd prime factors. The remaining term $\beta^{\varphi(n)}$ is a nonzero square since $\beta^2$ lies in the prime field and $4\mid\varphi(n)$.

For real roots $C>0$ by pairing conjugate primitive roots of unity in its defining product, so $e=1$. For complex roots $\Delta<0$ and $Q>0$. In either case (2), the oddness of $\Delta$ and $v_2(Q)=2$ give
$$
 (P/q)=(Q/q)=1,\qquad (\Delta/q)=e.
$$
Set $j=(q-e)/2$, $k=(q+e)/2$. Then $H\mid j$. Indeed $\gamma=\alpha^2/Q$, so $\gamma^j=1$ modulo $q$ by $\alpha^{q-1}=1$ in the split case and $\alpha^{q+1}=Q$ in the nonsplit case, using $(Q/q)=1$.

**Additional primes.** Every prime of $H$ other than two satisfies (2) directly since $e q\equiv1\bmod H$. For any odd $\ell\nmid qHQ$ where the reduced order divides $q-1$ or $q+1$ and differs from $H$, we again have (2). In fact
$$
 C=\beta^{(q-1)\varphi(H)}
 \frac{\Phi_H(\gamma^q)}{\Phi_H(\gamma)}
 \equiv Q^{\varphi(n)/2}\pmod\ell .
$$
The denominator is nonzero. If $\gamma^q=\gamma$, the quotient is one. If $\gamma^q=\gamma^{-1}$ it is $\gamma^{-\varphi(H)}$. In the two cases use $\gamma^{(q-1)\varphi(H)/2}=1$ or $\gamma^{(q+1)\varphi(H)/2}=1$, respectively. The displayed residue is a square. This is the quotient test of [the discriminant argument](sqfree.md#3-testing-more-integers) with the opposite signed prime.

Apply this to the three odd integers
$$
 V_j,\qquad V_k,\qquad U_k.
$$
Every prime factor of their absolute values is a square modulo $q$. Indeed at a prime of $V_j$ the ratio has $j$th power $-1$, so its order divides $2j$ and cannot equal $H$. At primes of $V_k,U_k$ the order divides $2k$, and $H\mid j$ with $\gcd(j,k)=1$ and $H>2$ rules out order $H$. In particular none of these primes is $q$.

## 3. The contradiction at adjacent indices

Write $W=\alpha^j=\beta^j$ in the residue field at $q$. This common nonzero value belongs to $\mathbb F_q$ since Frobenius permutes the two roots.

If $e=1$, then $k=j+1$, so $V_j=2W$ and $V_k=PW$ modulo $q$. Both have symbol one even if negative, since $(-1/q)=1$. Their quotient would force $(2/q)=1$, contradicting (1).

If $e=-1$, the roots are complex and $k=j-1$. Now
$$
 V_j\equiv2W,\qquad V_k\equiv PW/Q,\qquad U_k\equiv-W/Q\pmod q .
$$
The symbol of each integer equals its sign by §2. Thus $V_j$ and $U_k$ have the same sign, opposite to $V_k$. But
$$
 2V_j=P V_k+\Delta U_k .
$$
Since $P>0$ and $\Delta<0$, both summands have the sign of $V_k$. This contradiction finishes the first row.

For example, at $P=3,Q=20,n=33$ the prime $11$ really does return from index $3$. Here $U_5=-59$, $V_5=3543$ and $V_6=7409$. The last value is positive but a nonsquare modulo 11, so its prime factors cannot all satisfy (2).

## 4. Returning to the second row

When $Q\equiv2\bmod4$, sample at stride two. The new coefficients $P'=P^2-2Q$, $Q'=Q^2$ are coprime with $Q'\equiv4\bmod8$. The first row gives a witness at $2m$ for the sample. The [sampling identity](index-reduction.md#what-changes-under-sampling) carries the same witness with unchanged valuation to $4m$ in the original sequence. Indeed the sampled discriminant is $P^2\Delta$, the quotient is $U_{2i}/P$, and an original first index $d$ with $d/\gcd(d,2)=2m$ must equal $4m$.

**Checks and scope.** Run `python3 -B audit_four_complex.py`. The script uses the original recurrence, stripping the discriminant and earlier factors by gcd against the maximal proper divisor terms. The first-occurrence divisibility law justifies these gcds. It verified 17,052 instances across both rows, including 5,568 with complex roots. This finite test is independent of the neighboring-index proof. Prime $m$ is outside this argument, as are higher multiplicities in $m$. The [partial Lean proof](four-neighbors.md) checks the contradiction given the residue tests and verifies the sampling implication. The [Lean residue calculation](cyclotomic-chain.md) proves the mod-eight test, the neighboring residues away from the earlier index, and further conditional implications. The reduction from failure of a witness still has unformalized steps. No priority claim is made.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and checks.
