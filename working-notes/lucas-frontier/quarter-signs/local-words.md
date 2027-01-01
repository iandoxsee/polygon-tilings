# Finite local tests for an infinite set of indices

[Supply of tests and coefficient density](local-supply.md) · [Checker](check_local_words.py) · [Log](local-word-checks.txt)

**Paper proof for review.** Use the usual integer Lucas sequence $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$ for coprime nonzero $P,Q$ with nontorsion root ratio. A witness at $n$ first divides at $n$, misses $P^2-4Q$, and has odd valuation. The starting index below is 31.

**Main claim.** Fix $\epsilon>0$ and any finite set $T$ of primes. For a proportion tending to one of the eligible signed pairs in $|P|,|Q|\le B$ as $B\to\infty$, there exists a set of primes $\mathcal A$ such that

* $T\subseteq\mathcal A$ and its relative density among the primes is greater than $1-\epsilon$,
* **every $n>30$ made up of primes in $\mathcal A$ has a witness**, with no restriction on the number of factors or any exponents.

The same conclusion holds on either fixed nonzero coefficient line, with the fixed coefficient independent of $B$. Both real and nonreal roots are included. The proof gives finite congruence certificates and uses no GRH. In particular there are positive-density congruence families of pairs sharing one and the same $\mathcal A$.

Choose $T,\epsilon$ **before** taking the density in the coefficients. The prime set can depend on the sequence. For any one finite certificate here, the integers supported on its prime set have natural density zero, since the excluded primes contain an arithmetic progression of positive prime density. Neither Granville's eventual assertion nor the universal cutoff follows. The new feature relative to [the order argument](rough-order.md) is a single set of allowed primes with no largest prime, together with the freedom to combine them arbitrarily.

## 1. Only one possible twist

Let $C_n=\Phi_n(\alpha,\beta)$ be the homogeneous cyclotomic factor at the roots of $X^2-PX+Q$. A failure at $n>30$ requires
$$
                   C_n=\pm y^2\quad\text{or}\quad C_n=\pm q y^2,       \tag{1}
$$
with $q$ a prime of $n$. The sign may be negative for nonreal roots.

Here are the details, following the [block calculation](../sieve/block-dichotomy.md). A prime $l$ of $C_n$ avoids $Q$. The reduced ratio has order $n/l^{v_l(n)}$ by reducing the cyclotomic polynomial. This divides $l-1$ or $l+1$ by Frobenius, even when the order is 1. Off the index the order is $n$, so the prime avoids the discriminant, first occurs at $n$ and has the same valuation in $U_n$. Thus those exponents are even under failure. An odd prime of the index dividing $C_n$ must be the largest prime of the index, since no larger prime divides $l\pm1$. If 2 divides both $n$ and $C_n$, the odd part is 1 or 3. In the latter case 3 cannot divide $C_n$ too, since $n/3>4$. This proves (1), including the power of two case. No assertion about the exact valuation at a returning prime is required.

## 2. Encoding all exponents

Fix an odd prime power $M=L^b$, $b\ge2$, and put $G=(\mathbb Z/M)^\times/\{\pm1\}$. Use only $n>30$ coprime to $M$. An auxiliary prime $l\equiv1\pmod{4M}$ with $l\nmid Q$ and an element $g$ of order $M$ modulo $l$ give a test if
$$
                       P^2 g=Q(1+g)^2\pmod l.                         \tag{2}
$$
Indeed the two roots modulo $l$ are $g\beta,\beta$, with $\beta=P/(1+g)\ne0$. Define $f_l(a)$ as the nonsquare bit of $1-g^a$. This is well defined on $G$ since $-1$ and $g$ are squares. The choice between $g$ and $1/g$ has no effect.

In the binary group algebra of $G$ let $[a]$ denote the basis element at $a$ and write $R=\operatorname{rad}(n)$. Form
$$
                v_n=[n/R]\prod_{p\mid n}(1+[p]).
$$
It has even coefficient sum. The quadratic character bit of $C_n$ modulo $l$ is exactly
$$
                             \langle f_l,v_n\rangle.                   \tag{3}
$$
In fact $C_n=\beta^{\varphi(n)}\Phi_n(g)$ modulo $l$, with a square prefactor. Expand the cyclotomic polynomial by Möbius inversion. Every factor is nonzero since $M\nmid n$, inverse factors give the same bit, and the signs in $g^a-1$ do not matter. Thus repeated powers in $n$ merely translate the vector. Constants in the word $f_l$ do not matter either.

Project $G$ onto its cyclic quotient of order $N=L^{b-1}$ and denote this map by $\pi$. Its kernel is the image of the roots of $x^{L-1}=1\bmod M$. Suppose every prime $p\mid n$ satisfies
$$
                  p\ne L,\qquad p^{L-1}\ne1\pmod M.                 \tag{4}
$$
Evaluating the projected $v_n$ at **any** primitive $N$th root in the algebraic closure of the binary field gives a nonzero value. Every factor is nonzero by faithfulness. This works for any number of prime factors.

## 3. From local signs to a common set of primes

Use a finite set of tests with the following separation property. For every even vector $v$ whose projection is nonzero at all primitive $N$th roots, some $\langle f_l,v\rangle$ is 1. This is finite linear algebra. [The supply argument](local-supply.md) proves existence for large enough $b$ and typical coefficients.

To deal with the twist in (1), choose also $k+1$ **distinct** tests with identical words modulo constants. A single test can occur in both groups. Require all tests to see the primes of $T\cup\{2\}$ as nonzero squares, and arrange (4) on this prescribed set. Start with primes satisfying (4), omitting all auxiliary primes. For the full set of distinct tests $l_1,\ldots,l_d$, let $W$ be the image of the even vectors under the map of all pairings (3). To form $\mathcal A$, further exclude exactly those primes whose vector of Legendre bits lies in $W\setminus\{0\}$. Thus the zero vector is always allowed among the starting primes. Since $k+1$ output coordinates agree on $W$, its codimension is at least $k$. By CRT and the prime number theorem for fixed progressions, the extra loss in relative prime density is at most $2^{-k}$. The loss from (4) is $1/N$, apart from the single prime $L$. Consequently
$$
              T\cup\{2\}\subseteq\mathcal A,\qquad
              \operatorname{dens}_{\rm primes}(\mathcal A)\ge1-1/N-2^{-k}.
$$
For $n$ supported on $\mathcal A$, (3) is a nonzero vector in $W$. Neither sign of a square can give that vector. A twisted square would have exactly the vector of its twisting prime, excluded by construction. This proves the assertion for every such $n$.

The duplication handles a genuine logical issue. Detecting a nonsquare alone would not exclude an old index prime times a square.

## 4. Two individual sequences

For $M=9$ use the ordered labels $1,2,4$. Subtract the constant first bit from each word. Here $G$ has order three, and any two distinct nonzero normalized words separate every nonzero even vector.

| $(P,Q)$ | $l$ | $g$ | Normalized word |
|---|---:|---:|---|
| $(16536,4133)$ | 15193 | 8094 | 011 |
| same | 2852677 | 779202 | 001 |
| $(232,15)$ | 109 | 16 | 010 |
| same | 67141 | 61978 | 001 |

For either sequence a possible failure at an index with prime factors all $\pm2,\pm4\bmod9$ must be a twisted square. The following family excludes the twist directly:
$$
                 n=2^a 1033^j,\qquad a,j\ge0,\qquad n>30.
$$
Here 1033 is prime and is 7 modulo 9. For $j>0$, 2 cannot be an old factor in $C_n$. If 1033 divides $C_n$, its order must be $2^a$, necessarily one of $1,2,4,8$ since it divides $1032$ or $1034$. The discriminants and $Q$ are units there. The four terms modulo 1033 are respectively $(1,8,496,780)$ and $(1,232,535,929)$, excluding every possibility.

For $j=0$, $C_n=V_{2^{a-1}}$ with $V_k=\alpha^k+\beta^k$. The roots are real and $C_n>0$. Iterate $(V_k,Q^k)\mapsto(V_k^2-2Q^k,Q^{2k})$. From $k=16$ onward the first sequence runs modulo 41 through the states $(28,16),(12,18),(14,10),(26,37)$ in some order. At each state $2V_k$ is nonsquare. For the second sequence the state modulo 3 is $(1,0)$, with the same conclusion. This excludes $2y^2$, completing both families.

For the first sequence $4133=4\cdot1033+1$ is prime and $16536=4(4133+1)$. The quarter test at 1033 vanishes identically because the missing multiplier acts as 1. The local test still works at 1033 and across the whole displayed family. The second sequence illustrates the same calculation at $Q=15$.

**Larger set using a project input.** For either real sequence allow all primes $\pm2,\pm4\bmod9$ except odd primes dividing $P(P^2-4Q)$, retaining 2. This set has prime density $2/3$. Every index above 30 supported there works, using the [return theorem](../sieve/return-rank.md). Indeed any possible old odd prime has order greater than two by the exclusions, so the return theorem itself supplies a witness. Two can occur as an index factor of $C_n$ only at a power of two here. The two-word proof already handles all squares. The smaller displayed family does not use this separate draft.

Run `python3 check_local_words.py` with assertions enabled. The [log](local-word-checks.txt) includes the word calculations, direct comparisons to the homogeneous factor, the full finite doubling cycles and direct recurrence checks. The order and Legendre computations in the table require only integer arithmetic.
