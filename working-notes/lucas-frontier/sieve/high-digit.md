# Sampling and two limits on lifting the binary test

[Signed cutoffs](signed-cutoffs.md) · [Original four families](four-families.md) · [Sampling in Lean](HighDigit.lean) · [Rebuild](verify_signed.sh)

Take $U_0=0$, $U_1=1$ and $U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $P^2-4Q$ occurring to odd multiplicity in $U_n$ and dividing $U_j$ exactly when $n\mid j$.

## Arbitrarily large powers of two in the coefficient

For any positive stride $d$ put $P_d=\alpha^d+\beta^d$ and $Q_d=Q^d$, where $\alpha,\beta$ are the roots of $X^2-PX+Q$. The integer $P_d$ follows the same recurrence with initial terms $2,P$.

**For $n>1$, a witness at $dn$ for $(P,Q)$ is a witness at $n$ for $(P_d,Q_d)$.** Indeed

$$
U_{dj}(P,Q)=U_d(P,Q)U_j(P_d,Q_d),\qquad
P_d^2-4Q_d=(P^2-4Q)U_d(P,Q)^2.
$$

The prime misses $U_d$ since $dn>d$. It retains its exact exponent, avoids the new discriminant and appears in the sample precisely at multiples of $n$. The [sampling theorem](HighDigit.lean) works with no restriction on the prime factors of $d$ or $n$.

![Every seventh term is selected. Base indices 14 and 21 become sample indices 2 and 3.](high-digit.svg)

Assume $\gcd(P,Q)=1$, $P^2>4Q$ and $u$ odd. Applying the [four-family theorem](CheckFamilies.lean) gives the following sufficient cutoffs.

| Base $Q$ | $v_2(Q_d)$ | Stride 1 | Stride 2 | Stride 3 | Every $n\ge2$ |
|---|---:|---:|---:|---:|---:|
| $4u^2,12u^2$ | $2d$ | 13 | 7 | 5 | $d\ge7$ |
| $8u^2,24u^2$ | $3d$ | 25 | 13 | 9 | $d\ge13$ |

For example, the roots at $(5,4)$ are 4 and 1. At stride seven the coefficients become $(16385,16384)$. The second term $16385=5\cdot29\cdot113$ already has a witness. [Lean proves](HighDigitChecks.lean) the entire family $(4^d+1,4^d)$ for $d\ge7$ and every $n\ge2$. The general bound on $dn$ also transfers for positive base $Q$ with $v_2(Q)=2,3$. In every case the first coefficient of the sample must be the matching trace $P_d$.

For negative base $Q$ with $v_2(Q)=2,3$, the same eventual sampling conclusion is formalized in [CheckSigned.sampled](CheckSigned.lean). The base cutoff can then depend on both coefficients.

## Why extra precision alone can fail

At $16\mid Q$ the original comparison uses factors of the form $a=w+4cT$, $b=w+4cU$, with $(4c)^2=Q$ and $w^2\equiv1\bmod2$. The ratio is already 1 modulo 4. At $32\mid Q$ a stronger obstruction holds. [Lean proves](HighDigitLimit.lean) that for **every** $k$ one can find $y$ in the real order with

$$
a\equiv b y^2\pmod{2^k}.
$$

To see why, invert $b$ modulo $2^k$ and write the ratio as $1+4x$. We have $2\mid c^2$, so $2\mid x^2$. Start at $z=x$ and replace $z$ by $x-z^2$. The error $e=z^2+z-x$ starts even and changes to $e(e-2z)$, gaining at least one factor of two per step. Thus $(1+2z)^2=1+4x+4e$ gives the desired approximation. The formal proof descends to the real order even when only the products $cT,cU$ are fixed by conjugation. This rules out distinguishing these ratios by their square classes at any finite dyadic precision. The stronger obstruction uses $32\mid Q$ in the proof. At exactly four factors of two a [norm modulo eight](norm-sixteen.md) retains information even for nonsquare coefficients.

## Why the second split needs a square

For $P>2\sqrt Q>0$, put $v^2=Q$. A [second factorization](signed-cutoffs.md) uses $w^2=P+2v$ and $u^2=v$. Could we rescale both roots to stay inside a totally real order for nonsquare $Q$?

Even the weaker equation $(P+2v)u^2=vw^2$, with $w$ nonzero at every real embedding, forces $Q$ to be an integer square. Indeed every embedding sees $P+2v>0$, so all see $v\ge0$. All therefore give $v$ the same value $\sqrt Q$. For a real power basis the functional taking the constant coefficient is an integral linear functional and a real linear combination of the embeddings. Its weights sum to one since it takes 1 to 1. Applied to $v$, it proves that $\sqrt Q$ is an integer. See [rescaled](HighDigitChecks.lean). This limitation concerns that particular factorization in a totally real order.

[Independent integer checks](audit_negative.py) include 13,046 tests of sampled sequences at or above the transferred cutoffs. The computations are separate from the Lean proofs. Ian Doxsee used Astra 6.3 extensively for the research, testing, formalization and exposition. Independent review is pending.
