# Five more conductors by the same four-factor construction

**Computer-assisted theorem draft.** Let $P,Q$ be coprime nonzero integers. Suppose $X^2-PX+Q$ has distinct roots $\alpha,\beta$ with nontorsion ratio. In $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$, a witness is a prime outside $P^2-4Q$ first dividing at the indicated index with odd valuation.

**Claim.** There is a witness at every index $2^a p^b$ in the following table.

| $p$ | $a$ | $b$ | Two bases needed |
|---:|---:|---:|---|
| 17 | $\ge0$ | $\ge1$ | 17, 34 |
| 19 | $\ge0$ | $\ge1$ | 19, 38 |
| 23 | $\ge0$ | $\ge1$ | 23, 46 |
| 5 | $\ge0$ | $\ge2$ | 25, 50 |
| 29 | $\ge0$ | $\ge1$ | 29, 58 |

[Sampling](universal.md#why-one-position-gives-an-infinite-family) reduces each row to its two bases. One calculation at each odd conductor $N$ treats $N,2N$. As at [11](first-eleven.md) and [49](forty-nine.md), the key is to use four conjugates. At 29 real signs alone cannot determine unit square classes. Adding the data at two suffices. One extra curve at 23 is treated separately.

![The three ranks for each conductor and the extra rank-one calculation at 23.](more-covers.svg)

## 1. Determining the twist with two linear maps

Write $\zeta=\exp(2\pi i/N)$, $\eta_i=\zeta^i+\zeta^{-i}$ for $i$ prime to $N$, $K=\mathbb Q(\eta_1)$, $g=[K:\mathbb Q]$. Use $s=1$ for $N$ and $s=-1$ for $2N$. Put
$$
 z=s(P^2/Q-2),\qquad D_i=P^2-2Q-sQ\eta_i=sQ(z-\eta_i),\qquad \pi=2-\eta_1 .
$$
As at [11](first-eleven.md#1-the-possible-twists), the norm of $D_1$ is the homogeneous cyclotomic factor. At two the reduced ratio would need order $N>3$. At every prime other than two and $p$ dividing the norm, the reduced ratio has order the full index, giving first appearance with the same valuation. At each divisor of the norm the reduction of $\eta_1$ is determined by the linear equation since $Q$ is invertible. The power basis gives a unique prime ideal dividing $D_1$ above that prime, of degree one. Hence at failure
$$ D_1=V\pi^e W^2,\quad e=0,1,\quad V\in\mathcal O_K^\times,\quad W\in K. $$
Indeed $\pi$ generates the unique prime above $p$ and the [certificate](more-covers.gp) verifies class number one by certified number-field calculations.

Consider two binary vectors attached to a unit. The first is its negative signs in increasing order of $\eta_i$. The second is the power-basis representation modulo two of
$$ \mathcal D(v)=\frac{v^{2^g-1}-1}{2}\pmod2. $$
This works on any element locally a unit at two. Reduction modulo two is a product of finite fields of degrees dividing $g$, so the numerator vanishes modulo two. Multiplication adds the vectors and squares map to zero. In particular at 17 the exponent 255 works at both degree-four primes since $15\mid255$. Since $\pi\equiv-(2+\eta_1)\bmod4$ and $2+\eta_1$ is the square of the trace of a square root of $\zeta$ in the same cyclotomic group, $\mathcal D(\pi)=\mathcal D(-1)$.

Choose $V'=\pm V$ so $\mathcal D(V')=\mathcal D(T)$ for the following $T$.
* If $4\mid Q$ take $T=1$ since $D_1\equiv1\bmod4$.
* If $P$ is even take $T=1$ since $D_1\equiv-Q(2+s\eta_1)\bmod4$ is a square modulo four up to sign.
* If $P,Q$ are odd take $T=1+c\eta_1$ with $c=\pm1$ congruent to $sQ\bmod4$, since $D_1\equiv-T\bmod4$.
* If $2\Vert Q$ take $T=1+2\eta_1$ since $D_1\equiv T\bmod4$.

The signs of $V'$ change at most once by linearity and positivity of $\pi$. On the basis of unit square classes consisting of $-1$ and the fundamental units, the stacked matrix of signs and $\mathcal D$ has rank $g$ in every field. The sign matrix alone has rank 11 out of 14 at 29. We test every initial or final segment of negative signs and each target vector, solving the stacked linear systems. In the first three cases the certificate checks directly that every surviving $V'T$ is a square in $K$. Thus, writing $c=0$ for $T=1$,
$$ D_i=\pm(1+c\eta_i)(2-\eta_i)^e W_i^2 $$
with the same sign for all conjugates.

For $2\Vert Q$ there are no survivors except at 23, where $V'$ is negative at the first five embeddings. The [extra calculation](twice23.md) deals with that case. The code counts constant patterns twice when both orientations give them.

## 2. Three curves per conductor

Any four factors $2-\eta_i$ have square product since their ratios are squares by the sine quotient identity. One may use odd representatives for the exponents to express the sine quotients in the real field. Thus the [quartic equation and elliptic map](first-eleven.md#2-the-elliptic-curves-and-their-ranks) apply unchanged with $(a,b,d,f)$ the four conjugates indexed below. Each entry lists the indices and the rank upper bound.

| $N$ | $c=-1$ | $c=0$ | $c=1$ | Places used beyond the real places |
|---:|---|---|---|---|
| 17 | 1235, 1 | 1235, 3 | 1237, 1 | both above 2 and the one above 17 |
| 19 | 1234, 1 | 1234, 2 | 1248, 1 | 2 |
| 23 | 1239, 1 | 1239, 3 | 1238, 1 | 2 |
| 25 | 1269, 1 | 1237, 3 | 1268, 1 | 2 and 5 |
| 29 | 1235, 1 | 1234, 2 | 1237, 1 | 2 |

Use the [full two-torsion descent](two-primes.md#certificate-for-the-upper-bounds) as at 11. Differences of two conjugates are supported above $p$ by writing them as products of differences of roots of unity. Thus the two square classes of a global point need only unit generators and generators of the primes over $2,p$. Intersect with the real conditions and with local Kummer images at the places listed. The script starts those images with the two torsion classes, allowing dependences, then uses the supplied local abscissas to reach the full local dimension. Subtracting two for global torsion gives the bounds in the table. The final condition at five in the last twist at 25 lowers the rank bound from three to one.

## 3. Why the calculation terminates

Three is inert in each of the five fields. Use the [residue-disc proof at 11](first-eleven.md#3-testing-rational-parameters-at-three), now with the following centers.

* At $c=0$ the centers $\infty,2,-2$ give global points. The remaining disc is centered at zero.
* For $c=\pm1$ the center $-c$ gives a global point. The remaining centers are $c,0,\infty$.

The [certificate output](more-covers.txt) records the orders and dimensions for every disc. The global centers span the rank bound modulo three in the scaled logarithm coordinates. At 19 and 29 in the middle column choose an independent pair from the three known centers before clearing denominators. All three centers still count as global. For rank bound $R$, adding the tangent at a global center raises the dimension to $R+1$. At every other center the tangent and the scaled logarithm raise the dimension to $R+2$. This proves uniqueness at the global centers and impossibility elsewhere by the same integral differential argument. None needs the second digit used at 11. The finite global centers correspond to a root of unity, and $z$ is finite.

At 23 for $2\Vert Q$ the extra calculation leaves only $z=-1/2$. This would imply $2P^2=3Q$ or $2P^2=5Q$, contradicting coprimality.

Run **gp -s 256M -fq more-covers.gp** with PARI/GP 2.17, then the [extra calculation](twice23.gp). The [independent Python log tests](audit_five_logs.py) use division polynomials on these fifteen curves and the three at 49. The [extra curve at 23](audit_extra23.py) has a separate local audit. See the references in [the 49 proof](forty-nine.md#verification). External review and end-to-end Lean verification remain outstanding. No claim of priority is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and checks.
