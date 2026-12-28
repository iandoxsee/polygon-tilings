# Does Stanley’s polynomial stay irreducible at a positive fraction of widths?

**Follow-ups.** See the [overall sign estimate](sign-density.md) for a rate independent of the large-divisor theorem, the [conditional numerical interval](sign-bound.md) separating ordinary squares from the extra obstruction, and the [finite classification](sign-classification.md).

**Proposed theorem for independent review.** Write $n=k+1$ for a strip of width $k$. The set of $k$ for which Stanley's original explicit denominator $Q_k$ is irreducible over $\mathbb Q$ has a natural density $D$ satisfying

$$
0<D\le\frac{29}{35}.
$$

This concerns the polynomial before any cancellation. The [Pell divisor estimate](pell-tail.md) is the main analytic dependency. The proof here does not use the proposed full classification of equal products. We used Astra extensively.

~~~text
For a cutoff B, keep the branch choices in small blocks
                     |
            a periodic test in n
                     |
large blocks with a witness prime can be added freely
                     |
the extra sign at even n is free outside a sparse set
                     |
the periodic densities decrease to D
~~~

If the only exceptional indices in the **strong** Pell test are 7 and 30, then $D=29/35$. Knowing only which $L_m$ are squares would still leave a prime times a square to consider. The decimal value of the upper bound is about 82.86%. We have no comparable numerical lower bound.

## 1. Labels and their projections

By the [rectangle expansion](stanley.md), for $1\le j<n/2$ put $A_j=2\cos(j\pi/n)$ and $d_j=4+A_j^2$. Choose one of the branches

$$
(A_j+\epsilon_j\sqrt{d_j})/2,\qquad \epsilon_j=\pm1.
$$

Multiply the choices. For even $n$ include an additional independent overall sign. The results, with multiplicities, are the reciprocal roots of $Q_k$. Group positions into blocks by the order $m=n/\gcd(j,n)$ of $\exp(2\pi i j/n)$. Each block depends only on $m$. Its fractions are all the reduced $h/m$ in $(0,1/2)$. The products of the $d_j$ and of the $A_j^2$ within it are respectively $L_m$ and $F_m=\Phi_m(-1)$, by pairing inverse roots.

As in the [Galois calculation](irreducibility.md#the-galois-action-on-branch-choices), an automorphism taking $A_j$ to $s_j A_{j'}$ and $\sqrt{d_j}$ to $t_j\sqrt{d_{j'}}$ carries the sign to $s_jt_j\epsilon_j$ at $j'$. Its action on the extra sign is multiplication by the character of $\prod_j A_j=\sqrt{n/2}$ for even $n$. For odd $n$ that product is 1. These products follow for example by multiplying the $F_m$ over $m\mid n$, $m>2$, using $\Phi_m(-1)=1$ except at twice a prime power where it equals that prime.

Irreducibility is equivalent to transitivity on the complete list of sign labels. Indeed the positive product of all positive branches occurs exactly once since each negative branch has smaller absolute value. Transitivity therefore gives distinct numerical values in a single orbit. Conversely, irreducibility in characteristic zero requires distinct roots in one orbit. Projection onto any set of whole blocks, disregarding the extra sign, is equivariant for the sign action just described.

The product of the signs within a block changes by the character of $\sqrt{L_m/F_m}$. In particular at 7 and 30 the sign product is invariant since $F_m=1$ and $L_m$ is square. Either block precludes transitivity, so $D$ if it exists is at most $(6/7)(29/30)=29/35$.

## 2. Adding a block

Order the blocks by $s(m)=\operatorname{lcm}(m,2)$, breaking ties arbitrarily. A good block means $m\notin\mathcal E$ in the [Pell divisor estimate](pell-tail.md). Appending a good block after any list of preceding blocks preserves transitivity of the branch labels. This assertion concerns labels without the extra sign.

Choose an odd prime $\ell\nmid m$ with $v_\ell(L_m)$ odd. Reducing at a prime above it gives a primitive $m$th root $z$ with $z^2+6z+1=0$, so $z^\ell=z^{\pm1}$ and $s(m)\mid\ell\pm1$. Thus $\ell\ge s(m)-1$. No order in this list is divisible by $\ell$, since that would require a score at least $2\ell>s(m)$.

Take the compositum of the cyclotomic fields of orders twice the block orders in the list, including the new one. It is unramified at $\ell$. At a prime above $\ell$ exactly one new radicand vanishes, to odd valuation by the product formula. No earlier radicand vanishes there. Indeed reduction preserves the orders of all these roots and two roots giving the same trace agree up to inversion. The earlier square roots are consequently unramified there, since the residue characteristic is odd. The same argument applies to every conjugate prime, and conjugation reaches each new position.

It follows that the new radicands have independent square classes over the cyclotomic compositum with the earlier radicals adjoined. Every nonempty product has an odd valuation at a prime detecting one chosen position. Thus all new sign flips can be made while fixing the earlier labels. Any earlier automorphism extends to the larger normal field, so we get exactly the claimed preservation. The proof also works with additional preceding blocks of larger score if their orders are prime to $\ell$ and distinct from $m$, and with any extra quadratic field unramified at $\ell$.

## 3. The extra sign for even parameters

Let $P$ be the largest prime divisor of $n$. For each fixed cutoff $B$, outside a set of natural density zero, $P>B$, $P$ occurs just once, and $P$ divides no $L_m$ for $m>2$ dividing $n/P$.

Here are the details. Integers with largest prime bounded by a fixed $C$ have density zero by counting exponent vectors. The upper density lost to a repeated $P>C$ is at most $\sum_{p>C}p^{-2}$. At an odd prime $p$ let $h_p$ be the order of $\alpha/\beta$ after reduction in $\mathbb F_{p^2}$, where $\alpha=1+\sqrt2$ and $\beta=1-\sqrt2$. Either choice of square root gives the same order. Then $p\mid P_j$ for the Pell number $P_j$ exactly when $h_p\mid j$. In particular $h_p\gg\log p$ by the size of $P_{h_p}$. If $P$ occurs once and divides such an $L_m$, then $P\mid P_m$ and $P h_P\mid n$. The upper density cost for $P>C$ is bounded by $\sum_{p>C}1/(p h_p)$, tending to zero by the prime number theorem. Let $C$ grow.

For an even $n$ satisfying these conditions with $P>2$, first take the field formed by all blocks not involving $P$, adjoining their cyclotomic fields and radicals. It is unramified at $P$ by the conditions. Since $v_P(n/2)=1$, adjoining $\sqrt{n/2}$ doubles the degree, allowing the overall sign to change independently. Now append the blocks involving $P$ in score order, provided they are all good. Each witness $\ell$ for these blocks satisfies $\ell\ge2P-1>P$. Thus it divides no order in the list and is unramified in the extra quadratic field. Section 2 applies even though some of the earlier blocks without $P$ may have larger scores. This yields transitivity including the extra sign whenever the initial branch action was transitive.

## 4. Passage to the density

For fixed $B\ge 6$, test transitivity on just the blocks with $s(m)\le B$, omitting the overall sign. Denote the fraction passing by $D_B$. This is a periodic test of $n$ modulo $\operatorname{lcm}(1,\ldots,\lfloor B\rfloor)$, since only the list of divisors matters. The empty test passes. By projection the fractions decrease and full irreducibility requires a pass.

If no exceptional divisor has score above $B$, then all remaining blocks are good. For odd $n$ append them by Section 2. For even $n$ outside the density-zero set in Section 3, append first those without $P$, then the overall sign, then the blocks with $P$. Thus the upper density of disagreement with the periodic test is at most the upper density of having an exceptional divisor $m>B/2$. This tends to zero by the [tail theorem](pell-tail.md). Consequently

$$
D=\lim_{B\to\infty}D_B,\qquad 0\le D_B-D\ll(\log B)^{-\delta}.
$$

The positive-density set avoiding all exceptional divisors passes every periodic test by Section 2, proving positivity. If 7 and 30 are the only exceptional indices, avoidance of these two is both necessary and sufficient for passing every periodic test. More generally **equality with $29/35$ holds exactly when every finite branch test passes for parameters avoiding 7 and 30**. A single finite failure there persists on a progression of positive density by periodicity, forcing a strict decrease.

For example the [32-bit computation](pell-prime.md#5-independent-sweep-and-prime-powers), if accepted, gives $D_B=29/35$ for $30\le B\le2^{32}-1$. The tail estimate does not give a useful numerical error at that cutoff. Even with equality in the limit individual even parameters can still have the extra sign obstruction. The example $n=8$ in the [irreducibility note](irreducibility.md#examples-and-replay) illustrates this.
