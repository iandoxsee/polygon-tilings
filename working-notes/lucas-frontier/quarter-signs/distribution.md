# A distribution identity at every auxiliary odd prime

Proof draft, independent of any Lucas transfer. This generalizes the shifted-grid approach in [the semiprime argument](semiprime-proof.md). The resulting matrices come from index-$q$ lattices and unimodular subdivisions, as in geometric formulas for Hecke operators. The result below uses no identification of a cohomology group.

## Statement and algorithm

Fix any odd integer $K$ with **at least two distinct prime factors**, with arbitrary exponents. Use
$$
 A(t)=\{t\}-1/2\text{ off the integers},\quad A(\mathbb Z)=0,\quad B(t)=A(t+1/2),
 \qquad \langle g\rangle=\sum_{v\mid K}\mu(K/v)v\sum_{i\bmod v}g(i/v).
$$
Let $j(c,e)=-\langle A(ct)B(et)\rangle/2\pmod 2$ on $\gcd(c,e,K)=1$.

**Theorem.** Let $q$ be any odd prime not dividing $K$. Form the following $q+1$ paths in the first quadrant.

* Take the single edge from $(1,0)$ to $(0,q)$.
* For each $s=0,\dots,q-1$ start with $(q,0),(s,1)$. Until the current first coordinate is zero, append
$$
 u_{i+1}=\lceil a_{i-1}/a_i\rceil u_i-u_{i-1},\qquad u_i=(a_i,b_i).
$$

For each consecutive pair $(a,b),(d,f)$ set $X=fc-de$ and $Y=-bc+ae$ and use this table.

| $a$ parity | $d$ parity | Edge contribution |
|---|---|---|
| odd | even | $j(X,Y)$ |
| even | odd | $j(Y,X)$ |
| odd | odd | $j(2X,Y)+j(X,Y)$ |

The sum over all edges of all paths is zero in $\mathbb F_2$ for every primitive input. Each determinant is $q$, so every output is primitive. The first coordinates decrease strictly until zero, and consecutive pairs span the lattice of integer vectors that reduce into the same line modulo $q$. In particular, the edges for a given path all reduce into the same line as its initial pair.

## Arithmetic at the prime two

For any integer $a$ the raw Bernoulli bracket for $P(t)=\{t\}^2-\{t\}+1/6$ is
$$
 \langle P(at)\rangle=\frac16\sum_{v\mid K}\mu(K/v)\gcd(a,v)^2
 =\frac16 [K\mid a] K^2\prod_{p\mid K}(1-p^{-2}).
$$
The half-shift multiplies this by $-1/2$, by distribution at odd denominators. Both brackets still vanish modulo two after division by four since $64\mid K^2\prod_{p\mid K}(1-p^{-2})$.

To verify integrality of $j$, pair $i,-i$ in each summand. Up to sign and a rational with odd denominator, each pair gives half the centered integer residue of $ei$ modulo $v$ if $v\nmid ci$, zero otherwise. Write $g=\gcd(e,v)$ and $h=\gcd(c,v)$. Summing all the centered residues over one representative per pair gives parity $( (v/g)^2-1)/8$, since multiplication by $e$ induces $g$ copies up to sign modulo $v/g$ and $g$ is odd. Omitting $v\mid ci$ subtracts parity $(h^2-1)/8$, as $e$ is coprime to $h$. Both Möbius sums vanish modulo two. Indeed $w\mapsto (w^2-1)/8\bmod 2$ is additive on odd products, and both $v/g$ and $h$ factor prime by prime. Each individual prime contribution cancels on summing over another prime.

## Why the paths give the identity

For a line $L\subset\mathbb F_q^2$ use the real periodic function
$$
 S_L(x,y)=\sum_{(i,k)\in L}A(x+i/q)B(y+k/q).
$$
All lines together give $A(qx)B(qy)+q A(x)B(y)$ by distribution and the extra copies of the origin. Substituting $(x,y)=(ct,et)$ and applying $-\langle\cdot\rangle/2$ gives $(q+1)j(c,e)=0$ in bits. It remains to evaluate one line.

The Fourier coefficient of $S_L$ at $(m,n)$ vanishes unless $m n\ne0$ and $(m,n)$ lies in $\Lambda=\{(m,n)\in\mathbb Z^2:(m,n)\bmod q\in L^\perp\}$. On this set it equals
$$
 \frac{(-1)^n}{(2\pi i)^2}\frac{q}{mn}.
$$
For each ray put $\ell_i=(a_i m+b_i n)/q$. Consecutive $\ell_i,\ell_{i+1}$ give integral coordinates on $\Lambda$ since the inverse has columns $(f,-d),(-b,a)$ spanning $\Lambda$. The edge function
$$
 A(fx-dy+d/2) A(-bx+ay+a/2)
$$
therefore has Fourier coefficients on the same lattice given by
$$
 \frac{(-1)^n}{(2\pi i)^2}\frac1{\ell_i\ell_{i+1}}
$$
where a zero denominator means coefficient zero. At odd-denominator arguments at least one factor is half-shifted. After applying the bracket, this function gives the table since $B(Xt)=A(2Xt)-A(Xt)$.

For frequencies away from the rays' kernel lines,
$$
 \sum_i\frac1{\ell_i\ell_{i+1}}=\frac q{mn}.
$$
Indeed $b_{i+1}\ell_i-b_i\ell_{i+1}=m$, so the sum telescopes. At poles use the following precise corrections to compare the target with the edge sum. Suppress the common factor $(-1)^n/(2\pi i)^2$.

* At an interior ray with $\ell_i=0$, $\ell_{i-1}+\ell_{i+1}=k_i\ell_i$ for an integer $k_i$. The two omitted terms have joint limit $k_i/(\ell_{i-1}\ell_{i+1})=-k_i/\ell_{i-1}^2$. Here $\ell_{i-1}$ parametrizes this kernel over the integers by the basis property.
* For a nonaxis line the initial rays are $(q,0),(s,1)$ with $s>0$. At $m=0,n=q h\ne0$, the target minus the initial edge has limit $s/(q h^2)$ by subtraction. The final endpoint is symmetric with the penultimate ray $(1,b)$ giving $b/(q h^2)$ at $n=0,m=q h$. The two axis lines have a single edge and need no correction.
* At the origin the Fourier coefficients are all zero.

Thus the discrepancy is a sum of periodic Bernoulli functions of integral forms with a possible half-shift. Indeed a kernel with primitive parameter $h$ in $\Lambda$ has coefficients $C(-1)^{h n_0}/((2\pi i)^2 h^2)$ for $h\ne0$ and $C\in\mathbb Z[1/q]$. This gives $-C P(m_0 x+n_0 y+n_0/2)/2$ where $(m_0,n_0)$ is its generator. The equality of Fourier coefficients proves equality almost everywhere. At our odd-denominator evaluation points each product has at most one discontinuous factor. Taking averages over shrinking disks gives the centered value even there, since the jump has opposite one-sided limits and the other factor is continuous. Bernoulli terms are continuous. This justifies pointwise evaluation without assuming absolute convergence. Each correction vanishes under the bracket by the preceding arithmetic, proving the theorem.

## What the identity controls

At squarefree $K$, a hypothetical failure with missing multiplier 3 requires $\delta_2\delta_3 j(x,1)$ constant on every gcd class by the floor comparison in the semiprime argument (the same inclusion-exclusion proof works at squarefree levels). Here $\delta_t f(x)=f(tx)+f(x)$. Accordingly one can test for incompatibility using only linear equations over $\mathbb F_2$ on projective points. No function-space dimension estimate for the signature rank is assumed.

[check_distribution.py](check_distribution.py) checks every projective input against the exact rational centered sums and computes dimensions of the following spaces. Begin with evenness, swap and the four-term identity. Add the relations above successively for auxiliary primes through 19 coprime to the level. The final column additionally imposes the hypothetical miss. Constants always survive since on each path the parity of the number of single-bit edges is the change in first-coordinate parity from start to finish.

| $K$ | Base dimension | After 3 | After all | With miss |
|---|---:|---:|---:|---:|
| 55 | 4 | 2 | 2 | 1 |
| 77 | 5 | 4 | 3 | 1 |
| 143 | 8 | 4 | 2 | 1 |
| 209 | 12 | 4 | 3 | 1 |
| 221 | 13 | 7 | 5 | 1 |
| 385 | 27 | 10 | 7 | 1 |

These computations show that distribution contributes new constraints. For the levels in the table the base equations together with the miss also suffice to force constants. Thus a proof specialized to 3 may require much less machinery. The general distribution theorem provides additional linear tests for other multipliers. It does not establish a universal rank bound or rule out every simultaneous cancellation.


### An example where the new relation matters

At $K=57$ replace 3 as missing multiplier by 37. This means a hypothetical $\delta_2\delta_{37} T_{57}=0$. Impose $\delta_2\delta_{37} j(x,1)$ constant on gcd classes in each row.

| Linear constraints on projective functions | Dimension after imposing the hypothetical miss |
|---|---:|
| Evenness, swap, four-term | 3 |
| Also auxiliary prime 5 | 2 |
| Also auxiliary prime 7 | 1 |

Here auxiliary prime 3 is unavailable. The relation at 7 removes the last nonconstant solution of this system, and actual $j$ is nonconstant by the mixed-digit lemma or an immediate finite calculation. This example shows why testing auxiliary primes beyond 5 can help, without implying that new Lucas indices require the method.
