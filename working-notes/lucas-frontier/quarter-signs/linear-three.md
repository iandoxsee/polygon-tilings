# The sharp cutoff when the odd part is a power of three or five

[Joint bound](joint-bound.md) · [Linear cutoff](linear.md)

**Proof draft.** Suppose $N=q^a$, $q=3$ or $5$, $a\ge2$, with odd squarefree $D>1$ prime to $q$. The original test (2) in the joint bound implies $b\le c_*(D+1)$ even for composite $D$. Here $b$ is the tested order with odd part $N$, $c_*=1$ for types 0,1 and $c_*=2$ for type 2.

## 1. A period forced by Ramanujan sums

Use the full list of odd $k<E$ with $E=b/(c_*N)$ when $E\ge4$. In the short lists first remove a common Frobenius power in the trace, which amounts to dividing the $Dj$ exponent by the same power of two modulo $N$, permuting the units. This leaves either $E=2,k=1$ or $E=1,k=0$ as in [the earlier argument](linear.md). Put $H=EN$. It will suffice to show $D\ge H-1$. For $E=1$ we use additionally that $D,N$ are odd and the result will give $D\equiv\pm1\bmod N$ or at least a divisor of $D$ in one such class.

Write $G_H(r)=\sum_{\rho\ {\rm primitive}\ D}\rho^r/(1+\rho^H)$ in characteristic two. At primitive $N$th roots $x$, geometric expansion gives
$$
 B_{k,E}(x)=\sum_{\rho\ {\rm primitive}\ D}\frac{(x\rho)^k}{1+(x\rho)^E}
           =\sum_{i=0}^{N-1}x^{k+Ei}G_H(k+Ei).
$$
Summing against $x^{Dj}$ over primitive $x$ gives the same bit for every unit $j$ by the original test. The Ramanujan parity at $N$ retains precisely the exponents $r=k+Ei$ for which $r+Dj$ is a nonzero multiple of $N/q$ modulo $N$. Varying $j$ by multiples of $N/q$ preserves units and gives all ways to sum $q-1$ entries in a group of $q$. Their equality forces all $q$ entries equal. As $k,j$ vary, every unit $0<r<H$ occurs. Thus $G_H(r)$ on the units is invariant under adding $H/q$ modulo $H$.

By the [prefix calculation](linear.md), with $v=-r/D\bmod H$ the trace differs by a fixed bit from
$$
              \lambda(v)=\sum_{d\mid D}\lfloor dv/H\rfloor\bmod2 .
$$
Indeed the calculation uses only $(H,D)=1$ and $0<r<H$. The resulting function is periodic modulo $H$ and has equal values at $v$ and $-v$. On units it is invariant under adding $H/q$.

## 2. A nonzero projection

On units modulo $2H$ use $u(v)=\lfloor v/H\rfloor\bmod2$. Write $T_d$ for substitution $v\mapsto dv$. Then $\lambda=\prod_{p\mid D}(1+T_p)u$ with the product over primes. Let $P$ be the group of units $1\bmod q$ modulo $N$, lifted with dyadic component one modulo $2E$. It is cyclic of order $q^{a-1}$ (generated on the odd component by $1+q$, by successive $q$th powers). Let $A$ be its subgroup of order $q$. For $J=1+\sum_{z\in A}T_z$ we have $J\lambda=0$ by the invariance above. Put $w=Ju$. Then $w$ descends to the group
$$
             G=(\mathbb Z/H)^\times/\{\pm1\}=P\times T,\qquad
             T=((\mathbb Z/E)^\times\times\mu_{q-1})/\{\pm1\}.
$$
Here $\mu_{q-1}$ consists of the units modulo $N$ of order dividing $q-1$, using cyclicity of the units of an odd prime power. Indeed changing the sign adds the constant one to $u$, and for even $H$ adding $H$ also adds one. Both changes vanish under $J$.

We claim $\sum_{t\in T}T_t w\ne0$. To evaluate it on $0<y<N$, consider
$$
 h(y)=\sum_{\substack{1\le r<E\\r\ {\rm odd}}}
 u\big(\operatorname{CRT}(y\bmod N,r\bmod 2E)\big)
$$
for even $E$. The sum over just the dyadic component of the translates of $w$ is $Jh(y)$ since the chosen representatives commute with the odd-component action. To calculate $h$, take $0\le k<E$ with $y+Nk$ odd. These numbers hit every odd residue modulo $E$ once. Each contributes one exactly when $y+Nk\bmod 2E$ is in the upper half, since adding $H$ then selects the lower-half representative $r$ in the CRT while moving the integer into $[H,2H)$. Incrementing $y$ by two without crossing $N$ changes exactly one bit, for $y+Nk\equiv E-1\bmod E$. For $q=3$, therefore $h(1)$ and $h(1+2N/3)$ differ as $N/3$ is odd. These arguments lie in one $A$-orbit. For $q=3,E=1$ use the sole odd lift modulo $2N$ instead, with $h(y)$ equal to one for even $y$ and zero for odd $y$, and compare $1,1+N/3$. In both cases the three orbit entries are nonconstant, so $Jh$ is nonzero.

For $q=5$ choose $i$ with $i^2=-1\bmod N$. Then the norm over $T$ is $J$ applied to $h(y)+h(iy\bmod N)$. This latter sum cannot be constant on any orbit of $A$. Indeed each such orbit in sorted order is $y+jN/5$, $0\le j<5$, with $0<y<N/5$. The block of five values of $h$ for even $E$ is a segment of the periodic pattern $0011$, up to shift or reversal, since $h(y+2)=1+h(y)$ and $N/5$ is odd. The less frequent bit therefore occupies a pair of cyclically adjacent positions. For $E=1$ use the parity formula above, giving a pair at cyclic distance two instead. Under multiplication by $i$, the index $j$ undergoes an affine permutation of slope $\pm2\bmod5$. This interchanges the two distances. Thus the two words are neither equal nor complements, proving the claim.

## 3. Why a divisor must equal the identity

On the image of $J$ the action of the group algebra of $P$ over $\mathbb F_2$ factors through the field $K=\mathbb F_2[X]/\Phi_{q^{a-1}}(X)$. Indeed $J$ is idempotent, its image killed by the sum over $A$, precisely this cyclotomic polynomial of the generator. The polynomial is irreducible because $2$ has order $(q-1)q^{a-2}$ modulo $q^{a-1}$, since $2$ generates modulo $q$ and $2^{q-1}-1$ is divisible by $q$ exactly once, followed by successive $q$th powers. In particular each nonidentity element of $P$ acts by a scalar different from one.

The functions on $G$ form a regular module for its group algebra, by the translates of the indicator of the identity. Thus the image of $J$ identifies with $K[T]$, since on $\mathbb F_2[P]$ the image has dimension $|P|-|P|/q$ (one removes the constants on each $A$-orbit). In $K[T]$ an element is a unit precisely when its coefficient sum is nonzero. Indeed a sufficiently high power of two sends every group element to the identity and so sends the element to that power of its coefficient sum. Multiplying by $\sum_{t\in T}t$ detects this same condition. By §2 the element represented by $w$ is a unit.

Hence $0=J\lambda=\prod_{p\mid D}(1+T_p)w$ forces the product of operators to be zero in $K[T]$. Every prime $p^{q-1}\not\equiv1\bmod N$ contributes a unit, by the nontrivial scalar from $P$. All other primes act as actual elements of $T$. Expanding the remaining product, the term of the empty subset at the identity must cancel. A nonempty subset therefore multiplies to the identity in $G$, giving a divisor $d>1$ of $D$ with $d\equiv\pm1\bmod H$. This proves the asserted bound. When $E=1$ the odd divisor $d$ automatically satisfies the same congruence modulo $2N$.

