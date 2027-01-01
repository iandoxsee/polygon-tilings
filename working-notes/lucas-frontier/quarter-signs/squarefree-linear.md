# Sharp cutoff for any squarefree odd part

[Joint bound](joint-bound.md) · [Prime parameter and powers of two](linear.md) · [Lehmer extension](lehmer-joint.md)

**Proof draft.** Keep the three rows of the joint bound. Write $b=2^a N$, $D=D_0/\gcd(D_0,N)$ and $c_*=1$ for types 0,1 or $2$ for type 2. Suppose $b>30$ and $N>1$ is odd and squarefree. At a failure one must have
$$
                         D>1,\qquad b\le c_*(D+1).
$$
There is no restriction on the number of primes in $N$ or $D$. This applies also to the Lehmer extension. We use additional units. The conclusion for actual failures therefore leaves open the sharpness of the original table's test alone for composite $D$.

The case $D=1$ is excluded in [Split four §7](../sieve/split-four.md). For prime $D$ use [the two-term argument](linear.md), whose mixed proof needs only $b>30$. Take $D$ composite below.

## 1. Read the trace at every divisor

Use the fields $L,K=L^+$, roots $S,t$ of orders $2e,M=ND$, $z=t^D$, and normalized factor $A_{l,j}$ of [Joint bound §1](joint-bound.md). For **every** positive divisor $h$ of $N$ use
$$
           V_h=t^{(h-D)/2}\frac{1-St^D}{1-St^h}.
$$
Both binomials are units and inversion fixes the quotient with its monomial. The numerator disappears from the dyadic sum as before, since each lift occurs $\varphi(D)$ times. The coefficient formula for the other binomial gives
$$
    \sum_{t\ \mathrm{primitive}\ M} (t^D)^j
          \frac{(t^h)^k}{1+(t^h)^E}=C_h.                              \tag{1}
$$
Here $E,k$ have exactly the old meaning. Any constant from extracting exponent zero cancels between binomials. Pairing ratios gives a common bit at each $h$.

Put $d=N/h$. The primitive $h$-component of $t$ contributes the sum of the primitive $h$th roots, which is one modulo two since $N$ is squarefree. The remaining components raised to $h$ run over primitive $d$th and $D$th roots independently. Thus (1) reads
$$
 \sum_{x\ \mathrm{primitive}\ d} x^u B_k(x)=C_h,\qquad
 B_k(x)=\sum_{\rho\ \mathrm{primitive}\ D}\frac{(x\rho)^k}{1+(x\rho)^E}
$$
at every unit $u\bmod d$, since $u=jD/h$ modulo $d$. By the squarefree Fourier filter in [Joint bound §2](joint-bound.md), $B_k(x)=C_h$ for these $x$. Indeed for $d>1$ the word with value $C_h$ at index zero, $B_k$ on units and zero elsewhere has no unit frequencies. A difference in each prime coordinate kills it. At a unit input choose the steps setting the respective coordinates to zero. Just two corners survive. For $d=1$ the formula directly gives $B_k(1)=C_N$.

## 2. The absolute symbol

For all $h\mid N$ we claim $C_h=0$. Pair the individual $A_{l,j}$ with $V_h$ by Hilbert reciprocity. Infinite symbols vanish by total positivity. At odd primes the valuations of this individual factor are constant **modulo two over each rational prime**. For the Lucas cases use the signed square criterion and the block calculation in [Joint bound §1](joint-bound.md). At a prime above the final factor the valuations are even, and elsewhere they are zero or the uniform negative valuation of $c$. For the Lehmer cases see the ramification check in [the extension](lehmer-joint.md).

At an odd rational prime $r$ reduce $t$ to order $M'=M/r^{v_r(M)}$. If $r\mid M$ the extension down to the real field of level $2eM'$ is totally ramified there, with residue fields unchanged. Indeed inertia in the full field is the $r$-part of the cyclotomic group, injecting modulo conjugation since $2e\ge8$. Both binomials still reduce to nonzero elements because $S$ retains order $2e$. For $r\nmid M$ take $M'=M$. Thus the product of the local residue characters of the unit equals the character modulo $r$ of the rational real norm of the same expression at level $2eM'$. This follows by multiplying the finite-field norms over the places at that unramified level.

Choose representatives of the primitive $M'$th roots $w$ modulo inversion, using every odd power of $S$ for each. Multiplying over the $S$-powers first gives
$$
 \prod_{w/\pm}\frac{w^{eD/2}+w^{-eD/2}}{w^{eh/2}+w^{-eh/2}} .
$$
For $j=D,h$ let $m$ be the order of $w^j$. If $m>1$ the corresponding product is the product at level $m$ raised to $\varphi(M')/\varphi(m)$. The product at $m$ has absolute value one by $\Phi_m(-1)=1$. Its sign is positive for $m$ with two or more primes. Indeed the sign is $(-1)$ to the number of units in $(m/4,m/2)$. This equals the sign of the permutation of **all** units induced by doubling, since permuting pairs has even sign and these are precisely the flipped pairs. With at least two odd prime factors the CRT product permutation has positive sign, since each factor acts on an even number of copies.

For $j=h<N$, the order before removing $r$ contains $D$ and at least one prime of $N$. It therefore keeps at least two primes. For $j=h=N$ the order is $D$ or $D/r$, and in the latter case all of $N$ remains, giving even multiplicity. For $j=D$ at least one prime of $D$ still occurs in $M'$ and is absent from $m$, giving even multiplicity when $m>1$. If $m=1$ then $M'$ contains all of $D$, and $2^{\varphi(M')/2}$ is a square. In all cases the norm is a square. This proves the claim by the tame Hilbert formula at odd places and the same dyadic norm calculation as in (1).

## 3. Two exponents settle the bound

For a full list retain $E=2^a/c_*\ge4$. For a short list ($a\le1$, or $a=2$ in type 2), $k=0$ or $E/2$. Up to Frobenius the summand in $B_k$ is then $f_0(y)=1/(1+y)$ or $f_1(y)=y/(1+y^2)$. Since $f_1=f_0+f_0^2$ and the sum is zero, we can reset $E=2$ and use $k=1$. In both cases $b\le c_*EN$ and all odd rows $0<k<E$ vanish on all $N$th roots.

Put $H=EN$. Expanding each denominator by a geometric sum of length $N$ gives at $x^N=1$
$$
 B_k(x)=\sum_{i=0}^{N-1} x^{k+Ei}G(k+Ei),\qquad
 G(r)=\sum_{\rho\ \mathrm{primitive}\ D}\frac{\rho^r}{1+\rho^H}.
$$
The denominator is nonzero because $(H,D)=1$. The exponents visit every class modulo $N$. By Fourier inversion $G(r)=0$ for every odd $0<r<H$.

If $H>D+1$, take $r=D-2$ and $s=H-D-2$. Both are odd and strictly between 0 and $H$. Yet $s\equiv r+H\bmod D$, so
$$
              G(s)+G(r)=\sum_{\rho\ \mathrm{primitive}\ D}\rho^r=1
$$
by Ramanujan parity since $(D,r)=1$. This contradiction proves the bound.

The obstruction to applying §1 at arbitrary $N$ is that summing over a discarded prime gives zero when it still divides the retained order. The earlier almost-linear estimate continues to work there.
