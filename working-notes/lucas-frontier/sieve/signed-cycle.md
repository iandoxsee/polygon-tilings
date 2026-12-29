# Three unbounded small-prime exponents in one certificate

**Computer-assisted proof draft.** In the [three-cycle construction](three-cycle.md), the multiplier $k$ ran through a fixed finite list. Here one finite certificate covers every $k=2^a3^b5^c$ for the complex-root sequence
$$
 U_0=0,\qquad U_1=1,\qquad U_{n+2}=U_{n+1}-2U_n .
$$
The discriminant is $-7$ and the root ratio has infinite order since $P^2/Q=1/2$ is not integral.

**Claim.** There is a set $\mathcal A$ of relative natural density $3813/196608$ among primes, approximately $1.94\%$, such that for every $a,b,c\ge0$ and every nonempty product $N$ of primes of $\mathcal A$ with unrestricted multiplicities, $U_{2^a3^b5^c N}$ has a prime outside the discriminant first appearing there and dividing the term to odd valuation.

The first four primes of $\mathcal A$ are 479, 1319, 1559 and 1801. In particular, one may independently vary all seven exponents in
$$
 2^a3^b5^c479^d1319^e1559^f1801^g,\qquad d+e+f+g>0.
$$
The proof uses periods and a finite check. It gives no result for indices composed solely of 2, 3 and 5.

![One of the negative residue classes can change two bits, and only at two kinds of indices.](signed-cycle.svg)

## 1. The set of primes

Use the ordered list of test primes
$$
 L=(13,41,29,281,113,2729,421,701,337,10753,2309,41161).
$$
Let $v(y)$ be the twelve-bit vector with a 1 at $\ell$ when $y$ is a nonsquare modulo $\ell$. We use this only for units at every test. Bits add modulo two. Set $f(i)=v(U_i)$ for $7\nmid i$.

The [certificate](audit_signed_cycle.py) checks at every test prime that $U_{840}=0$ and $U_{841}$ is a square unit, by direct recurrence. Consequently $U_{840+j}=U_{841}U_j$ in each residue field. It also checks that every $U_j$ for $1\le j<840$, $7\nmid j$, is a unit at all tests. Thus $f$ is defined and periodic modulo 840. Since $U_{-j}=-2^{-j}U_j$ and every test prime is one modulo four,
$$
 f(-j)=f(j)+jv(2).
$$

Write $k=2^a3^b5^c$, $h=\operatorname{rad}(k)$, $e=k/h$. Let $T=\{1,2,4\}$ modulo seven. Use the multiplicative lift $t:T\to(\mathbb Z/840)^\times$ equal to one modulo 120 and the identity modulo seven. Form
$$
 F_{h,e}(z)=\sum_{d\mid h} f(ed\,t(z)),\qquad
 G_{h,e}(z)=F_{h,e}(z)+\sum_{w\in T}F_{h,e}(w).
$$
Let $\mathcal B$ consist of all $G_{h,e}(z)$ for $h,e$ as above and $z\in T$.

To specify $\mathcal A$ take the primes $p$ outside $L$ with
$$
 p\bmod840\in\{121,361,479,719\},\qquad v(p)\notin\mathcal B .
$$
These four residues are precisely $\pm t(2),\pm t(4)$. The certificate checks
$$
 |\mathcal B|=283,\qquad 0\notin\mathcal B,\qquad
 v(2)\notin\{G_{1,1}(z),G_{2,1}(z):z\in T\}.
$$
This is finite since only $e\bmod840$ matters. For each $h\mid30$ take the closure of 1 under multiplication by primes of $h$ modulo 840. This gives precisely the residues of the allowed $e$, for a total of 328 pairs over all $h$. The density now follows by the Chinese remainder theorem and the prime number theorem in arithmetic progressions, since four of the 192 reduced classes modulo 840 qualify and $(4096-283)/4096$ of the independent vectors qualify.

## 2. Why the vector test works

Write $m=\operatorname{rad}(N)$, $s=N/m$. For a product $j$ of primes of $\mathcal A$, write $j\equiv\varepsilon_j t(z_j)\bmod840$ with $\varepsilon_j\in\{\pm1\}$ and $z_j\in T$. Both coordinates are multiplicative. Let $b_j$ be 1 when $\varepsilon_j=-1$ and zero otherwise.

For $n=kN$, apply [Möbius inversion](odd-orbit.md#1-the-only-possible-extra-odd-factor) to its homogeneous cyclotomic factor $C_n$. Every term in the quotient is a unit at all tests. Since $s$ and all $u\mid m$ are odd, the formula for negative residues gives
$$
 v(C_n)=\sum_{u\mid m} F_{h,e}(z_{su})+
 \left(e\sum_{d\mid h} d\right)\left(\sum_{u\mid m} b_{su}\right)v(2).
$$
The first sum is $G_{h,e}(z_s/z_m)$ by the [three-bit rule](three-cycle.md#1-the-reduction-and-the-three-bits) applied coordinate by coordinate. Indeed every index prime of $N$ acts by one of the two nonidentity rotations.

The correction term can occur only if $h=1$ or $2$ and $e=1$, since an odd prime of $h$ makes its divisor sum even. Also $b_{su}=b_s+\sum_{p\mid u} b_p$ in the binary field. Summing over $u\mid m$ cancels every summand unless $m$ has exactly one prime, say $q$. Thus the only possible corrections occur at $n=q^j,2q^j$.

If the witness is missing, [the order calculation](odd-orbit.md#1-the-only-possible-extra-odd-factor) gives $C_n=\pm q^i y^2$ with $i=0,1$ and $q$ the largest prime of $N$. Two cannot occur since the odd part of $n$ exceeds three. In the absence of a correction, $v(C_n)\in\mathcal B$ and both $0$ and $v(q)$ are excluded. In the two correction cases $q$ itself cannot occur. Indeed the reduced order at $q$ would have to be one or two, requiring $q\mid\Delta=-7$ or $q\mid P=1$. Thus the correction would force $G_{h,e}(z_s/z_m)=v(2)$, excluded by the last certificate check. This proves the claim.

Run [audit_signed_cycle.py](audit_signed_cycle.py) with Python 3 for all finite inputs. There is no Lean or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and checks.
