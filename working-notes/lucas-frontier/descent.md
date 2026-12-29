# Quadratic descent past cancellation

**Proposed theorem for independent review.** Let $4\mid P$, let $Q=h^2 D$ be positive and odd with $D$ squarefree, and assume $(P,Q)=1$ and $P^2>4Q$. Take any index $n$ whose radical $m$ is one of
$$
 7,11,13,17,19,21,23,33,35,39.
$$
If **no prime of $D$ is congruent to $1$ or $-1$ modulo $m$**, we claim there is a prime outside $P^2-4Q$ first appearing at $n$ to odd multiplicity. There is no bound on the number of missing primes or the exponents in $n$. Both odd residue classes of $D$ modulo four are allowed.

**Example.** At $P=72$, $Q=29\cdot41$, $m=35$ the prime actions are $-6,6$ and $6^2=1\bmod35$. The old idea of applying a binary difference for each missing prime would give $(1+T_6)^2=0$, since the tests are invariant under negation. This proof gives **every $n=5^a7^b$ with $a,b\ge1$**, uniformly for the admissible coefficients above at $m=35$. We take one difference for each subgroup of prime order in the real Galois group, no matter how often a subgroup occurs among the local conditions.

| Prime action at level 35 | Required local condition | Factor of the new unit providing it |
|---|---|---|
| 29, 41 | Both decomposition groups contain 6 | $1-\sigma_6$, once |
| 2 | The decomposition group contains 6 and 16 | Either factor |
| Any further nonsplit prime | Contains 6 or 16 | $1-\sigma_6$ or $1-\sigma_{16}$ |

Here nonsplit means *not completely split*. A difference acts on a unit by division by its conjugate.

## 1. Descent criterion

As in [the missing-prime argument](missing.md), sample by $n/m$ to reduce to $m$. The stride is odd and supported on $m$, so the squarefree part of $Q$ stays $D$, divisibility of $P$ by four persists, and witnesses transfer. Normalize $P>0$.

Let $K=\mathbb Q(\xi)$ with $\xi=\zeta_m+\zeta_m^{-1}$, $H=\sqrt Q>0$, $F=K(H)$. Write
$$
 B=P+H\xi,\qquad C=P^2-Q\xi^2.
$$
Both are totally positive and units above two. The trace $\xi$ is a unit since $1+\zeta_m^2=(1-\zeta_m^4)/(1-\zeta_m^2)$, a quotient of conjugates where the denominator divides the numerator. The norm of $C$ to $\mathbb Q$ is the homogeneous cyclotomic factor $A_m$ by inverse pairing and doubling.

At any odd prime $r\mid A_m$, $r\nmid Q$. There is a unique prime of $K$ dividing $C$ above $r$, of residue degree one, since $\xi^2-2$ generates the integer ring and its residue is $P^2/Q-2$. As in [the odd-conductor argument](quadratic.md), the reduced characteristic-root ratio has order $m/r^{v_r(m)}$, which divides $r\pm1$. Under failure all valuations of $C$ are even except possibly over the largest prime $q$ of $m$ with $d=m/q\mid q\pm1$. At each prime of $F$ over a divisor of $C$, the two factors $P\pm H\xi$ are coprime there. If $F/K$ is quadratic this forces splitting, since otherwise its involution fixes that prime. Consequently at most one prime dividing $B$ can have odd valuation, above that same $q$. If $F=K$ the assertion follows directly by coprimality.

Take $g\in G=\operatorname{Gal}(K/\mathbb Q)=(\mathbb Z/m)^\times/\{\pm1\}$. When $d\mid q\pm1$, require $g\equiv\pm1\bmod d$, so it is in the inertia group at $q$ and fixes each prime there. Lift $g$ to $\tilde g$ on $F$, choosing a lift fixing the possible odd-valuation prime of $B$. This is possible by transitivity of the relative Galois group on the primes above a fixed prime of $K$. Set
$$
 A=\tilde g(B)/B,\qquad R=(\tilde g(H)/H)\,g(\xi)/\xi\in K^\times.
$$
The factor $\tilde g(H)/H$ is a global sign. All valuations of $A$ are even, and at dyadic places $A/R\equiv1\bmod4$.

**Where the class number enters.** Assume $K$ has odd ordinary class number. Then $A=a z^2$ for some $a\in K^\times$, $z\in F^\times$. This is immediate for $F=K$. Otherwise
$$
 N_{F/K}A=g(C)/C.
$$
The latter element is totally positive with even valuations everywhere finite. At dyadic places it is a square modulo four, dividing by $(g(\xi)/\xi)^2$ giving a unit congruent to 1 modulo four. Its square root thus defines an everywhere unramified extension, including split real places. At two use the equation $T^2-T-(v-1)/4=0$ for a unit $v\equiv1\bmod4$. By the Hilbert class field theorem the extension must be trivial. Write $g(C)/C=c^2$ with $c\in K^\times$. By Hilbert 90, $A/c=z/\bar z=z^2/N_{F/K}z$ where the bar denotes the quadratic involution. This proves the descent. In particular $a$ is totally positive.

**The sign test.** For any unit $e$ of $K$ that is a local norm from $F$ at every finite place, failure implies
$$
 \prod_{v:K\hookrightarrow\mathbb R,\ v(R)<0}\operatorname{sgn} v(e)=+1.\tag{1}
$$
Indeed, apply Hilbert reciprocity in $K$ to $(a/R,e)$. At a nonsplit finite place, write $e=N y$ locally with $y$ a unit. By the projection formula the local symbol equals $(A/R,y)$ upstairs. At a split place, or if $F=K$, evaluate directly in one copy of $K_v$. All these symbols are trivial. At odd places the first entry has even valuation, and at two it gives a split or unramified quadratic extension. The real factors yield (1) by positivity of $a$.

## 2. One local norm condition per subgroup

Assume $G$ cyclic of order $s>1$. For each prime $r\mid s$ choose a generator $t_r$ of the unique subgroup of order $r$. Put
$$
 E=\zeta_m^{(1-u)/2}\frac{1-\zeta_m^u}{1-\zeta_m},
 \qquad e=\left(\prod_{r\mid s,\ r\text{ prime}}(1-\sigma_{t_r})\right)E,
$$
where $u$ is a positive odd unit modulo $m$ and $\sigma_t$ denotes the automorphism with index $t$. This is multiplicative group-ring notation. For example $(1-\sigma_t)E=E/\sigma_t(E)$. The real cyclotomic unit $E$ has integral inverse by using the inverse multiplier modulo $m$. The absolute-field norm of $e$ to $\mathbb Q$ equals $+1$, so the global sign in $R$ will not matter.

At every finite place of $K$ whose decomposition group over $\mathbb Q$ is nontrivial, one $\sigma_{t_r}$ belongs to that group. Hence $e$ has **local norm one down to $\mathbb Q_l$** at that place over $l$, being a quotient by a local conjugate. The projection formula gives
$$
 (D,e)_{K_v}=(D,N_{K_v/\mathbb Q_l}e)_{\mathbb Q_l}=1.
$$
Thus $e$ is a local norm from $F$ there. An odd prime $l\nmid D$ imposes no condition since $F/K$ is unramified or split there. The prime 2 is not completely split since $m\ge7$. The primes dividing $m$ have nontrivial inertia, and other primes of $D$ have nontrivial decomposition group by the residue assumption. This proves every local norm condition of (1). More generally one can allow completely split primes of $D$ if $e$ is a square in each of their residue fields.

Define
$$
 b(x)=\sum_{m/4<j<m/2,\ (j,m)=1}
 \left(\left\lfloor\frac{jxu}m\right\rfloor-\left\lfloor\frac{jx}m\right\rfloor\right)\bmod2,
 \qquad
 Z(x)=\sum_{I\subseteq\{r:r\mid s,\ r\text{ prime}\}}
 b\left(x\prod_{r\in I}t_r\right)\bmod2.
$$
The parity in $b$ is unchanged by choosing a different lift or negating $x$. The embedding of $E$ indexed by $j$ is the real sine quotient $\sin(\pi ju/m)/\sin(\pi j/m)$. Hence the real test (1) is precisely $Z(1)=Z(g^{-1})$ by reindexing the places where $g(\xi)$ is negative. A disagreement gives a witness.

## 3. Finite certificates

The [verification script](descent.py) uses only integer arithmetic and exact polynomial calculations. It checks cyclicity with the generator $a$ below, takes $t_r$ to be the positive representative up to sign of $a^{s/r}$, verifies the allowed inertia condition with $w=g^{-1}$, and checks the sign disagreement.

| $m$ | $a$ | $u$ | $w$ | $Z(1),Z(w)$ |
|---:|---:|---:|---:|---|
| 7 | 2 | 3 | 2 | 0, 1 |
| 11 | 2 | 3 | 2 | 1, 0 |
| 13 | 2 | 3 | 2 | 0, 1 |
| 17 | 3 | 3 | 2 | 1, 0 |
| 19 | 2 | 3 | 5 | 1, 0 |
| 21 | 2 | 5 | 2 | 0, 1 |
| 23 | 2 | 3 | 5 | 0, 1 |
| 33 | 5 | 5 | 4 | 0, 1 |
| 35 | 2 | 3 | 4 | 0, 1 |
| 39 | 2 | 5 | 2 | 1, 0 |

To certify class number one, write $R_m$ for the monic polynomial determined by $z^s R_m(z+z^{-1})=\Phi_m(z)$. Its discriminant is the field discriminant because the real trace generates the integer ring. By Minkowski every ideal class has an integral ideal representative of norm at most
$$
 s!\sqrt{\operatorname{disc}(R_m)}/s^s.
$$
For a rational prime $l$ the common residue degree is the order of $l$ up to sign modulo $m/(l,m)$ (one if this modulus is one), by cyclotomic inertia and Frobenius at the remaining conductor. The script computes all prime-ideal norms below this bound. Each row of [the certificate](gen.txt) gives triples consisting of a target norm, an absolute norm and the coefficient list of an element in the basis $1,\xi,\zeta_m^2+\zeta_m^{-2},\ldots,\zeta_m^{s-1}+\zeta_m^{1-s}$. A resultant verifies the norm. After removing powers of already certified norms the target must remain once. Unique ideal factorization gives a principal prime with this norm, and Galois conjugacy gives all primes over that rational prime. This proves the class number assertion by induction.

Run with Python 3.10+ and SymPy, from this directory, with assertions enabled.

~~~sh
python3 descent.py
~~~

The [output](descent.txt) reports the certificates and 226,018 supplementary direct checks of the recurrence. The proof uses the certificates, not the size of this sample. This is a written argument and has not been formalized. Background results include the Hilbert class field theorem, Hilbert reciprocity with its local projection formula, Hilbert 90, the Minkowski ideal-class bound and the standard cyclotomic decomposition law. See J. Neukirch, *Algebraic Number Theory*, and L. C. Washington, *Introduction to Cyclotomic Fields*.

## 4. A prime-level extension without a numerical cutoff

Here is a further consequence of the descent argument. Suppose $m=p\ge7$ is prime and $K_p$ has odd class number. Keep the hypotheses on $P,Q$ from the opening, and replace the residue restriction with the following. There is a **single** $t\in\{2,3\}$ such that at every prime $l\mid 2D$ distinct from $p$, the subgroup generated by $-1,l$ modulo $p$ contains $t$. The condition at 2 may be omitted if $D\equiv1\bmod4$ because then $F/K$ is unramified or split there. For example, when $(p-1)/2$ is an odd prime, taking $t=2$ permits every $D$ with no prime congruent to $\pm1\bmod p$. This observation assumes the indicated class number condition. It does not assert infinitely many safe primes.

Use just $e=(1-\sigma_t)E$ in §2. This is a local norm at every finite place by exactly the same projection argument, since $p$ is totally ramified and $\sigma_t$ is in each required decomposition group. Every $g$ is allowed because $d=1$. Write $T(x,u)$ for $b(x)$ above, now displaying the dependence on $u$. Equation (1) forces
$$
 T(tx,u)+T(x,u)=\lambda(u)
$$
independently of $x\in\mathbb F_p^\times$. The identity $T(x,uv)=T(x,u)+T(xu,v)$ makes $\lambda$ an additive bit character of the multiplicative group, necessarily trivial or the Legendre bit.

For $t=3$, take unit pairs in the [prime-level comparison](missing.md), §5. The same subtraction at $x=u,1$ now gives $J_p(u)=\lambda(u)$, since the two differences with second arguments 1 and 3 sum to $T(2,u)+T(2/3,u)$. This contradicts the prime test of [the base paper, §3](../fibonacci/unrestricted.md).

For $t=2$, use $I$ and $J=I(1,1)$ from [the prime-level square argument](even/all-odd.md). Work modulo $2\mathbb Z_{(2)}$ and write $b=2J\bmod2$. We have $I(ux,1)-I(x,1)\equiv T(2x,u)$. Hence
$$
 I(2x,1)-I(x,1)\equiv b+\lambda(x),
$$
by taking the change from $1$ to $x$ and using $I(2,1)=-J$. By scaling and $I(e,c)=-I(2c,e)$, the sum $I(c,e)+I(e,c)$ is $b+\lambda(c/e)$ modulo two. Put $f(y)=I(1,y)-J$ modulo two. The signed four-term relation at $(y+1,y)$ gives
$$
 f(y+1)-f(y)=b+\lambda(y+1)+\lambda(y)
$$
for $1\le y\le p-2$. Therefore $f(y)=b(y-1)+\lambda(y)$ for $1\le y\le p-1$. But scaling gives $f(z)-f(2z)=b+\lambda(2z)$ for $1\le z\le(p-1)/2$, so $\lambda(z)=b(z-1)$ on that range. If $p\ge11$, take $z=4$ to obtain $b=0$. At $p=7$, $J=1$ gives the same conclusion. Thus $f(y)=\lambda(y)$ everywhere, and $f(z)-f(2z)=\lambda(2z)$ for every nonzero residue $z$ by scaling, forcing $\lambda=0$. It follows that $T(x,u)=0$ identically, contradicting §§4–5 of the square argument. This additional branch uses the earlier written arguments and merits separate review.

The final loop of the script tests the nonconstancy of $x\mapsto T(tx,u)+T(x,u)$ for some $u$ separately at $t=2$ and $3$, for each prime from 7 through 10,000. All 2,452 tests pass. This checks the finite claim used at these levels and makes no assumption on their class numbers.
