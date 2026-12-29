# A finite check for every product in four classes modulo seven

**Computer-assisted proof draft.** The main observation is that adding a distinct prime factor to the index applies a fixed operation to a short table of signs. An exponent increase just changes where we read the table. If every table reachable by these operations gives a contradiction, we have treated infinitely many indices at once.

Let $P,Q$ be coprime nonzero integers with $Q$ even and $\Delta=P^2-4Q\ne0$. Assume the roots $\alpha,\beta$ of $X^2-PX+Q$ have nontorsion ratio. Set $U_0=0,\ U_1=1,\ U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime outside $\Delta$ first dividing $U$ there and occurring there to odd order. Write
$$
 \mathcal A=\{p\text{ prime}:p\bmod7\in\{2,3,4,5\}\}.
$$
This set starts with $2,3,5,11,17,19,23,31$ and has relative prime density $2/3$. All indices below have **every prime factor in $\mathcal A$**. There is no bound on multiplicities.

## Two examples

* For $(P,Q)=(33,128)$ every $n>2$ supported on $\mathcal A$ except $3$ has a witness. Indeed $U_3=31^2$.
* For $(P,Q)=(1,6)$ every $n>2$ supported on $\mathcal A$ except $8$ has a witness if the largest prime factor is at most 5000. This includes arbitrarily large indices. At $8$ the quotient $U_8/U_4=49$ has only even valuations. For larger primes the same conclusion holds unless $n=H_q q^a$ with $a\ge1$ and $H_q$ the first index of the largest prime $q$. Even then we give a finite test for each $q$ covering **all** $a$. The set of $q$ that can reach this remaining case has relative prime density zero.

![One operation per distinct prime, then a single lookup for all the extra powers.](states.svg)

The pointwise test and the density statement are separate. The latter does not settle any particular remaining prime. [Granville's question, §7](https://arxiv.org/abs/1212.6306) asks for all sufficiently large indices of each fixed non-periodic sequence. Our restriction to four classes still excludes infinitely many primes and their multiples.

## 1. The common obstruction

For $n>2$ put $m=\operatorname{rad}(n)$, $s=n/m$. Use the homogeneous cyclotomic polynomial and Möbius inversion to write
$$
 C_n=\Phi_n(\alpha,\beta)=\prod_{d\mid m}U_{sd}^{\mu(m/d)}.
$$
It is an integer. We prove that **neither $C_n$ nor $-C_n$ is a square** for both examples, except at the indicated index. More generally, select either row in the table below and impose
$$
 P_0^2 Q\equiv Q_0 P^2\pmod\ell\quad\text{for each listed }\ell.
$$

| $(P_0,Q_0)$ | $R$ | Test primes $\ell$ | Omit |
|---|---:|---|---:|
| $(33,128)$ | 84 | 13, 41, 97, 127, 503, 3067 | 3 |
| $(1,6)$ | 168 | 29, 83, 251, 419, 503, 1049, 49139, 15329, 519793, 164093 | 8 |

At each test prime $P_0$ is a unit, hence so is $P$ by coprimality. The two pairs of roots differ by scaling by $P/P_0$ modulo $\ell$, with multiplicities. Equivalently the recurrence gives a factor $(P/P_0)^{j-1}$ at $U_j$. Thus $C_n$ changes by $(P/P_0)^{\varphi(n)}$, a square for $n>2$. It suffices to work with the representative in the table.

For a unit $y$ at all the tests let $v(y)$ record one bit per prime, 0 for a square and 1 otherwise. Vector addition is modulo two. The [executable certificate](audit_states.py) checks directly that at each test prime $U_R=0$, $U_{R+1}$ is a square unit, and $U_j\ne0$ for $1\le j<R$ with $7\nmid j$. The recurrence gives $U_{R+j}=U_{R+1}U_j$ modulo the prime. Hence $f(j)=v(U_j)$ depends only on $j\bmod R$ whenever $7\nmid j$.

Define $D_p f(j)=f(j)+f(pj)$. Inversion and multiplication give the same operation on square classes, so
$$
 v(C_n)=\left(\prod_{p\mid m}D_p\right)f(s).
$$
The operators commute. For $n=2^3\cdot 5^2\cdot11$, for example, read $D_2 D_5 D_{11} f$ at $s=20$, with no need to expand $U_{2200}$. The figure uses $+$ for a square residue and $-$ for a nonsquare.

### Checking all reachable tables

Take every unit $u\bmod R$ with $u\bmod7\in\{2,3,4,5\}$. Start with **all** $D_u f$ and repeatedly apply all $D_u$ until the collection stops growing. By induction this includes every nonempty list of primes of $\mathcal A$ other than 2 and 3. Distinct primes can have the same residue, so we permit the same operation repeatedly.

Put $h=\gcd(m,6)$. Apply the remaining $D_p$ for $p\mid h$ once each and read the result at every $j\bmod R$ with $7\nmid j$ and $\gcd(j,6/h)=1$. This includes $s$. Here are the sizes of the collections and the numbers of distinct output vectors.

| Row | Tables before 2 and 3 | $h=1$ | $h=2$ | $h=3$ | $h=6$ |
|---|---:|---:|---:|---:|---:|
| First | 26 | 36 | 47 | 18 | 27 |
| Second | 1566 | 276 | 302 | 254 | 296 |

No output is $0$ or $v(-1)$. For indices supported on 2 and 3 alone start from $f$ itself and generate the residues of $s$ by closing 1 under multiplication by primes of $h$. The only forbidden $(h,s\bmod R)$ are $(1,1),(3,1)$ in the first row and $(1,1),(2,1),(2,4)$ in the second. Positive powers of 3 are divisible by 3, and a power of 2 congruent to 4 modulo 168 must be 4 by reduction modulo 8. These pairs give exactly $1,3$ and $1,2,8$, respectively.

## 2. From a nonsquare to a new prime

Since $Q$ is even all positive-index terms are odd. By [cyclotomic reduction](return-rank.md#1-locate-the-old-factor), if an odd prime $q$ divides $C_n$ then $q\nmid Q$ and the reduced root ratio has order $n/q^{v_q(n)}$. Off $n$ this gives a witness whenever the valuation is odd. For $q\mid n$ that order divides $q-1$ or $q+1$, so $q$ is the largest prime factor of $n$. Thus once both signs of a square are excluded, failure requires
$$
 C_n=\pm q y^2,\qquad n=H q^a,\qquad a\ge1,
$$
where $H$ is that order. It is 1 for $q\mid\Delta$, 2 for $q\mid P$, and the first index $H_q$ of divisibility otherwise.

**Real roots with $4\mid Q$.** The argument works for either row of congruences. If $H>2$, use the [real return theorem](return-rank.md). Its size condition holds since $H=3$ requires $q\ge5$ and $H\ge4$ gives $n\ge12$ with $PQ$ even. If $H=1,2$, put $A=\alpha^{q^{a-1}}$, $B=\beta^{q^{a-1}}$ for $H=1$ and negate $B$ for $H=2$. Then
$$
 C_n=T_q,\qquad T_j=(A^j-B^j)/(A-B).
$$
Replace $P$ by its absolute value, which preserves $C_n$ for $n>2$. For odd $j$, $T_j$ is positive and an integer polynomial in $D=(A+B)^2$ and $M=AB$. Here $M=\pm Q^{q^{a-1}}$ and $D=V_{q^{a-1}}^2$ or $V_{q^{a-1}}^2-4Q^{q^{a-1}}$, where $V_i=\alpha^i+\beta^i$. Thus $D$ is odd and a square unit modulo every odd prime of $M$.

The [odd-index descent](squarefree-signs.md#prime-mp) applies to these sampled roots. Indeed $T_j\equiv D^{(j-1)/2}\bmod M$ gives $T_j\equiv1\bmod4$, also modulo 8 when $8\mid M$, so $(M/T_j)=1$ by reciprocity. For odd coprime $i,j$ the symbol $(T_i/T_j)$ is unchanged on exchanging indices, shifting $i$ by $2j$, or negating $i$. For the latter operations the multipliers modulo $T_j$ are $M^j$ and $-M^{-i}$ since $A^j=B^j$ there. The identities hold in the integral root ring with $M$ inverted and descend to the rational residues by integrality. Least absolute residues give descent to 1. Yet $T_q=q y^2$ forces $A=B$ in reduction at $q$ since $T_q$ reduces to $(A-B)^{q-1}$. Choose a positive $i\equiv1\bmod4$ nonsquare modulo $q$. Then $T_i\equiv iM^{(i-1)/2}\bmod q$ gives $(T_i/T_q)=-1$, impossible. This finishes the real example.

**The complex example $(1,6)$.** Here $3\mid Q$ and $P=1$. Set aside $q=23$ with $H=1$. For any other $q\ge5$ in $\mathcal A$, compute $H$ by iterating the recurrence modulo $q$ until its first zero. Reject $q$ as a possible obstruction if any prime of $H$ lies outside $\mathcal A$. Otherwise calculate $v(C_{Hq^a})$ at all ten tests and compare with $v(\pm q)$, rejecting $q$ if there is never agreement. All the tests are outside $\mathcal A$. The calculation covers all exponents by starting at $s=H/\operatorname{rad}(H)$ and iterating multiplication by $q$ modulo 168 until the residue repeats.

Through 5000 the surviving primes, including the one set aside, are the following. Repeat the comparison with the indicated extra tests.

| $q$ | $H$ | Extra tests | Residue tuples checked |
|---:|---:|---|---:|
| 23 | 1 | 5 | 2 |
| 163 | 81 | 13 | 2 |
| 2069 | 207 | 13 | 2 |
| 4799 | 2400 | 29, 61 | 3 |

For each extra test $\ell$, stop at the first zero $U_i$ modulo $\ell$ and use period $2i$. The recurrence verifies that $U_{2i}=0$ and $U_{2i+1}$ is a square unit there. Iterate $s$ simultaneously at these periods. The certificate checks every required term is a unit and that the output differs from the symbol of $q$ somewhere in each tuple. The extra primes are 1 modulo 4, so the same excludes $-q$. This finishes the second example. The bound 5000 limits only this last search for possible old primes.

## 3. How many primes can come back?

Fix **any** coprime Lucas sequence with nontorsion root ratio, of either discriminant sign. If a set of primes $\mathcal S$ omits a set of primes with divergent reciprocal sum, then the primes $q\nmid 2Q\Delta$ for which $H_q$ is supported on $\mathcal S$ have relative prime density zero. In our example take $\mathcal S=\mathcal A$. The omitted primes 1 modulo 7 already suffice by Dirichlet's theorem on reciprocal sums.

Write $K=\mathbb Q(\sqrt\Delta)$ and $\gamma=\alpha/\beta$. For every sufficiently large omitted prime $d$ the field
$$
 L_d=K(\zeta_d,\gamma^{1/d})
$$
has degree at least $d(d-1)$ over the rationals. Indeed $\gamma$ belongs to the finitely generated group of units of $K$ outside the finite set of primes supporting its divisor. A $d$th root in $K$ would belong to the same group. As $\gamma$ has infinite order, this is impossible for large $d$. A root in $K(\zeta_d)$ is also impossible by taking norms and using that the degree over $K$ divides $d-1$. Since the base field contains all $d$th roots of unity, adjoining the radical gives a Galois extension of degree $d$. The full field is Galois over the rationals since every conjugate of $\gamma$ is itself or its inverse.

Let $\sigma=(\Delta/q)$. If $d\mid q-\sigma$ but $d\nmid H_q$, the reduction of $\gamma$ is a $d$th power in the cyclic group of order $q-\sigma$ (the nonzero prime field elements or the norm-one group). All $d$th roots in the residue field closure lie in this group since it contains the $d$th roots of unity. Away from finitely many primes for each $d$, Frobenius therefore sends $\zeta_d$ to $\zeta_d^\sigma$ and the chosen radical to its $\sigma$ power. Indeed reduction distinguishes the different roots. Its action on $K$ is specified by the same sign. This leaves at most two automorphisms, each central since simultaneous inversion commutes with sending the radical to a root of unity times itself or its inverse. By Chebotarev the upper relative density of this event is at most $2/(d(d-1))$.

Take a finite set $T$ of sufficiently large omitted primes, all above an integer $D$. If $H_q$ is supported on $\mathcal S$, then either one of these events occurs or $q$ avoids $\sigma$ modulo every $d\in T$. Taking both possible signs separately, the upper relative density is at most
$$
 \sum_{d\in T}\frac{2}{d(d-1)}+
 2\prod_{d\in T}\left(1-\frac1{d-1}\right)
$$
by the prime number theorem in arithmetic progressions. For fixed $D$ the product can be made arbitrarily small and the sum is at most $2/D$. Now let $D$ grow.

Consequently for $(1,6)$ one can remove a set of relative density zero from $\mathcal A$ and retain **every** prime of $\mathcal A$ through 5000, while covering all products above two except 8. Simply remove each $q>5000$ in $\mathcal A$ with $H_q$ supported on $\mathcal A$. Neither the density estimate nor the finite calculation shows that every removed $q$ works.

Run [audit_states.py](audit_states.py) with Python 3 and assertions on. Its checks cover the finite tables and return comparisons. The real return proof is a separate dependency. This note has no end-to-end Lean verification or claim of priority. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments and checks.
