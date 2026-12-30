# When the reference has constant sign, recover the whole cutoff

**Proof draft for independent review.** Take coprime nonzero integers $P,Q$ with $P^2<4Q$ and nontorsion root ratio. Suppose $P$ is even or $4\mid Q$. Write $U_0=0$, $U_1=1$, $U_{j+2}=PU_{j+1}-QU_j$. Take primes and exponents
$$
 65536<p<q,\qquad q\not\equiv\pm1\bmod p,\qquad
 n=2^c N,\quad N=p^a q^b,\quad a,b\ge1,\quad c\ge0 .
$$

Use the following test at a prime $t$ with other prime $r$. In the notation of [the signature period](sparse-steps.md#2-the-period-from-a-single-prime), with generator $g$ and primitive signature polynomial $B$, set $h=(t-1)/2$. For $V=B$ or $V=(1+T^j)B$, where $g^j=\pm2$ modulo $t$, let
$$
 d(V)=\min\{d>0:\gcd(V,T^h-1)\mid T^d-1\}
$$
over the binary field. The test passes when $h/d(V)\ge3$, or when $h/d(V)=2$ and $r^2\not\equiv-1\bmod t$. Call the first polynomial the ordinary test and the second the modified test. The modified test implies the ordinary one.

**Claim.** A prime outside $P^2-4Q$ first divides $U$ at $n$ and occurs there with odd valuation whenever $n>4\pi\sqrt Q$ and the following apply.

* At $p$ require the ordinary test, strengthened to the modified test when $c\ge3$ unless $2\in\pm\langle q\rangle\bmod p$.
* Only when $b\ge2$, require at $q$ either the ordinary test or $2\in\pm\langle p\rangle\bmod q$.

All exponent sizes are allowed. In particular for $N=p^a q$ no signature test at $q$ is needed. The size condition can use $2\pi\sqrt Q$ instead when $c\ne1$.

**Idea.** The [unbounded-prime proof](unbounded.md) fixes the cutoff modulo $pq$. A reference of constant sign gives no contradiction at that point, but it also supplies the same exact sine law at every higher level. On adding a prime factor, two slopes force a short list of possible digits. A third slope reads just one tail of the list and eliminates the wrong digit.

![One crossing tests the wrong lift of an endpoint](zero-lifts.svg)

## 1. The sign law

Write $x=\arccos(|P|/(2\sqrt Q))/\pi$. Use the [constant-sign references](class-growth.md#1-from-failure-to-unramified-classes). In the real cyclotomic field of conductor $n$ divide
$$
 P^2-Q(2+\xi),\quad \xi=\zeta_n+\zeta_n^{-1},
$$
by 1 for $4\mid Q$, or $\epsilon(2+\xi)$ for $P$ even, where $\epsilon=\pm1$ is congruent to $-Q\bmod4$. These references are units since $n$ has two distinct odd primes, and the quotient is 1 modulo four. If a witness is absent all its odd valuations are even by the [order and unique-place calculation](separated-signs.md#1-just-one-possible-old-prime). Indeed only $q$ could return and that would require $p\mid q\pm1$. Thus the sign vector has zero binary overlap with all conjugates and is orthogonal to every unit signature, by quadratic Hilbert reciprocity.

For $c=0,1$ use the odd conductor $N$. Its signs, up to common rescaling and complement, are the units in the prefix through $K=\lfloor N\rho\rfloor$, where $\rho=x$ or $1/2-x$ respectively. At $2N$ substitute $j=N-2y$. At **every** level $D\mid N$ with radical $pq$, the projected prefix folds to the units up to
$$
         K_D=\min(K\bmod D,D-1-(K\bmod D)).
$$
Indeed each full period contributes both opposite residues and a final long prefix folds by reflection. Pairing with units downstairs or taking the relative norm gives both orthogonality statements at this level. In particular the folded list has even overlap with all multiplicative translates and
$$
 \sum_{1\le j\le K_D,\ (j,D)=1}\lfloor uj/D\rfloor=0\bmod2 \tag{1}
$$
for every positive odd unit $u$. Complementation preserves the overlap law since there are evenly many opposite pairs. For (1) the full signature weight is even by the [permutation sign argument](sampled-quarter.md#2-why-an-odd-multiple-of-m-is-impossible), also for prime powers in the factorization since the two odd prime factors supply two even group orders. Translation uses the floor cocycle.

At $D=pq$ the projection to $p$ is orthogonal to the sine signatures there. This projection drops constants by even relative degree. It is the two-interval word of [the smaller-prime proof](comparable.md#1-two-consequences-of-a-missing-witness) and vanishes by the ordinary test and [six symmetries](six-symmetries.md). Consequently the entire [unbounded interval proof](unbounded.md) applies up to its endpoint step. Here **keep** the two endpoints. Thus $K_{pq}=0$ or $(pq-1)/2$.

## 2. Lifting by an odd prime

Suppose $D=tW$, where $W$ still has both prime factors and $t$ is one of them. Assume $K_W=0$ or $(W-1)/2$. Write $k=K_D$. Then $k\bmod W$ is $0,-1$ or $(W-1)/2$. Put
$$
 g=\lfloor k/W\rfloor,\quad l=\lfloor k/W+1/2\rfloor,\quad
 H(z)=[z\bmod t>(t-1)/2],\quad C(z)=H(z)+H(z/r)
$$
on nonzero residues modulo $t$, with $r$ the other prime. Let $A(z)$ count the units through $k$ with residue $z$, modulo two. Complete blocks of $W$ contribute evenly. In the first two residue cases $A=0$, and in the last $A=C$ up to a constant by deleting the multiples of $r$ from a half block.

The [crossing calculation](dualproj.md#3-counting-from-the-two-starts-of-a-block), now with zero reference and no old place, gives
$$
  \sum_{i=1}^g A(iy),\qquad
  \sum_{i=1}^l (A+C)((2i-1)y/2) \tag{2}
$$
constant in $y\ne0\bmod t$. Indeed use $1+aW$ and $2(1+aW)+D$ with $a$ positive even and $y=-1/a\bmod t$. Base floors have fixed total parity since $A(z)=A(-z)$ and lifts of fixed parity give floor differences even under negation. In the first sum crossings start on block boundaries. In the paired calculation even heights cancel and odd heights start just past half blocks.

For $0\le j\le h=(t-1)/2$, constancy of $\sum_{i=1}^j C(iy)$ implies $j=0,h$. To see this, subtract its value at $y/2$ from that at $uy/2$ for any odd unit $u$. Since $H(z/2)$ is the parity of the least residue of $z$, the difference gives orthogonality of $f_j(z)+f_j(rz)$ to all translated sine signatures, where $f_j$ selects the first $j$ opposite pairs. The ordinary test makes the word constant by [six symmetries](six-symmetries.md) and an odd-weight signature makes it zero. Equality at a proper nonempty prefix would force $r^2=1\bmod t$ by summing squares. Alternatively if $2\in\pm\langle r\rangle$, the translated signature of multiplier three on the prefix has invariant sums under $r$, hence under doubling. This contradicts [dyadic detection](dyadic.md#the-interval-theorem). The same dichotomy holds for the second set of positions in (2), since $(2i-1)/2$ runs through the negatives of the last $l$ representatives and $C$ is even.

Thus when $k=0,-1\bmod W$ we have $l=0,h$ and when $k=(W-1)/2\bmod W$ we have $g=0,h$. The desired endpoints are $0,(D-1)/2$. Apart from them only the following two unit lists remain.

* **Through $(W-1)/2$.** Use the given prefix.
* **Through $hW$ or $hW-1$.** Complement and double the list modulo sign. This gives exactly the odd units $0<j<W$, since $D-2hW=W$ is a nonunit.

Both lists have even oriented counts at opposite classes in the sense that the counts agree modulo two. This was shown for the first list. For the second, reflection $j\mapsto W-j$ exchanges odd and even positions, while the full counts at every nonzero class are even.

In the first list take $u=3+aW$ with $a$ positive even and prime to $t$. In the second take $u=2+aW$ with $a$ positive odd and prime to $t$. These are odd units since both prime factors exceed three. The base floor $\lfloor aj/t\rfloor$ again has total parity independent of $a$. There is just one possible extra crossing. It selects the positions
$$
       j>W/3\quad\text{or}\quad j>W/2,\qquad j=-1/a\bmod t ,
$$
respectively. By (1) the counts on this tail are constant over all nonzero residues. In particular its projection to opposite pairs is zero.

But at $W/3$ the projected prefix equals $f_s(z)+f_s(z/r)$ with $s=\lfloor t/3\rfloor$, impossible by sums of squares. Indeed removing multiples of $r$ leaves the two lengths obtained by folding $W/3$ and $W/(3r)$ at $t$. The multipliers of $t/3$ are integers prime to three, so both folds have length $s$. The full first list has zero projection. In the second case the full odd list and the prefix of all units through $W/2$ have zero projection. Thus the tail has the projection of the even positions through $W/2$. Dividing by two gives the same contradiction with $s=\lfloor t/4\rfloor$, since $W/t$ and $W/(tr)$ are odd.

This proves by induction $K_N=0$ or $(N-1)/2$ for both odd and twice-odd indices.

## 3. Lifting at two

Suppose $c\ge2$. A failure [descends under sampling](index-reduction.md#what-changes-under-sampling) at stride two to a failure at $M=n/2$ with coefficients $P^2-2Q,Q^2$. Indeed $2\mid M$, so the stride is supported on the new index. The new roots are the squares of the original roots, with nontorsion ratio and negative discriminant $P^2(P^2-4Q)$. Coprimality persists. For even $P$ the new first coefficient is even, and for $4\mid Q$ the new second coefficient is divisible by four. The induction here is on the sign conclusion, before any size condition involving $Q$ is imposed. By [the doubling argument](mixed-binary.md#2-what-doubling-leaves-undecided) and induction on $c$, the negative prefix of odd unit positions $j<nx$ among $0<j<n/2$ is empty, full, or the quarter prefix $j<n/4$. For clarity the sampled angle is $y=\|2x\|$, and $nx=My$ or $M-My$. For $c=2$ the odd-level conclusion at $2N$ gives an empty or full list among odd units below $N$. The nearest odd unit below $N$ is $N-2$. For $c>2$ use the preceding induction stage. Reflection about $M/2$ preserves unithood and $M/2$ is a nonunit.

For $c=2$ the quarter possibility projects to the same quarter at $4pq$. Each complete block of $4pq$ cancels on pairs and the remaining length is $pq$ or $3pq$ since $N/(pq)$ is odd. The [transposed quarter obstruction](sampled-quarter.md#2-why-an-odd-multiple-of-m-is-impossible) excludes this, using orthogonality to the sine signatures there. The specific units used have even signature weight. At a nonunit odd exponent they descend with even degree. Otherwise take one representative $j\equiv1\bmod4$ per opposite pair and set $Z_j=\zeta_{4pq}^j$. Then $\prod_j Z_j=1$ by CRT since $\varphi(pq)$ is divisible by four and the residues sum to zero modulo $pq$. Raising all $Z_j$ to the odd unit power $u$ permutes the list or its inverse. The product of $E_u(Z_j)=Z_j^{(1-u)/2}(1-Z_j^u)/(1-Z_j)$ is one either way since the list has even size. For $c\ge3$ use the following descent.

Let a quarter prefix occur. Add its translate by 3. On pairs the sum is unchanged under $j\mapsto M-j$, since both quarter bits change. It descends to the real field of conductor $M$ as the indicator of $M/6<j<M/2$ on odd units, by direct tripling. Write $t=p,r=q$ and $b=M/(2^{c-1}t)$, which is odd. For any positive odd $u\equiv1\bmod4$ coprime to $t$, use the unit
$$
 E_u(Z)=Z^{(1-u)/2}(1-Z^u)/(1-Z),\qquad Z=\zeta_n^b .
$$
Its relative norm to conductor $M$ is $E_u(\zeta_M^b)$ by multiplying at $Z,-Z$. Thus the descended word pairs trivially with these signatures and all translates. Sum the translates over the kernel of restriction from conductor $M/b$ to conductor $t$. As in [the unit norm calculation](mixed-binary.md#3-project-the-wrong-choice), the resulting signatures at $t$ are those of the quotient of $E_u$ at a primitive $t$th root by its value at the modular half argument, up to an overall sign. This is the norm from conductor $2^{c-1}t$ down to $t$, **not** from the whole conductor $M$. Every needed translate lifts from the smaller field.

Any overall sign has no effect since the projected prefix below has even weight, as does its complement on the original conductor. The projected prefix below $M/6$ has, on opposite pairs modulo $t$, word
$$
 Y=(1+T_r)(1+T_2) f_s,\qquad
 T_a f(z)=f(z/a),\qquad s=\lfloor t/3\rfloor.
$$
Indeed remove multiples of 2 and $r$ by inclusion-exclusion. For each $d\mid2r$, $M/(6d)$ is $t/3$ times an integer prime to three, so every folded length is $s$. We may replace the descended suffix by this prefix because the full sum of the quotient signature is even on this conductor.

Put $v=\lfloor t/6\rfloor$. The relation $f_s(z)+f_s(2z)=1+f_v(z)$ follows by splitting at the sixths. Thus $Y=(1+T_r)T_2 f_v$. Moving the modular half to the other side of the pairing gives
$$
             (1+T_2)(1+T_r)f_v
$$
orthogonal to every translated sine signature at $t$.

If $2\in\pm\langle r\rangle\bmod t$, use the signature $B_3$ of multiplier three and $P_v(a)=\sum_{i=1}^v B_3(ai)$. Then $P_v(a)+P_v(2a)$ is invariant under $r$, hence under 2. Therefore $P_v$ is invariant under 4. Both $P_v(1)$ and $P_v(2)$ vanish since $2v<t/3$. Thus all sums at inverse powers of two vanish, contradicting [dyadic detection](dyadic.md#the-interval-theorem).

Otherwise put $F=(1+T_r)f_v$. In the cyclic ordering by $g$, orthogonality of $(1+T_2)F$ to all translates of the primitive signature says that $(1+T^{-j})B(T)$ annihilates $F$ for the forward shift $T$, since $g^j=\pm2\bmod t$. This polynomial differs from $V$ by a monomial unit. Thus $F$ is invariant under a subgroup of order $s'=h/d(V)$ by [the period argument](sparse-steps.md#2-the-period-from-a-single-prime).

The distinction between $F$ and $(1+T_2)F$ matters. We do not know the middle-third condition of [six symmetries](six-symmetries.md) for $F$ itself. The following portions of that proof suffice. The two intervals of $F$ have **equal lengths** $D=L=v$ and steps $1,r$ distinct up to sign since $r\ne\pm1\bmod t$. We have $t>65536$.

* If $s'$ is even and $r^2\ne-1\bmod t$, let $i^2=-1\bmod t$. The unique involution in the subgroup makes $F$ invariant under $i$. Use only the [quarter-turn lift and separation of lines](quarter-turn.md#2-lift-only-the-coincidences), §§2–3 there. These show that $f_v(x)+f_v(x/a)$ is constant for $a=r$ or $ir$, before any middle-third test. Neither choice has $a^2=1$. The two sets cannot coincide by the nonzero sum of squares through $v$, and they cannot be complementary since $2v\ne h$.
* Otherwise $s'\ge3$ by the modified test. For $s'=3$ use [the order-three calculation](six-symmetries.md#3-a-symmetry-of-order-three). For $s'\ge4$ and $r$ neither $\pm2$ nor $\pm1/2$, use [the four-step argument](six-symmetries.md#1-avoiding-coincidences), §§1–2 there. This includes $r^2=-1$ since $t>5$. The only case left has $s'$ odd and at least five with one step twice another up to sign. Here [the small boundary argument](six-symmetries.md#4-small-boundary) gives constancy directly. Each of these arguments uses subgroup invariance alone. Constancy of $F$ is impossible by the same size and square-sum tests with $a=r$.

This excludes the quarter and finishes the induction.

Finally $x$ and $1/2-x$ are both at least $1/(2\pi\sqrt Q)$ by $\sin y\le y$ and integrality of $P^2-4Q$. At an odd conductor or twice one, an endpoint gives $\min(x,1/2-x)<1/N$. At $4\mid n$ the nearest unit positions are $1,n/2-1$, giving distance below $1/n$. These contradict the stated bounds.

This argument relies on the linked arithmetic drafts. [Direct checks](audit_zero_lifts.py) illustrate the one-crossing obstruction. No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof.
