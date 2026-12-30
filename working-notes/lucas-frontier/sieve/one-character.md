# One detected character suffices for a repeated prime

**Proof draft.** Fix odd coprime integers $P,Q$ with $P^2<4Q$ and nontorsion ratio of roots. Use [the original-angle notation](original-angle.md). Suppose the largest prime $q$ of $n$ satisfies
$$
 q\equiv3\pmod4,\qquad q^2\mid n,\qquad
 h_3\in\langle h_\ell\rangle\subset G\quad\text{for every prime }\ell\mid Q.
$$
Here $G=\mathbb F_q^\times/\{\pm1\}$. The last condition is automatic when $Q$ is a power of three. For any fixed $c>1/(3\log_2 Q)$, all sufficiently large such indices with $t\ge c\varphi(m)$ have a witness. In particular this covers all sufficiently large squareful indices in these classes. No assumption on the rank of unit signatures is needed.

The [quartic-return theorem](quartic-return.md) restricts any sufficiently large failure with $t\ge C(P,Q)\varphi(m)$ and at least two odd index primes to a repeated largest prime $q\equiv-1\pmod{24}$. Thus **for odd $P$ and $Q$ a power of three, the conclusion at that larger threshold holds without any congruence or repetition assumption on the largest prime**. The [one odd prime theorem](mixed-binary.md) covers the remaining shapes with one odd prime, and [fixed-support finiteness](free-prime.md) handles powers of two. This includes every sufficiently large cube-full index.

**A consequence for all coefficients.** [The uniform bound](fourth-full.md) gives witnesses at every sufficiently large index where every prime occurs at least four times, for either sign of the discriminant. It also gives a restriction involving just the largest prime and the repeated part.

## 1. A component detected by a single unit

Use $d=(q-1)/2$, $L=\mathbb Q(\zeta_q)^+$ and $A=\mathbb F_2[G]$. The order $d$ is odd, so $A$ is a product of finite fields. Let $I$ be the augmentation ideal, and let star invert group elements. Take $f=f_2$ from [the second sampled comparison](original-angle.md#4-more-than-one-comparison-at-no-extra-cost). It is available for every $q\mid t$. The sampled coefficients are $P^2-2Q,Q^2$. The second is $1\bmod4$, so $f$ up to complement is the interval between the fixed irrational angle of this sampled sequence and $1/3$.

Write $R$ for the signature row of $E_3=1+\zeta_q+\zeta_q^{-1}$ with coefficient at $h$ equal to the negative sign bit at $h$. Then
$$
                   f R^* I\ne0
$$
for all large $q$. Otherwise the overlap of the interval with all translates of the middle third would be constant. This forces identical cutoffs by [the lower third](dyadic.md#lower-third), [the next sector](sectors.md#reference-at-one-third) and [the last sector](thirds.md). The latter two use $E_9$ only through $R_9=R+h_3^{-1}R$. Equality is impossible for large $q$.

Pick any field component $V=eA$ of this nonzero ideal, with primitive idempotent $e$. Every subset $S\in V$ is even and gives a totally positive $D_S$ by the cross-index identity. Moreover $h_3$ has nontrivial image on $V$. Indeed for an odd lift $g$ of a generator of $G$, the sine identity for $E_{3g}$ in both orders gives
$$
                (1+h_g)R^*=(1+h_3)R_g^* .
$$
The left side survives on this nontrivial component. Thus $1+h_\ell$ acts invertibly on $V$ for every $\ell\mid Q$.

## 2. The half ideal and the unit

We claim $D_S$ is square in $L$ for every $S\in V$. Its valuations are even by [the disjointness argument](original-angle.md#1-a-cross-index-identity-independent-of-signature-rank). Send $S$ to the class of the fractional ideal whose square is $(D_S)$. This is an equivariant linear map to $\operatorname{Cl}(L)[2]$ since intersections only introduce principal ideals.

By [polarization](polarization.md), $R^*$ kills $\operatorname{Cl}(L)/2$ (use the difference of two consecutive signature bits and cancel $1+h_g$ there). Hence its $e$ component vanishes. The same holds on $\operatorname{Cl}(L)[2]$. Indeed each successive quotient $2^j C/2^{j+1} C$ of the finite 2-primary class group $C$ is an equivariant quotient of $C/2C$. Intersect this filtration with $C[2]$ and use exactness of projection by $e$. The half ideal is therefore principal.

The remaining classes belong to the units modulo squares, and are totally positive. Under $e$, that unit space has dimension one over $V$. To see this, the free unit lattice tensored with the rationals has the augmentation representation by Dirichlet's logarithm theorem (the characteristic polynomial of $h_g$ is $(X^d-1)/(X-1)$). Reduce the integral matrix modulo two. Its characteristic polynomial is still squarefree because $d$ is odd. The extra torsion sign contributes only to the trivial component. Now the signature map to $A$ with signs indexed by **inverse** embeddings is equivariant and its image contains $R^*$, nonzero on $V$. It is injective there. Thus the remaining totally positive class vanishes. This orientation is what avoids a hypothesis about missing signatures on other components.

## 3. Orient the square root and control the degree

Take a nonzero subset $S\in V$ of weight at most $2d/3$. Indeed every coordinate on $V$ is nonzero by transitivity. The mean weight among nonzero elements is $d|V|/(2(|V|-1))$, and $|V|\ge4$ since $V$ is a nontrivial character component. We can also ensure weight at least $d/4$. The coordinate forms are a single orbit of size $b\ge3$, so the variance of relative weight over all of $V$ is $1/(4b)$. If every positive weight were outside $[1/4,2/3]$, the expectation of $(x-1/4)(x-2/3)$ would be positive, impossible for $b\ge6$ since that expectation is $1/(4b)-1/24$. For $b=3$ or $5$, the minimum positive weight is at least $2/b$ by evenness and equal odd multiplicity, so the preceding mean suffices.

Write $S=\prod_{\ell\mid Q}(1+h_\ell)T$ for $T\in V$, possible by invertibility. Choose one root $Y_T^2=F_T(z)$ in $L\mathbb Q(a)$, and multiply its translates by all subset products of the $h_\ell$. If $F_i$ occurs $m_i$ times in the product of the corresponding squared expressions, divide the root product by $\prod_i F_i(z)^{\lfloor m_i/2\rfloor}$. The result squares to $F_S(z)$. At each prime over $\ell\mid Q$, pair translates differing by $h_\ell$. Their local signs agree since $h_\ell$ fixes the place. The multiplicity correction cancels exactly the duplicate series, so the resulting root has positive signs at both ends at every contributing place.

Now $D=2\varphi(m/q)|S|$ lies between $\varphi(m)/4$ and $2\varphi(m)/3$ and is divisible by four. The averaged estimates of [the real proof, §4](squareful-real.md#4-a-height-comparison-for-the-selected-product) still apply with this positive lower density. The [complex height comparison](squareful-complex.md#3-no-weight-is-lost-at-infinity) gives $\limsup t(\log_2 Q)/(2D)\le1/4$. The lower bound on $t$ gives $\liminf\ge3c\log_2 Q/4>1/4$, a contradiction.

When $3\nmid d$, we can improve $2/3$ to $4/7$ and the threshold to $c>2/(7\log_2 Q)$. Indeed $|V|\ge8$ since an order-three subgroup is impossible. For $b\ge14$ the same variance argument with endpoints $1/4,4/7$ works since $1/(4b)\le1/56$. For $b<14$ every positive weight is at least $2d/13$ and the mean still suffices.

## 4. One good coefficient prime is enough at a larger threshold

At $t\ge C(P,Q)\varphi(m)$ for sufficiently large $C$, we can replace the hypothesis on **every** $\ell$ by the hypothesis on **one** $\ell\mid Q$. Consequently every fixed pair with odd $P,Q$ and $3\mid Q$ satisfies this larger threshold unconditionally, by [the quartic reduction](quartic-return.md). For the proof, orient the roots on $V$ using positive signs at the places over that one prime. This is possible by the same difference construction, and unique. At every small place over other coefficient primes the sign is a character of $V$ by the intersection correction. Consequently the weighted mean sign on the small list, averaged over $S\in V$, is at least $\rho=v_\ell(Q)\log\ell/\log Q>0$. If $|V|>2/\rho$, some nonempty subset has mean at least $\rho/2$. When $|V|$ stays bounded the signed sums cannot vanish, as detailed below. Apply [the uniform Padé estimate](odd-return.md#4-uniform-height-estimate) with $D\le\varphi(m)$.

For the bounded case choose any nonzero $S$. Write $b$ for the order of the image of $G$ on $V$. The subset is fixed by the kernel of this action, and the chosen root is fixed as well, since this kernel has odd order and acts on two roots. Thus averages over places over each coefficient prime are averages of $b$ signs: equivalently, evaluate the $b$ conjugates of the square root in the degree-$b$ subfield at one chosen small place, comparing each with its own conjugate series. This is precisely the normalized local average, since the root field splits at the coefficient prime and the $b$ automorphisms count local degrees. Each sum is odd, so unique factorization of $Q$ makes the weighted total nonzero. Its absolute value is uniformly bounded below for bounded $b$. Reverse orientation if necessary.

## 5. A necessary Mersenne divisor at a cube-full failure

Drop all hypotheses on $Q$ beyond oddness. Consider an unbounded family of cube-full failures with $q\to\infty$. The quartic reduction gives $q\equiv-1\pmod{24}$, $q$ repeated, and $H=n/q^{v_q(n)}\to\infty$. Write $d=(q-1)/2$ as above. By [the last estimate of the odd-return proof](odd-return.md#5-a-stronger-rank-bound-by-taking-tensor-powers),
$$
                       t/(d\varphi(m))\longrightarrow\infty.
$$
For **every** detected field component $V$ of $J R^*$, where $J$ is the sum of the cross-index ideals of [the original angle proof](original-angle.md#4-more-than-one-comparison-at-no-extra-cost), write $N=|V|=2^r$ and $b$ for the order of the image of $G$. We claim that eventually
$$
 b=2^r-1,\qquad b/\sqrt d\longrightarrow\infty,\qquad
 b\mid d,\qquad h_\ell\text{ maps to }1\text{ on }V\quad(\ell\mid Q).
$$
In particular this forces a Mersenne number exceeding $\sqrt d$ to divide $d$. Also $r$ is odd because $3\nmid d$.

Indeed the preceding argument rules out even one coefficient prime acting nontrivially, and rules out bounded $b$. Choose roots multiplicatively with the intersection correction by fixing a basis of $V$ and multiplying its roots, dividing out repeated factors. Each local sign is now a character of $V$. When averaging the $b$ translates of a local sign over the degree-$b$ field, possible global sign choices can be avoided by choosing the roots equivariantly: multiply the translated-back choices over all $g\in G$ and divide by $F_S(z)^{(d-1)/2}$. The result is an equivariant square root since $d$ is odd, and the corrected multiplication rule persists. Thus over each coefficient prime we average either the trivial character or a single orbit of $b$ nonzero characters, since a nonidentity scalar on $V$ fixes no nonzero linear functional.

Let $M(S)$ be the weighted sign on the small list. If any trivial character occurs we have a fixed positive bias as in §4. Otherwise let $a_1,\ldots,a_j$ be the weights of the distinct orbits, grouping coefficient primes with identical orbits. They sum to one. Character orthogonality gives
$$
          \frac1N\sum_{S\in V} M(S)^2=\frac1b\sum_i a_i^2.
$$
If $u=(N-1)/b>1$, there are $u$ orbits on nonzero characters. The quantity $\sum a_i^2-1/u$ is uniformly positive depending only on $Q$: for $u>2\omega(Q)$ this follows by Cauchy–Schwarz, and in the bounded range equality would require $u$ groups of equal weights, impossible by unique prime factorization. Removing $M(0)=1$ therefore leaves a nonzero $S$ with $|M(S)|\gg_Q1/\sqrt b$. The uniform height estimate gives $t\ll_{P,Q} b\varphi(m)$, impossible. Hence $u=1$. In that case every nonzero $S$ has $M(S)=-1/b$ by character orthogonality, so $t\ll_{P,Q} b^2\varphi(m)$ and the stated growth follows.

There can only be **one** detected field component. Distinct Mersenne divisors $2^r-1,2^s-1$ with $s>r$ have least common multiple greater than $(2^r-1)^2$ since their gcd is $2^{\gcd(r,s)}-1\le2^{s-r}-1$. Thus two such components would have the same $b$. Their direct sum then has $(b+1)^2$ elements and all nonzero characters still have orbit size $b$, so the same mean-square argument is contradictory.

This does not exclude the single surviving component and gives no assertion that such a family exists.


Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the draft and tests. No external review or end-to-end Lean verification is claimed.


Run **python3 audit_component.py**. It checks 19,704 unequal cutoffs at 86 primes and 20 finite-field orbit models. It does not certify the class field or analytic steps.
