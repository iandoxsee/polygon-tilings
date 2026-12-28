# Adversarial review of the Lucas extension

**Internal mathematical audit.** This note concerns the [Lucas draft at 690da43](https://github.com/iandoxsee/polygon-tilings/blob/690da4311c74fd892b4c37196c35e983b9480228/working-notes/lucas/lucas.md), especially Section 7. It describes an independent AI-assisted check. It does not certify the earlier Fibonacci inputs, formalize the paper or establish historical priority.

The [revised draft](../lucas.md) now restricts the transfer and corrects the local signs. The [Lean package](../../lean/README.md) covers Section 3 below and two algebraic steps in the proposed repair.

**Finding.** The obstruction at 25 is sound. **The published step from 25 to larger powers is invalid for even $C$**, since $2^5\equiv0\bmod4$. This does not affect the proposed main theorem, which has odd $C$. Section 5 below repairs the stronger statement by working at the full conductor. Section 6 corrects a local factor of 2 in the draft's Section 4 and clarifies the parity of a test parameter. Neither change affects the product conclusions.

## 1. The index-25 reduction

Here $U_{i+2}=P U_{i+1}+C U_i$ starts at 0 and 1, and $V$ starts at 2 and $P$. Assume $P>0$ odd, $4\nmid C$, $(P,C)=1$, $D=P^2+4C>0$. These hypotheses are weaker than those of the complete Lucas claim. Let $\alpha,\beta$ be the two roots of $X^2-PX-C$. For $j\ge2$ put $w=5^{j-2}$. Since $w$ is odd,
$$
 \frac{U_{5^j}(P,C)}{U_{5^{j-1}}(P,C)}
 =\frac{U_{25}(V_w,C^w)}{U_5(V_w,C^w)} .
$$
For $\ell\mid C$, $V_w\equiv P^w\not\equiv0\bmod\ell$. The new discriminant is $D U_w^2>0$. The trace is odd even when $C$ is even, and for odd $C$ use $3\nmid w$. Thus the new pair satisfies the same hypotheses **for odd $C$ or $j=2$**. If $C\equiv2\bmod4$ and $j>2$, the new coefficient $C^w$ is zero modulo four. In that class $B$ is congruent to 1 modulo four and there is no local square obstruction of the stated kind at 25. For example $(P,C,j)=(1,2,3)$ maps to $(31,32)$, so the proposed reduction cannot be used as written.

In the original sequence, $A_{5^j}=U_{5^j}/U_{5^{j-1}}$ is odd by reduction modulo two. A prime dividing $C$ is absent. At an odd prime $\ell$ dividing neither $C$ nor $D$, reduction of $\Phi_{5^j}$ shows that the rank equals $5^j$ unless $\ell=5$. A prime of the discriminant divides the atom only if it divides $\Phi_{5^j}(1)=5$. This proves the required implication for the *original* pair. Even after changing parameters, a square or five times a square is the only obstruction to exclude.

## 2. Exact arithmetic and the ideal argument

Set $\theta=2\cos(\pi/25)$, $K=\mathbb Q(\theta)$, $g(X)=X^5-5X^3+5X$, and $f=g^2-g-1$. We have $\theta=-(\zeta_{25}^{12}+\zeta_{25}^{-12})$. Thus $K$ is the maximal real subfield of the cyclotomic field of conductor 25. The power basis is integral and complete. In this field write
$$
 B=P^2+C(2-\theta),\qquad \lambda=2+\theta.
$$
All real embeddings send $2-\theta$ into $(0,4)$, so $B$ is totally positive, including at negative $C$. Polynomial comparison gives
$$
 U_{25}=U_5 \, C^{10} f(2+P^2/C)=U_5\,\operatorname{Norm}(B).
$$
The check in check.py verifies the identity symbolically at $C=1$ by constructing the Lucas polynomials directly. Every term has weight 24 when $P$ has weight 1 and $C$ weight 2, so setting $C=1$ loses no coefficient information.

The map $\mathbb Z[\theta]\to\mathcal O_K/\mathfrak p$ above any divisor $\ell$ of the norm of $B$, for $\mathfrak p\mid B$, sends $\theta$ to $2+P^2/C$ in the prime field. It is surjective and fixes the prime field. Thus the residue degree is one and its kernel is exactly $(\ell,\theta-2-P^2/C)$, where $1/C$ is interpreted in the residue field. This proves uniqueness of a prime above $\ell$ **among the divisors of $B$**, even when $\ell$ splits completely. In the norm valuation, the factor multiplying the ideal valuation is the residue degree, with no ramification factor. Thus $B$ has square ideal if its norm is square. If its norm is five times a square, $B/\lambda$ has integral square ideal because $(\lambda)$ is the unique prime above 5, with ideal norm 5.

The original class-number argument checks out. I independently obtained the discriminant $5^{17}$ by a polynomial resultant, bounded the Minkowski threshold by exact integer arithmetic and computed the residue degrees by Frobenius iteration in the polynomial algebra. The complete list of possible prime ideal norms up to 316 is $5,49,101,149,151,199,251$. Euclidean polynomial resultants reproduce the norms of the seven proposed principal generators, including 49, where there are no primes of norm 7. Galois conjugacy suffices for the other primes above the same rational prime. I enumerated all products of the ten conjugates of $\theta$ with exponents 0 and 1 and obtained all 1024 signatures. Dirichlet's theorem gives dimension ten, so every totally positive unit is square. Accordingly, under the two possible obstructions above, $B=S^2$ or $B=\lambda S^2$ for an integral $S$.

## 3. A shorter replacement for the square-root table

Write $\sigma$ for the automorphism induced by $\zeta_{25}\mapsto\zeta_{25}^2$. Then $\sigma(\theta)=2-\theta^2$, and $\sigma(S)\equiv S^2\bmod2$ for every $S\in\mathbb Z[\theta]$. Squaring gives $\sigma(S)^2\equiv S^4\bmod4$.

* If $B=S^2$, then $B^2-\sigma(B)\equiv0\bmod4$. But $P^2\equiv1\bmod4$ gives
$$
 B^2-\sigma(B)\equiv-2C\theta+C(C-1)\theta^2\bmod4.
$$
For odd $C$ the linear coefficient is 2 modulo four. For $C\equiv2\bmod4$ the quadratic coefficient is 2.
* If $B=\lambda S^2$, then $B^2\sigma(\lambda)-\sigma(B)\lambda^2\equiv0\bmod4$. Since $\sigma(\lambda)=4-\theta^2$ and $\lambda^2\equiv\theta^2\bmod4$, the left side is
$$
 -2\theta^2+2C\theta^3-C(C+1)\theta^4\pmod4 .
$$
Its quadratic coefficient is always 2.

Each polynomial has degree less than ten, so the nonzero coefficients contradict divisibility in the integral power basis. This needs no search for roots, no inversion modulo two and no inertness assumption. The same local argument works for $\theta=2\cos(\pi/N)$ of real degree at least five for odd $N$, provided one has already proved the requisite square or twisted square equality in $\mathbb Z[\theta]$.

## 4. A second proof without computing the class group

This route uses the standard Hilbert reciprocity law for quadratic Hilbert symbols and Hensel's lemma. The prime 2 is inert by its order modulo 25 up to sign. At its unique completion the uniformizer is 2 and the residue field has size $2^{10}$. For any totally positive $X$ of square ideal and global unit $e$ we must have
$$
 (X,e)_2=1.
$$
Indeed real places contribute 1 by positivity of $X$, and at odd finite places the valuation of $X$ is even and $e$ is a unit. Apply the product formula. We also use that a local unit $1+4d$ pairs trivially with any unit $e$. To see this, solve $x^2-e y^2=1+4d$ with $x=1+2s,y=2t$. Choose $t$ so $d+et^2$ vanishes modulo 2, and lift $s+s^2=d+et^2$ from $s=0$ by Hensel. Thus a unit may be changed modulo four in any pairing against a unit.

**Case $C\equiv1\bmod4$.** At 2, $B\equiv-1-\theta$ and $\lambda\equiv-e_{13}^2\bmod4$, where $e_i=2\cos(i\pi/25)$ is a conjugate of $\theta$ for $i$ prime to 50. The latter congruence follows from $e_{13}^2=2-\theta$. Both $1+\theta$ and all $e_i$ are global units by the minimal polynomial. Thus $B$ and $B/\lambda$ have the same symbols against units as $-1-\theta$ and $1+\theta$, respectively. Two global units pair trivially at all odd finite places, so their dyadic symbol equals the product of the real symbols.

Index the embeddings by $k\in\{1,3,7,9,11,13,17,19,21,23\}$, with $e_i$ mapping to $2\cos(ik\pi/25)$. The pair $(-1-\theta,e_1)$ is jointly negative only at $k=13$. The pair $(1+\theta,e_9)$ is jointly negative only at $k=19$. Both dyadic symbols therefore equal $-1$, in contradiction to the square-ideal condition.

**Case $C\equiv3\bmod4$.** From $A_{25}=V_5^4+3C^5 V_5^2+C^{10}$ and $V_5$ odd we obtain $A_{25}\equiv3\bmod4$. This excludes both candidate norms directly.

**Case $C\equiv2\bmod4$.** The same formula gives $A_{25}\equiv1\bmod8$, excluding five times a square. For a square norm choose the global unit $e=(2-\theta^2)/\theta^2$. Put $B=1+2a$ and $e=1+2b$. In the residue field $\bar a=\bar\theta$ and $\bar b=\bar\theta^{-2}+1$. Both are nonzero. If $(B,e)_2=1$ there is a solution to $x^2-(1+2a)y^2=1+2b$. Both coordinates must be integral. Otherwise both must have equal negative valuation, and clearing the common denominator yields units $u,v$ with $u\equiv v\bmod2$. Then $u^2-(1+2a)v^2$ has valuation one, whereas the cleared right side has positive even valuation.

It follows that $x-y\equiv1\bmod2$, so reducing the norm equation modulo four gives $\bar b=\bar y-\bar a\bar y^2$. Multiplying by $\bar a$ yields an element of absolute trace zero. Yet
$$
 \operatorname{Tr}_{\mathbb F_{2^{10}}/\mathbb F_2}(\bar a\bar b)
 =\operatorname{Tr}(\bar\theta+\bar\theta^{-1})=1.
$$
Indeed the coefficient of degree 9 of $f$ is zero, while the coefficient of degree 1 is $-5$ and the constant coefficient is $-1$. Reduction gives the two traces 0 and 1. This contradiction proves the proposition by a separate route.


## 5. Repair for even $C$ at every higher power

For $C\equiv2\bmod4$ work directly with $N=5^j$, $j\ge2$, in $K=\mathbb Q(\zeta_N)^+$ and put $\theta=2\cos(\pi/N)$. We use the same notation $B=P^2+C(2-\theta)$, now of degree $d=2\cdot5^{j-1}$. Again $\mathcal O_K=\mathbb Z[\theta]$, since $\theta=-(\zeta_N^{(N-1)/2}+\zeta_N^{-(N-1)/2})$ is a signed generator of the usual kind. We have
$$
 A_N=\operatorname{Norm}(B).
$$
Indeed pair the conjugate factors of the homogeneous cyclotomic polynomial. Each pair gives
$$
 (\alpha-\zeta_N^i\beta)(\alpha-\zeta_N^{-i}\beta)
 =P^2+C(2+\zeta_N^i+\zeta_N^{-i})
$$
for $i$ running through units modulo $N$ up to sign. The argument for positivity, degree one and uniqueness of ideal divisors carries over verbatim. Here $A_N$ cannot be five times a square since
$$
 A_N=V_{5^{j-1}}^4+3C^{5^{j-1}}V_{5^{j-1}}^2+C^{2\cdot5^{j-1}}\equiv1\bmod8.
$$
Its norm being square would therefore give a totally positive $B$ of square ideal.

The order of 2 modulo $5^j$ is $4\cdot5^{j-1}$ by $v_5(2^{4m}-1)=1+v_5(m)$, so 2 is again inert in the real subfield. Put $G=g^{\circ(j-1)}$, an iterated composition with $g(X)=X^5-5X^3+5X$. The minimal polynomial is $G^2-G-1$ by the multiple-angle identity and its degree. Its constant coefficient is $-1$, the coefficient of $X^{d-1}$ is zero because $G$ is odd of degree at least five, and the linear coefficient is $-5^{j-1}$. Hence $\theta$ and $2-\theta^2=\sigma(\theta)$ are global units, and in the residue field
$$
 \operatorname{Tr}(\bar\theta+\bar\theta^{-1})=1.
$$
The last case of Section 4 now applies word for word with $e=(2-\theta^2)/\theta^2$ and residue degree $d$ in place of ten. This excludes the square ideal. It repairs the original claim for even $C$ without any assertion about class numbers for conductor $5^j$.

## 6. Other draft sections

**Twice branch in draft Section 4.** For $b\le1$ the actual test is $2V_{2Lt}$. On the $m=d$ layer the formula quoted there gives the comparison for $V_{2Lt}$ alone. Since $3\nmid d$, multiplying by 2 contributes an additional $z^{[d\equiv-1\bmod3]}$ by Section 2, even though $V_d$ is odd. Thus on this layer use the full comparison
$$
 z^{[(d,t)\equiv-1\bmod3]+[d\equiv-1\bmod3]}.
$$
For instance $(P,C,d,t,L)=(1,5,5,2,1)$ gives $(71/151)=(7/11)=-1$, but $(142/151)=-1$ and $(14/11)=1$. The extra factors multiply to 1 at composite squarefree $n$, since each prime in $n$ occurs an even number of times among all $d\mid n$. At $n=p$ the extra factor is independent of $t$, which suffices. The stated $m=3d$ correction already includes this factor at that layer. The $b\ge2$ test has no such multiplier.

**Odd branch in draft Section 4.** For $b\ge2$ repeat “positive odd” before the condition on $u$. The moduli $3^bn/g$ and $U_g$ are odd, so one may always take an odd lift. In the $b\le1$ split the number of occurrences of each $h$ is even because $g$ is proper. For $b\ge2$ the two layers give that cancellation even at $g=n$.

**Checks of the remaining reductions.**

* In the transport proof the reciprocity identity for negative $C$ works because $|C|\equiv3\bmod4$ and the sign of $C$ cancels the reciprocity sign. In (2), when $3\mid t$, reflection changes both the $C$ symbol and the two-symbol ratio by $z$. In (3), at equality and $3\mid g$, $r=2$, the two outstanding factors multiply to $z^{c+1}E z^c=Ez$. This handles the possibly large valuation of the trace.
* For $a=1$ the inherited-prime argument on the prime level uses even lifts essentially, since $4C^{Lwt}$ is a square there. For $a\ge2$ it uses $q\equiv1\bmod4$ from the fixed odd parts of traces on each layer. This makes the Frobenius sign a square. In the projective character argument the exclusions $t=0,1,3$ give three simple roots and one point at infinity, hence $2p-2$ points. The Hasse inequality leaves $p\le9$, and symmetry leaves only 5. For the $15w$ atom the value modulo 3 is indeed 1, including when both parameters are units.
* At $3^b$, $b\ge2$, the adjacent-level signs differ at 1 and 5 using the stated floor reciprocity, since 3 is a nonsquare modulo 5. When 3 divides the discriminant it can occur as an old prime, so the repeated-root argument is essential. At 6 and 12 the only possible old primes are 2 and 3. The Pell argument at $C=1$ uses $F_{-3}=F_3=2$ and $L_{2^{d-1}}\equiv3\bmod4$ for $d\ge2$, giving the asserted contradiction also at the negative shift.
* For the finite product consequence, discarding $1,2,3,4,6,12$ first is justified because these are precisely the divisors of 12. For companion products use rank $2i$ in the first sequence. For the stricter definition of primitive divisor, a new discriminant prime has rank equal to itself, so the only additional indices are prime.

These checks concern the reductions in the Lucas draft. The modular and projective results invoked from F and PS are still assumptions for this audit. No independent verification of those entire manuscripts is claimed here.

## 7. Reproduction

Run **python3 check.py** and **python3 stress.py** in this directory with assertions enabled. Both use only the Python standard library. The first checks the finite arithmetic at 25 using rational resultants, symbolic recurrence polynomials, Frobenius orders, exact signs and enumeration. The second uses a separate doubling recurrence, signed binary Jacobi symbols and removal of common factors against a product of *all* earlier terms. Its 52 parameter runs include 29 negative-$C$ runs, cases of large trace valuation and small discriminant. All 5,957 transport comparisons passed. Among 5,564 direct comparisons the witness failed 17 times at 6 and three times at 12, with no other failures. The script checks the reduced atoms at both exceptional indices in all runs. Repeated parameter pairs are counted as separate runs. The finite checks are diagnostics only.
