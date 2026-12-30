# Two ramified primes and a binary test

**Proof draft.** When neither prime gives the [split-field test](odd-blocks.md), a cyclic field ramified at both primes can work. A Frobenius value at a ramified prime controls the unramified quadratic extensions. A sign in a quadratic field supplies the key binary digit.

![Joint tests at 65 and 481](joint-quartic.svg)

## 1. Statement

Take coprime nonzero odd integers $P,Q$ with $Q\equiv5,7\bmod8$ and distinct characteristic roots of nontorsion ratio. Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness is a prime outside $P^2-4Q$ first dividing at the indicated index to odd order.

Let $p,q$ be distinct primes, both one modulo a power of two $b\ge4$, with $(p/q)=-1$. Reciprocity gives $(q/p)=-1$. Put $D=pq$. Suppose
$$
 i:(\mathbb Z/D)^\times\longrightarrow\mathbb Z/b
$$
is a homomorphism to the additive group, surjective on **each** prime component, with $i(-1)=i(2)=0$. Put $w(r)=\gcd(b,i(r))$ for $r$ prime to $D$.

For any odd squarefree $m$ prime to $D$, there are witnesses at $N=Dm$ and $2N$ if
$$
          w(3)+\sum_{r\mid m,\ r\text{ prime},\ r\ne3}w(r)\le b-2.          \tag{1}
$$
When $p\equiv1\bmod8$ one can increase the right side to $b-1$. Both root types are allowed. All primes in $N$ except three may be raised independently to arbitrary positive exponents by [sampling](index-reduction.md). The stride is odd and prime to three, so the companion term stays odd and $Q$ keeps its residue modulo eight.

**An infinite family.** Take $p=5$ and any prime $q\equiv13,37\bmod120$. With $b=4$, combine primitive-root exponents modulo four at the two primes with odd multipliers to cancel the label of two. This works since two has odd label at both primes. Minus one has label two at both. The nonresidue condition holds since $q\equiv\pm2\bmod5$. Three is a nonsquare at 5 and a square at $q$, hence $w(3)=1$. This covers
$$
                2^\epsilon3^\delta 5^u q^v r^t,
 \qquad \epsilon,\delta\in\{0,1\},\quad u,v\ge1,\quad t\ge0,
$$
where the optional prime $r\nmid30q$ satisfies $(r/5)(r/q)=-1$. Neither 5 nor $q$ permits a nontrivial power-of-two quotient modulo signs in which two splits. At $5,13$ even the separate full doubling quotients are trivial.

## 2. A fixed character test

Write $K_M=\mathbb Q(\zeta_M)^+$ and let $E\subset K_D$ be the cyclic field cut out by $i$, with generator $g$ of label one. Two splits completely, while $p,q$ are totally ramified. The quadratic subfield is $R=\mathbb Q(\sqrt{pq})$ since reducing $i$ modulo two adds the two quadratic bits.

Let $W$ be the binary space of quadratic characters over $E$ unramified at every finite place, including the trivial character. We claim $g$ acts trivially on $W$. For a nonzero fixed character the corresponding quadratic extension of $E$ is Galois and abelian over $\mathbb Q$, since the quotient is cyclic and the kernel central. It has inertia of order $b$ at $p,q$ and is unramified elsewhere at finite primes. By Kronecker–Weber and the conductor formula for tame characters it lies in $\mathbb Q(\zeta_D)$ and factors through the order-$b$ quotient at each prime. The compositum of the two degree-$b$ fields has cyclic group of order $b$ over $E$, the kernel of a sum of two isomorphisms. Its unique quadratic intermediate extension over $E$ is $E(\sqrt p)$ since $\sqrt p\notin E$.

This fixed character evaluates to one in additive notation at the unique prime above $q$, since $p$ is nonsquare in its residue field $\mathbb F_q$. Evaluation there is invariant under $g$, so it kills $(1+g)W$. Any nonzero element of this image would give a nonzero fixed element in the image by repeated application of $1+g$, since $(1+g)^b=0$. This proves the claim.

## 3. What a missing witness forces

Use $s=1,-1$ at $N,2N$ respectively, $c=\pm1$ congruent to $sQ\bmod4$, and $\eta=\zeta_N+\zeta_N^{-1}$. Put
$$
 Y=N_{K_N/E}\left(\frac{P^2-2Q-sQ\eta}{(-scQ)(1+c\eta)}\right).
$$
Under failure **$Y$ itself** gives a character in $W$.

* An odd returning index prime $r$ would require $N/r\mid r\pm1$ by the [order argument](comparison.md#1-isolate-first-appearances). For $p,q$ this contradicts mutual nonresiduosity since minus one is a square at both. For any other $r\ne3$ it would give $i(r)=0$, prohibited by (1) even in its relaxed form. Three is too small. The same necessity holds at $2N$.
* All numerator valuations are therefore even by the [exclusive-coordinate argument](block-dichotomy.md#1-the-dichotomy). The reference $1+c\eta$ is a unit because removing any one prime from $N$ leaves a prime above three, whereas vanishing requires residual order dividing six. The scalar has even multiplicity under the norm since $[K_D:E]=(p-1)(q-1)/(2b)$ is even.
* At two the expression inside the norm is one modulo four with digit $T(\zeta_N)=1/(1+\eta)\bmod2$ by [the earlier calculation](odd-blocks.md#1-why-two-gives-a-useful-test). This gives unramifiedness there.

Thus $Z=(Y-1)/4\bmod2$ must be constant across the $b$ dyadic places since it records the Frobenius bits of a fixed character over copies of $\mathbb Q_2$. If $p\equiv1\bmod8$ even the possible nontrivial fixed character splits there, so $Z=0$.

## 4. A sign from the two ramified primes

In the full cyclotomic field use $S_t=\zeta_D^{t/2}-\zeta_D^{-t/2}$ with modular halving. For $t$ prime to $D$ the real units $u_t=S_t/S_1$ satisfy $u_{ta}=u_t\sigma_t(u_a)$. Put
$$
 Z_t=L(N_{K_D/E}u_t),\qquad
 L(v)=\frac{\sigma_2 v-v^2}{2v^2}\bmod2 .
$$
Here $\sigma_t$ acts by exponent $t$. The digit $L$ is additive on products of dyadic units and commutes with conjugation, so it takes norms to traces. At a split dyadic place of $E$ it is just the sign bit modulo four, with $L(-1)=1$. Also $u_3=1+\zeta_D+\zeta_D^{-1}$ and $L(u_3)=T(\zeta_D)$ by substitution.

Choose $a$ with $i(a)=1$. We claim that the norm of $u_a$ down to $R$ is minus a square of a unit. Form the product
$$
 V=\prod_{j\in B/\{\pm1\}} S_j,\qquad
 B=\operatorname{Gal}(\mathbb Q(\zeta_D)/R),
$$
using any representatives. Then $V\in R$. Indeed multiplication by $t\in B$ introduces a total sign given by $t^{|B|/2}$ modulo $D$, as seen by multiplying the representative indices before and after permutation. The group $B$ contains all four independent sign pairs at $p,q$ since both primes are one modulo four. Its Sylow two-subgroup is noncyclic, so every element has order dividing $|B|/2$. This proves invariance.

The element $V$ is a unit since $\Phi_D(1)=1$, and
$$
 V^2=\prod_{j\in B}(1-\zeta_D^j)
      \equiv q^{(p-1)/2}\equiv-1\bmod\mathfrak p
$$
above $p$. Indeed the reduced root has order $q$, every nonzero class modulo $q$ occurs $(p-1)/2$ times, and the sign from pairing the $S_j$ disappears since $|B|/2$ is even. Conjugation on $R$ is trivial on that residue field. Thus the rational norm of $V$ is $-1$. As $a$ acts by the nonidentity on $R$,
$$
              N_{K_D/R}u_a=\sigma_a(V)/V=-1/V^2 .
$$
Applying $L$ gives $\operatorname{Tr}_{E/R}Z_a=1$ at each dyadic component.

## 5. How each extra prime changes the test

The $b$ entries form the regular binary module on $g$, the truncated ring $\mathbb F_2[\delta]/\delta^b$ with $\delta=1+g$. The trace down to $R$ acts as $1+g^2+\cdots+g^{b-2}=\delta^{b-2}$. Its value on $Z_a$ is the all-ones vector $\delta^{b-1}$ by §4. Thus $Z_a$ has exact order one in $\delta$.

The unit identity computed in both orders gives
$$
          \delta Z_3=(1+g^{i(3)}) Z_a.
$$
Under either bound $w(3)<b$, so $1+g^{i(3)}$ has order $w(3)$ by factoring the exponent into an odd part and a power of two. If $w(3)\le b-2$, then $Z_3$ has exact order $w(3)$. This includes the relaxed bound since $b-1$ is odd and greater than one.

By the [lift calculation](odd-blocks.md#2-the-digit-as-a-product-of-differences) with $D$ in place of the prime there,
$$
 Z=g^{-i(3)\mathbf1_{3\mid m}}
          \prod_{r\mid m,\ r\text{ prime},\ r\ne3}(1+g^{-i(r)})Z_3 .
$$
The calculation only requires $(D,3m)=1$. Each factor contributes $w(r)$ to the order. Thus under (1) the result is nonconstant, and under the relaxed bound it is nonzero. Each contradicts §3.

[JointShift.lean](JointShift.lean) checks the fixed-character implication in §2 under its explicit hypotheses and the binary shift identities used in §5. Run `lake env lean -DwarningAsError=true ../lucas-frontier/sieve/JointShift.lean` from the Lean project. The diagram gives coordinates in the basis of orbit sums of primitive traces, in label order. A constant has all coordinates equal in this basis since their sum is one. The [Python audit](audit_joint_quartic.py) checks the quartic examples and digit orders independently. Neither check certifies the number-field inputs. No priority claim is intended. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, testing and writing.
