# Two additional primes accommodate any prescribed odd support

**Proof draft for review.** The [prime-block character](three-anchors.md#2-a-character-at-every-prime-dividing-the-odd-conductor) tests a cyclotomic value after one prime power has been removed. We can choose that prime so that the character gives a contradiction **for every choice of the remaining positive exponents at once**. One prime handles odd indices. A second handles even indices, including every exponent on two.

![Three first differences leave one in the odd case. An extra shift by an even logarithm uses two degrees in the even case.](free-support.svg)

## 1. Quantifiers and an example

Take **any** finite set $S$ of odd primes, including the empty set. There are infinitely many choices of distinct additional primes $p_0,p_1>30$ outside $S$ and a unit $u$ modulo $p_0p_1$ with the following property.

Use $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$, with coprime nonzero integers $P,Q$ and distinct roots of nontorsion ratio. Suppose
$$
 P^2>4Q,\qquad P\text{ even or }4\mid Q,\qquad
 P^2\equiv uQ\pmod {p_0p_1}.
$$
Every index
$$
 n=2^a p_0^{b_0}p_1^{b_1}\prod_{r\in S}r^{e_r},
 \qquad a\ge0,\quad b_0,b_1,e_r\ge1                                      \tag{1}
$$
has a prime outside $P^2-4Q$ dividing $U_n$ for the first time and to odd order. The congruence always allows $P=2$ and infinitely many negative odd $Q$. The other real-root coefficient classes are covered by the [previous inputs](return-rank.md#2-a-quotient-that-can-be-tested-at-both-moduli), independently of this construction.

For instance take
$$
 S=\{3,7\},\quad p_0=5560421,\quad p_1=77929,\qquad
 P=2,\quad Q=-114591524093.
$$
The proof below gives the entire family with these primes. There is a variant allowing **zero** exponents on any of the prescribed primes at a cost of more compulsory primes (§5). There is also a conditional version for nonreal roots (§2).

The order of choices matters. We choose the additional primes and the coefficient congruence **after** specifying $S$. This does not give an arbitrary index or an arbitrary fixed recurrence.

## 2. The arithmetic input

We allow any finite set $A$ of at least two compulsory odd primes larger than 30, disjoint from $S$. Require them to be one modulo four and pairwise quadratic residues. In (1) replace $p_0^{b_0}p_1^{b_1}$ by $\prod_{p\in A}p^{b_p}$, all $b_p\ge1$. Write $C_j=\Phi_j(\alpha,\beta)$ for the homogeneous cyclotomic value on the roots. At a failure, we claim that for each $p\in A$,
$$
                       \left(\frac{C_{n/p^{b_p}}}{p}\right)=1.        \tag{2}
$$

Here is the exact scope of this step. Write $n=2^aN$ with $N$ odd, $s=1$ for $a=0$ and $s=-1$ otherwise. Sample the roots at $w=2^{\max(0,a-1)}$ and put $P'=\alpha^w+\beta^w,Q'=Q^w$. The [sampling lemma](index-reduction.md) carries failure to the sampled index $N$ or $2N$, respectively. Require $Q'\not\equiv2\bmod4$. Take $c=0$ for $P'Q'$ even and otherwise $c=\pm1$ with $c\equiv sQ'\bmod4$. Require the signs of
$$
 \frac{(P')^2-2Q'-sQ'\eta_j}{1+c\eta_j},
 \qquad \eta_j=2\cos(2\pi j/N),\quad (j,N)=1
$$
to be constant. These conditions hold under the stated real-root hypotheses, since sampling preserves the parity alternative and the numerator is a squared absolute value. For **nonreal** roots the same proof works at each index where these two conditions hold, without imposing the original parity alternative.

Apply [the prime-block formula (1)](three-anchors.md#2-a-character-at-every-prime-dividing-the-odd-conductor) to the sampled sequence. Put $m=N/p^{b_p}$. Its sampled cyclotomic factor at $m$ or $2m$ equals $C_{n/p^{b_p}}$, since $w=1$ or the sampled subscript is even and $w$ is a power of two. The other terms in that formula contribute trivial characters:

* Signs disappear since $p\equiv1\bmod4$. The factor $\Phi_m(1)$ is one or another compulsory prime, since $m$ contains at least one such prime.
* The denominator is a product of $1+c(\zeta_m^j+\zeta_m^{-j})$ over primitive classes modulo sign. For $c=0$ this is one. For $c=-1$ its absolute value is one, by factoring $1-X+X^2=(1+X^3)/(1+X)$. Both orders $m$ and $m/(m,3)$ are odd and greater than one.
* For $c=1$ the square of that product is $\Phi_{m/(m,3)}(1)^{\varphi(m)/\varphi(m/(m,3))}/\Phi_m(1)$, using $1+X+X^2=(1-X^3)/(1-X)$. Its absolute value is one except when $m=3r^v$ for another compulsory prime $r$, when it is $r$. Pairwise quadratic residuosity covers this too.

This proves (2), even when $S$ includes three or is empty.

## 3. Turning differences into a constant

Fix a prime $h$ outside the support, and a primitive residue $g\bmod h$. Put $2^L\parallel(h-1)/2$. Write $j(k)=\log_g(k)\bmod 2^L$ for $h\nmid k$, so $j(-k)=j(k)$. Choose an integer $0<d<2^L$. The bit
$$
                       f(x)=\binom{x}{d}\bmod2
$$
is periodic modulo $2^L$ for $x\ge0$, by expanding $(1+X)^{2^L}=1+X^{2^L}$ in characteristic two. Take representatives in $[0,2^L)$.

Suppose the reduction at a prime $p\in A$ has the following form for some primitive $h$th root $v$ in the algebraic closure of the residue field. Write $y=v+v^{-1}\in\mathbb F_p$. Require
$$
 \begin{aligned}
 P^2&\equiv y^2 Q\pmod p,\\
 T(k)&=\frac{v^k-v^{-k}}{v-v^{-1}},
 \qquad \text{nonsquare bit of }T(k)=f(j(k))\quad (h\nmid k).
 \end{aligned}                                                       \tag{3}
$$
In particular $y\ne0$, and coprimality gives $p\nmid PQ$. The roots are $Bv,Bv^{-1}$ on reduction, with $B=P/y$. The $T(k)$ lie in the prime field by their second-order recurrence. Put $l=n/p^{b_p}>2$. Möbius inversion gives
$$
           C_l=B^{\varphi(l)}\prod_{k\mid l} T(k)^{\mu(l/k)}\pmod p,
$$
since no factor vanishes and $v-v^{-1}$ cancels. Thus the bit in (2) is
$$
 \left(\prod_{r\mid l}(1+E^{j(r)}) f\right)
      \left(\sum_{r\mid l}(v_r(l)-1)j(r)\right),\qquad (Ef)(x)=f(x+1),   \tag{4}
$$
where $r$ runs over distinct primes. The exponent choices change only the evaluation point.

Each shift with $j(r)$ odd uses one degree. A shift with $j(r)\equiv2\bmod4$ uses two. Precisely, put $D=1+E$. Then $1+E^j=D^{2^{v_2(j)}}$ times a polynomial in $D$ with constant term one, for $j>0$. Pascal's rule gives $D^df=1$ and $D^{d+1}f=0$. So if the total of these weights equals $d$, (4) is **identically one**, contradicting (2).

For (1) put $k=|S|+1$. At $p_0$ choose $h_0$ making all $k$ other odd primes nonsquares, so their logarithms are odd. Take $d_0=k$. At $p_1$ choose $h_1$ with the same condition on its other odd primes, with two a square but not a fourth power. Take $d_1=k+2$. These choices handle $a=0$ and $a>0$, respectively. The following table supplies (3) for the example. In each row $y^2=P^2/Q$ modulo $p$.

| $p$ | $h$ | $g$ | $y^2-2$ | $d$ | Logs of $3,7$ and the other compulsory prime modulo $h-1$ | Log of 2 if used |
|---:|---:|---:|---:|---:|---|---|
|5560421|41|6|477056|3|15, 39, 7| |
|77929|17|3|63759|5|1, 11, 3|14|

## 4. Why these primes always exist

**First choose the auxiliary moduli.** For each requested row choose a different prime $h$ outside $S$. Make $h\equiv1\bmod 2^{L_*+1}$ where $L_*\ge2$ and $2^{L_*}>d$. Require every prime in $S$ to be a nonsquare modulo $h$ and two to be a square but not a fourth power.

Here and below we use the Chebotarev density theorem in the form that every conjugacy class in a finite Galois extension occurs at infinitely many unramified primes. Put $B=\mathbb Q(\zeta_{2^{L_*+1}})$. It contains $\sqrt2$ but cannot contain $\sqrt[4]2$, since the latter generates a non-Galois subfield and $B/\mathbb Q$ is abelian. Prescribe Frobenius fixing $B$ and negating $\sqrt[4]2$ in the splitting field $B(\sqrt[4]2)$. This gives precisely the required power conditions. We may prescribe independently that Frobenius negate every $\sqrt r$ for $r\in S$. Indeed the first field is unramified away from two, whereas every nontrivial quadratic subfield of the compositum of the $\mathbb Q(\sqrt r)$ ramifies at some odd prime. Any nontrivial intersection would contain such a quadratic field.

**Prescribing a whole character table.** Fix one row with $h,g,L,d$ as above. In $K=\mathbb Q(\zeta_h)^+$ let $\sigma$ be induced by $\zeta_h\mapsto\zeta_h^g$. Write
$$
 t_k=\frac{\zeta_h^k-\zeta_h^{-k}}{\zeta_h-\zeta_h^{-1}}.
$$
For $h\nmid k$ these are real cyclotomic units. The telescoping identity
$$
 t_{g^j}=\prod_{i=0}^{j-1}\sigma^i t_g
 \qquad\text{gives}\qquad N_{K/\mathbb Q}t_g=t_{-1}=-1.              \tag{5}
$$

Let $F$ be the unique subfield of degree $2^L$ and $z=N_{K/F}t_g$. The $2^L$ conjugates $\sigma^i z$ are **independent** in $F^\times/F^{\times2}$. In fact any nonzero space of relations is invariant under cyclic shift. Since $(\sigma-1)^{2^L}=0$ on the binary coefficient vectors, such a space contains a nonzero fixed vector. The only one is the all-ones vector. Its product is $-1$ by (5), impossible in the real field $F$.

Thus on the span of these classes we can prescribe the linear functional
$$
                        \sigma^i z\longmapsto f(i+1)+f(i).
$$
Compose with the norm from $K$ to $F$ on the span of the conjugates of $t_g$. By (5) this functional sends $t_{g^j}$ to $f(j)$ for every $j\ge0$, including $-1\mapsto0$ since $f(0)=0$ and the period divides $(h-1)/2$. This is the key point. No class-number or circular-unit index assumption is needed.

By quadratic Kummer theory this functional specifies an automorphism over $K$ of
$$
             E=K\big(\sqrt{\sigma^i t_g}:0\le i<[K:\mathbb Q]\big).
$$
Here a bit of one means negating the square root. The extension $E/\mathbb Q$ is Galois since the radicands form a full orbit. It is unramified away from $2,h$ since the radicands are units. Chebotarev supplies primes $p$ with a place of $E$ where this automorphism is Frobenius. Indeed one chooses the rational conjugacy class and then conjugates the place. Such $p$ split in $K$ and are one modulo four since the automorphism fixes $\sqrt{-1}$. Reduce $\zeta_h$ at a place extending the one on $K$, calling its image $v$. It has order $h$. The traces lie in $\mathbb F_p$ and the Frobenius actions give exactly the bits of (3), by Euler's criterion.

**Cross conditions.** Choose the compulsory primes successively after all auxiliary moduli have been chosen. For each new $p$ require $p$ nonsquare modulo every other row's $h'$ and square modulo every earlier compulsory prime. Avoid all the moduli and all earlier primes. The simultaneous residue prescriptions are possible: the cyclotomic field of conductor the product of these other, distinct odd primes intersects $E$ trivially. Their finite ramification sets are disjoint, and Minkowski's discriminant bound rules out any nontrivial number field unramified at every finite prime. Chebotarev in the compositum therefore gives infinitely many choices. Quadratic reciprocity makes the square conditions symmetric. Finally choose $u$ by the Chinese remainder theorem to be the corresponding $y^2$ modulo each compulsory prime. This proves the assertion.

## 5. Optional primes

Let $s=|S|$. One can allow every exponent on every prime of $S$ to vary independently **from zero upwards**, using $s+2$ compulsory primes. Make all optional primes, including two, have weight two. Then one compulsory prime for each possible count of optional primes suffices.

Take $|A|=s+2$ and assign a row to each $0\le t\le s+1$ with
$$
                    d=|A|-1+2t .
$$
Change just the first step of §4. At each auxiliary modulus $h$ require **every** prime of $S\cup\{2\}$ to be a square but not a fourth power. To see this is possible, work over the same field $B$ and adjoin fourth roots of all these primes. In $B^\times/B^{\times4}$ each odd prime in $S$ has order four and is independent of the others and of two by valuations above that prime, since $B$ is unramified there. The class of two has order two by the argument in §4. As $B$ contains the fourth roots of unity, the Kummer pairing therefore permits an automorphism negating each fourth root and fixing $B$. Chebotarev gives the required primes $h$. In the remaining steps of §4 keep each compulsory prime a nonsquare modulo the other rows' auxiliary moduli.

Use the resulting congruence modulo $\prod_{p\in A}p$. For each index with all compulsory primes, let $t$ count the primes from $S\cup\{2\}$ actually present. The assigned row has the required weight. Even a replacement set of at most $s+1$ optional primes outside $A$ works if each is a square but not a fourth power modulo every auxiliary modulus.

This flexibility has a cost. All compulsory primes must occur, the congruence controls the recurrence, and the complex case still needs its sign and parity tests. The proof is existential and gives no efficient size bound on the added primes.

## 6. Why these tests alone cannot be universal

Fix **any** recurrence in the real-root parity classes of §1 and **any** index $n$ having at least two distinct odd prime factors. Infinitely many new primes $q$ make **all** the tests (2) pass simultaneously at $nq^e$ for **every** $e\ge1$, including the new test at $q$ itself. One can even do this simultaneously for any finite collection of such recurrences and indices.

Take $q$ larger than the index primes and one modulo
$$
 \operatorname{lcm}\left(4|C_n|,\ p(p^2-1)\ \text{for odd primes }p\mid n\right).
$$
For a finite list combine the moduli by least common multiple and use Dirichlet's theorem. At $q$ the required symbol is $(C_n/q)=1$ by quadratic reciprocity and the supplementary laws. Also $q\nmid C_n$, so $q$ cannot return at $nq^e$. Every odd prime block leaves at least two odd primes, so the character formula has no additional factors, even without pairwise quadratic residuosity.

At an old odd prime $p$ put $l=n/p^{v_p(n)}$ and $G(X,Y)=\Phi_l(X,Y)$. The old character tests the value of the polynomial
$$
                    \frac{G(X^{q^e},Y^{q^e})}{G(X^{q^{e-1}},Y^{q^{e-1}})}
                    =\Phi_{lq^e}(X,Y)
$$
on the reduced roots. Both roots belong to $\mathbb F_{p^2}$, so the powers in numerator and denominator fix them. When the denominator is nonzero, the ratio is one. If the denominator vanishes, both roots are nonzero by coprimality. The zero is simple in $X$ because $p\nmid l$. Differentiate the polynomial identity after clearing denominators. Both inner derivatives at the first root are one because $q\equiv1\bmod p(p^2-1)$. Thus the quotient still evaluates to one. This proves the obstruction, including when an earlier cyclotomic factor vanishes on reduction.

The same construction defeats any finite list of extra odd test primes $v$ outside the original index. Include $v(v^2-1)$ in the least common multiple. Apply the argument with $p=v$ and $l=n$, obtaining $C_{nq^e}\equiv1\pmod v$. Thus an external prime may help, but no fixed finite list supplies an obstruction everywhere.

**Concrete check.** At $P=2,Q=-1,n=15$ take $q=129121$. Here $C_{15}=1345$ and $5\mid C_3$, so the derivative case really occurs. All the block tests pass, yet there is a witness at every $15q^e$. To see this, work modulo 83. The recurrence returns to $(0,1)$ after 168 steps and $q\equiv97\bmod168$ with $97^2\equiv1\bmod168$. The values
$$
 G_j=\frac{U_{15j}U_j}{U_{3j}U_{5j}}\bmod83
$$
are $17,55$ at $j=1,97$, respectively, of opposite quadratic characters. Thus $C_{15q^e}=G_{q^e}/G_{q^{e-1}}$ on reduction is a nonsquare. Since the cyclotomic value is positive and no index prime divides it, the [order argument](return-rank.md#1-locate-the-old-factor) gives the witness. This final calculation uses a prime outside the index, which is exactly the information missed by the block tests.


## Verification and inputs

Run `python3 audit_free_support.py`. The [script](audit_free_support.py) checks the example's complete finite character tables and every cyclic shift of (4), then independently computes sampled cyclotomic characters by matrix powers on the original sequence. These computations do not establish the existence argument in §4. The external inputs there are the standard Chebotarev density theorem, the Kummer pairing for square and fourth roots in characteristic zero, quadratic reciprocity and Minkowski's discriminant bound. The arithmetic reduction in §2 relies on earlier proof drafts. No end-to-end Lean verification or novelty claim is made.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof draft, exposition and checks.
