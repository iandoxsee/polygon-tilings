# Using the opposite sign at a simple index prime

**Paper draft for independent review.** Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.

Let $P,Q$ be fixed odd coprime integers with $P^2<4Q$ and nontorsion ratio of roots $a,b$. The recurrence is $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. Call a prime a witness at $n$ if it first divides $U$ at $n$, avoids the discriminant and occurs to odd valuation. Let $q>3$ be prime and $k>1$ odd, prime to $3q$, with all prime factors smaller than $q$. Both $n=qk$ and $n=2qk$ are covered. We start with
$$
 n=qk\quad(Q\equiv3\bmod4),\qquad
 n=2qk\quad(Q\equiv1\bmod4).
$$
Write $G=\mathbb F_q^\times/\{\pm1\}$, $d=|G|$, $L=\mathbb Q(\zeta_q)^+$, $\eta_x=\zeta_q^x+\zeta_q^{-x}$ and $h_x$ for the automorphism indexed by $x$. Assume

1. The negative sign rows of the real sine units $E_a$ at $q$, their translates and the constant row span $\mathbb F_2^G$.
2. The residue of 3 generates $G$.

**Claim.** For every fixed $B$, all sufficiently large $q$ give a witness whenever $\omega(k)\le B$ and the divisor sum $\sum_{e\mid k}\mu(k/e)h_e$ is nonzero over $\mathbb F_2$. The latter condition is automatic for prime powers $k=p^b$, and for arbitrary $k$ if $q\equiv3\bmod4$. Indeed, the sum is a translate of $\prod_{p\mid k}(1+h_p)$, and when $d$ is odd a faithful character into $\overline{\mathbb F}_2^\times$ is nontrivial on every such $h_p$. There is no bound on the exponents at these other primes. In particular $p<q$ can grow with $q$ with no spacing condition. Section 5 also allows arbitrarily many distinct primes when $q$ is sufficiently large compared with $\operatorname{rad}(k)$. We assume no result about infinitely many $q$ passing either test.

The proof uses a missing witness to compare two families of signs. At a prime dividing the comparison element, the variable becomes the **negative** of a $q$th root of unity. The correction factors are global units even on the diagonal. The remaining obstruction is a short difference equation in the additive group modulo $q$.

![From two sign comparisons to an invariant difference](opposite-sign.svg)

## 1. Two sign comparisons

Write $\sigma=1$ for odd $n$ and $-1$ otherwise, $z=\sigma b/a$ and $\zeta=\zeta_q$. Then $z+z^{-1}=\sigma(P^2/Q-2)\equiv1\pmod4$. Define
$$
 F_i(X)=\prod_{j=\pm i}\Phi_k(\zeta^jX),\qquad
 D_i=Q^{\varphi(k)}z^{-\varphi(k)}F_i(z).
$$
Each $D_i$ belongs to $L$ by reciprocity. Since $\varphi(k)$ is even, this is $a^{2\varphi(k)}F_i(z)$ and the product over $i\in G$ is $\Phi_n(a,b)$. Put $Y(i)=[D_i<0]$.

At failure every ratio $D_i/D_j$ has even valuations. Indeed outside $q$ the reduced $q$ components are disjoint across blocks, so a prime of $L$ can divide only one block. Primes dividing $Q$ do not divide the product. A rational prime $r\mid k$ cannot occur, since the reduced order of $a/b$ would be divisible by $q$ and divide $r\pm1$, impossible for odd $r<q$. At two the reduced ratio has order three and the $q$ component survives. All other primes away from $q$ have exact order $n$ and odd valuation would give a witness. At $q$ conjugacy and total ramification give equal valuations.

Take
$$
 H_i=\prod_{e\mid k}(1-\eta_{ei})^{\mu(k/e)}.
$$
These are units since $1-\eta_x=-\eta_{3x/2}/\eta_{x/2}$ and each $\eta_v$ with nonzero index is a unit. Reducing the reciprocal expression for $D_i$ at trace one amounts to using a primitive sixth root $w$. Since $e\mid k$ is prime to six, $w^e+w^{-e}=1$. Thus $D_i\equiv Q^{\varphi(k)}H_i\pmod4$ by Möbius inversion. The adjusted ratios $(D_i/H_i)/(D_j/H_j)$ have even valuations and are square modulo four at two. By quadratic Hilbert reciprocity their sign vectors pair trivially with every unit sign row. Hypothesis 1 therefore gives $Y(i)=[H_i<0]+\mathrm{constant}$.

For $x$ modulo $q$ define $C(x)=[\eta_{x/2}<0]$, with $C(0)=0$. This is the parity of the absolute least residue of $x$. Put $B(x)=\sum_{e\mid k}\mu(k/e)C(ex)$ over $\mathbb F_2$. The displayed unit identity gives
$$
             Y(i)=B(i)+B(3i)+\mathrm{constant}.                 \tag{1}
$$

Now take
$$
 Z=-\frac{P^2-2Q+\sigma Q\eta_1}{1+\eta_1},\qquad
 f(h)=[hZ<0].
$$
The denominator is a unit, $Z\equiv1\pmod4$ and at any prime dividing $Z$ we have $z=-\zeta^{\pm1}$ in a residue extension. No such prime divides $Q$. Consider
$$
 \Gamma_i=(-\zeta)^{-\varphi(k)}F_i(-\zeta)
    =\prod_{e\mid k}(\eta_e+\eta_{ei})^{\mu(k/e)}.
$$
Here $e$ is odd and the signs cancel since $\sum_{e\mid k}\mu(k/e)=0$. Each factor inside is $\eta_{e(i+1)/2}\eta_{e(i-1)/2}$. Even at $i=\pm1$ the copies of $\eta_0=2$ cancel, so $\Gamma_i$ is a global unit. It has sign bit $B(i+1)+B(i-1)$.

Pair $Z$ with $(D_i/\Gamma_i)/(D_j/\Gamma_j)$ by Hilbert reciprocity. At two the first entry is unramified and the second is a unit. At odd places dividing $Z$ the second reduces to one by reciprocity of $F_i$. Elsewhere both valuations are even. The real symbols alone remain, giving
$$
 \sum_{h\in G} f(h)Y(hi)=U(i+1)+U(i-1)+\mathrm{constant},\qquad
 U(x)=\sum_{h\in G} f(h)B(hx).
$$
This second identity does not require hypothesis 1. Substitution of (1) gives, for $i\ne0$,
$$
 U(i+1)+U(i-1)+U(i)+U(3i)=K.                                 \tag{2}
$$
All these functions are even on the additive group, and $U(0)=0$.

## 2. Differencing makes dilation visible

Let $\Delta_a V(x)=V(x+a)+V(x-a)$. The left side of (2) vanishes at zero. Applying $\Delta_{1/2}$ gives, with $V=\Delta_{3/2}U$,
$$
                  V(x)+V(3x)=K[x=\pm1/2].
$$
Summing over folded nonzero residues gives $K=0$. Thus $V$ is constant off zero by hypothesis 2. Since $\Delta_{1/2} C(x)=[x\ne0]$ by folded parity, $U(x)=c C(x/3)$ for some bit $c$. Indeed the difference between the two solutions is invariant under adding three, and is zero at zero.

For an odd $a$ prime to $q$ put $R_a(x)=[E_a(\zeta^x)<0]$, $E_a(Z)=Z^{(1-a)/2}(1-Z^a)/(1-Z)$. The identity $E_{a(q+2)}$ expanded in both orders gives
$$
           C(ax)+C(x)=R_a(x)+R_a(2x),
$$
since $E_{q+2}(\zeta^x)=\eta_{x/2}$. Write
$$
 W(h)=\sum_{e\mid k}\mu(k/e) f(h/e)+c[h=1/3].
$$
Then $\sum_h W(h) C(hx)=0$ for every $x$. Replacing $x$ by $ax$ and adding, $W(h)+W(h/2)$ pairs trivially with all translates of all $R_a$ and also with the constant row. By hypothesis 1 this vector is zero. In particular
$$
             \sum_{e\mid k}\mu(k/e)\big(f(2x/e)+f(x/e)\big)
$$
is supported on at most two folded residues.

## 3. Why these few positions cannot suffice

Up to complement, $f(h)$ samples the indicator $f_0(h/q)$ of the symmetric gap between radii $1/3$ and $\alpha=\arccos(|P|/(2\sqrt Q))/\pi$ or $1/2-\alpha$, as determined by the sign $\sigma$. The latter endpoint $\beta$ is fixed and irrational by nontorsion. Work on $\mathbb R/\mathbb Z$ with $F(x)=f_0(2x)+f_0(x)$ modulo two. After cancelling equal multipliers up to sign, §2 gives a nonempty list $a_1,\ldots,a_r$ of residues $1/e$ pairwise distinct up to sign with $r\le 2^B$, for which $\sum_i F(a_i x/q)$ vanishes outside at most four nonzero residues $x$.

If this holds along growing $q$, pass to fixed $r$ and a diagonal subsequence on which each fixed integer relation $\sum m_i a_i\equiv0\pmod q$ eventually holds or eventually fails. The subgroup of eventual relations is saturated since $q$ is prime and grows. The uniform grid points $(a_1 x/q,\ldots,a_r x/q)$ thus converge in distribution to Haar measure on the connected subtorus cut out by those relations. Indeed every integer Fourier mode has the required limiting average by the complete geometric sum, and the assertion follows by trigonometric approximation. Each coordinate is a nonzero character on this torus, and no two are equal up to sign. Thus the jump sets have measure zero and the sum of the $F$ bits must vanish almost everywhere.

This is impossible. In the free character lattice choose any primitive direction containing a coordinate and write all coordinates in that direction as multiples of the primitive character. The absolute multipliers are distinct. Let $A$ be the largest. At primitive coordinate $\beta/(2A)$ only the term $f_0(2Ax)$ jumps in that direction. Smaller multipliers cannot reach the irrational boundary or a rational one there. The coordinates in other directions have jumps on finitely many proper lower-dimensional subsets of this fiber and can be avoided. Crossing at such a point changes the bit on an open set. This proves the claim.

**Limits.** The result is conditional on tests at the one prime $q$, with no class-number or tests at $k$. There is no assertion of infinitely many admissible primes $q$ or an effective uniform threshold. The squarefree case permits both primes to grow together. Section 4 treats the other sign of the dyadic reference.

## 4. The other dyadic reference

The same conclusion holds for the remaining parity, namely $\sigma Q\equiv1\pmod4$. Keep $z,D_i$ unchanged. Now $z+z^{-1}\equiv-1\pmod4$. Put
$$
 H_i=\prod_{e\mid k}(-1-\eta_{ei})^{\mu(k/e)},\qquad
 Z=-\frac{P^2-2Q-\sigma Q\eta_1}{1+\eta_1},\qquad
 B(x)=\sum_{e\mid k}\mu(k/e) R_e(x)
$$
where $R_e(0)=0$. As before the reference factors are units, the ratios normalized by $H$ are unramified at two and $Z\equiv1\pmod4$. The sine identity $E_{3e}$ in both orders gives
$$
 [H_i<0]=\sum_{e\mid k}\mu(k/e)R_3(ei)=B(i)+B(3i).
$$
At divisors of $Z$ the argument becomes $\zeta^{\pm1}$. Use only $i\ne\pm1$, with
$$
 \Gamma_i=\prod_{e\mid k}(\eta_e-\eta_{ei})^{\mu(k/e)}
          =\prod_{e\mid k}\big(E_e(\zeta^{i+1})E_e(\zeta^{i-1})\big)^{\mu(k/e)}.
$$
Indeed $\eta_e-\eta_{ei}$ divided by $\eta_1-\eta_i$ is the product of the two sine quotients. The denominator cancels by the zero sum of exponents. This gives the same sign equation off the two diagonal labels. At those labels $\Phi_k(1)$ can be a nonunit and we impose no equation.

Write $\mathbf 1_*(x)=[x\ne0]$ and $\delta_v(x)=[x=\pm v]$. The left side of (2) now equals $K\mathbf 1_*+D\delta_1$ for two bits. Applying $\Delta_{1/2}$ gives
$$
 V(x)+V(3x)=(K+D)\delta_{1/2}(x)+D\delta_{3/2}(x).
$$
Summing over $G$ gives $K=0$. Subtract $D\delta_{3/2}$ from $V$ to obtain an invariant function. Since $\Delta_{3/2}\mathbf 1_*=\delta_{3/2}$ we conclude
$$
 U(x)=c C(x/3)+D\mathbf 1_*(x).
$$
Subtract the translate by $a$ as before. Now $B(ax)+B(x)=\sum_{e\mid k}\mu(k/e)R_a(ex)$ by the sine identity. The constant on nonzero arguments disappears, so hypothesis 1 gives
$$
 \sum_{e\mid k}\mu(k/e) f(h/e)=c\big([h=1/3]+[h=2/3]\big).
$$
Indeed the two sides have equal pairings with all translates of $R_a$ for every odd unit index $a$, and both sides have even weight. Apply §3 with $F=f_0$ and the unique jump at $\beta/A$. This proves both parities.

## 5. One binary matrix and unbounded support

The two hypotheses at $q$ are equivalent to **one** check. Take the row $[q<3x<2q]$ with $x$ represented between 1 and $q-1$, all its multiplicative translates and the constant row. Check that their binary rank is $d$. Indeed the row is $R_3$. If $3$ generates $G$, every $R_a$ is a sum of translates of this row, up to a constant. This follows by writing $a=\pm3^j\bmod q$ with odd lifts and using the product identity for $E_{3^j}$. Conversely if the subgroup generated by 3 has index $s>1$, the sum of $R_3$ along each coset is the same bit, by the same product identity with $3^{d/s}=\pm1\bmod q$. This property survives translation, addition and the constant row. A singleton does not have it. Full rank therefore forces generation.

There is also a direct bound with **no** restriction on the number of primes of $k$. Let $A=\operatorname{rad}(k)$, and put
$$
 \alpha=\arccos(|P|/(2\sqrt Q))/\pi,\qquad
 \beta=\begin{cases}
  1/2-\alpha & \text{in §§1–3 for }\sigma=1\text{ or §4 for }\sigma=-1,\\
  \alpha & \text{otherwise}.
 \end{cases}
$$
These are exactly the irrational cutoffs obtained by setting the numerator of the corresponding $Z$ equal to zero. Put $u=\min(\beta,1/3)$, $v=\max(\beta,1/3)$ and $\gamma=\min(u,v-u)>0$. Under the one matrix check it suffices that
$$
                         q>6 A/\gamma .
$$
No divisor sum check is required in this range.

Indeed evaluate the sparse conclusion of §2 or §4 at $x=kj\bmod q$ for positive integers $j$. The multipliers $k/e$ for nonzero Möbius terms run once over all divisors of $A$. The largest multiplier is $M=2A$ in §2 and $M=A$ in §4. Every other multiplier is at most $M/2$. For
$$
               \frac{uq}{M}<j<\frac{(u+\gamma)q}{M}
$$
the largest term is in the gap, and every smaller term is below it. A possible complement cancels by evenness of the number of terms. There are at least three such integers since the length exceeds three. They give distinct folded residues after multiplication by $k$, since $0<j<q/2$. This contradicts the support bound of two. This proof explains why the radical of the cofactor suffices even for large exponents.

**Limits and checks.** We do not prove that infinitely many primes pass the matrix check. One row with all its translates spanning the space is a stronger hypothesis than a single surviving character component. In §3 the threshold for bounded support is ineffective. The explicit inequality above is a different sufficient condition. Run `python3 check_sqnext.py` and `python3 check_sqplus.py` with SymPy for finite tests of both comparisons and the difference equation. These are paper arguments, with no end-to-end Lean verification.

[ShiftEquation.lean](ShiftEquation.lean) proves the differentiation identity and the folded-cycle implication, including the two possible exceptional terms, with the cycle and folded equation supplied. See the [axioms](shift-equation.txt). Run `python3 audit_inverse.py` for a separate comparison of the one-row test with the two original hypotheses.
