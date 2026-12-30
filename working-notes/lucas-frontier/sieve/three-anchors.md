# Three quadratic characters give inconsistent equations modulo three

**Proof draft for independent review.** Usually a prime already dividing the index is one we need to exclude from the answer. Here it becomes a test. Remove its whole power from the index and evaluate the earlier cyclotomic factor modulo that prime. Three such tests give linear equations in **all** the prime exponents. Their sum is impossible.

![The three columns sum to zero but the target column does not.](three-anchors.svg)

## 1. An explicit family

Use $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$ with $P,Q$ coprime nonzero integers and distinct roots $\alpha,\beta$ of nontorsion ratio. A witness first divides the sequence at its specified index, avoids $P^2-4Q$, and occurs to odd order.

**Theorem.** Suppose $P^2>4Q$, either $P$ is even or $4\mid Q$, and
$$
                  4Q\equiv -625P^2\bmod 6\,331\,753 .
$$
In particular one may take $P=2,Q=-625$. There is a witness at every index
$$
          n=2^a\,41^b 397^c 389^d\prod_{r\in S}r^{e_r}
$$
where $a\ge0$, $b,c,d\ge1$, $S$ is any finite set of further odd primes obeying the rule below, and every $e_r\ge1$.

For $h=7,9,13$ and $r$ coprime to $h$, define $\rho_h(r)$ modulo three by writing $r\equiv\pm2^j\bmod h$ and taking $j\bmod3$. The groups modulo sign have orders $3,3,6$ respectively and two generates each. The rule is
$$
        (r,819)=1,\qquad \rho_7(r)=\rho_9(r)=\rho_{13}(r)\ne0.
$$
It permits 32 of the 432 reduced classes modulo $819=7\cdot9\cdot13$, including the primes $59,347,409,439,457,563,569$. The density $2/27$ is among primes, by CRT and the prime number theorem in progressions. There is no restriction on how many of these primes occur or on their exponents. The three displayed odd prime factors are compulsory.

The theorem addresses the real-root coefficient classes outside the [odd-coefficient Lean theorem](../../lean/proof.md) and the real-root theorem for $Q\equiv2\bmod4$ [cited here](return-rank.md#2-a-quotient-that-can-be-tested-at-both-moduli). The character calculation also works for nonreal roots under an explicit sign hypothesis in §3. It does not establish an eventual threshold for an arbitrary fixed recurrence.

## 2. A character at every prime dividing the odd conductor

Here we give the general argument that supplies each equation. For $k>2$ write $C_k=\Phi_k(\alpha,\beta)$ for the homogeneous cyclotomic value.

Let $N$ be odd with at least two distinct prime factors and let the target be $N$ or $2N$, with $s=1$ or $-1$, respectively. Let $K=\mathbb Q(\zeta_N)^+$ and $\eta_j=\zeta_N^j+\zeta_N^{-j}$. Suppose $Q\not\equiv2\bmod4$. Put $c=0$ for $PQ$ even and otherwise choose $c=\pm1$ with $c\equiv sQ\bmod4$. Define
$$
                 Z=\frac{A-B\eta_1}{1+c\eta_1},
           \qquad A=P^2-2Q,\quad B=sQ.
$$
Assume a failure and matching signs, meaning $Z$ has constant sign at all real embeddings. The [parity lemma](matched.md#1-the-parity-of-a-returning-prime) makes all its valuations even. Choose $\epsilon=\pm1$ so that $\epsilon Z$ is square modulo four at two. For example take $\epsilon=1$ for $4\mid Q$, $\epsilon\equiv -sQ\bmod4$ for even $P$, and $\epsilon=-1$ for odd coefficients. In the even-$P$ case use $2-\eta_1\equiv-(2+\eta_1)\bmod4$. Let $\delta=1$ if $\epsilon Z$ is totally negative and zero otherwise. Then
$$
                         Y=\epsilon Z(\eta_1-2)^\delta
$$
is totally positive, of even valuations and square modulo four. Indeed $\eta_1-2$ is a negative unit in every embedding since $N$ has at least two prime divisors, and $\eta_1-2\equiv 2+\eta_1=\eta_{1/2}^2\bmod4$.

For any $p\mid N$ put $p^v\parallel N$, $m=N/p^v$, $d_m=\varphi(m)/2$, and take $h=m$ or $2m$ according as $s=1$ or $-1$. Write
$$
 L_m(c)=\prod_{j\in(\mathbb Z/m)^\times/\{\pm1\}}
                   (1+c(\zeta_m^j+\zeta_m^{-j})).
$$
Unless $m=3,c=1$, the following symbol is defined and necessarily **positive**:
$$
 \left(\frac{\epsilon^{d_m} C_h\,
   ((-1)^{d_m}\Phi_m(1))^\delta / L_m(c)}{p}\right)=1.             \tag{1}
$$
The fraction inside denotes reduction modulo $p$.

**Proof.** The missing test is supplied by
$$
              T=(\zeta_N-\zeta_N^{-1})(\zeta_{p^v}-\zeta_{p^v}^{-1})\in K.
$$
The first factor is a unit. The second generates the prime above $p$ in the field of $p^v$th roots of unity. Adjoining the $m$th roots is unramified at $p$. Passing to the real subfield also preserves these valuations since complex conjugation acts nontrivially on the $m$th roots on reduction. Thus $(T)$ is exactly the product of all primes over $p$ in $K$, each to the first power.

The denominator of $Z$ reduces to a nonzero element above $p$, since a primitive odd-order root with trace $-c$ would have order three for $c=1$, or order six for $c=-1$ (in characteristic three these degenerate to orders one and two, still impossible). The numerator is also a unit there. For smaller primes this follows from the order test in the parity lemma, and for the largest from its return conclusion. Thus $Y$ is a unit above $p$.

Apply quadratic Hilbert reciprocity to $(Y,T)$. At the real places $Y$ is positive, at two it defines an unramified or split extension, and at odd places off $p$ it has even valuation against a unit. The remaining product is the product of quadratic characters of $Y$ at every place over $p$. Each character equals the prime-field character of the residue norm. In the product of these norms each primitive trace of order $m$ occurs exactly once, modulo sign. Indeed inertia at $p$ acts on the $p^v$th roots and fixes the $m$th roots. Its image has order $\varphi(p^v)$ in the real group since $m>1$ is odd. The inertia cosets are therefore indexed by the primitive $m$th roots up to sign, and Frobenius orbits give the residue norms. Pairing opposite roots identifies the numerator product as $C_h$ and the product of $\eta_j-2$ at conductor $m$ as $(-1)^{d_m}\Phi_m(1)$. This proves (1).

In particular if $m$ has at least two distinct prime factors, then $d_m$ is even and $\Phi_m(1)=1$. For $c=0$ this leaves just
$$
                              (C_h/p)=1.                         \tag{2}
$$
For $c=\pm1$ the same conclusion holds if $3\nmid m$ and $p\equiv1\bmod4$. Indeed $1\pm\eta_j$ at conductor $m$ are units by factoring $1\pm X+X^2$, so $L_m(c)=\pm1$. This is an index-prime condition. The [derivative transfer](trace-transfer.md) instead tests the new factor at prime divisors of the earlier one.


**One-character corollary.** Fix any real-root sequence with $P$ even or $4\mid Q$. Fix an odd $m>1$, and put $h=m$ or $2m$ with $s=1$ or $-1$ respectively. Put $\delta=0$ for $4\mid Q$. For even $P$ instead take $\delta=1$ if $sQ\equiv1\bmod4$ and zero otherwise. For every odd prime $p\nmid m$,
$$
   \left(\frac{C_h\Phi_m(1)^\delta}{p}\right)=-1
    \quad\Longrightarrow\quad
    \text{a witness exists at every }hp^v\quad(v\ge1).
$$
Indeed take $N=mp^v$. Here $c=0$, the signs are positive and $\epsilon=(-1)^\delta$, so (1) applies with the signs cancelled. No assumption on the relative size of $p$ and the factors of $m$ enters.

If $h$ already has a witness, the test certifies half the primes $p$ even within each reduced progression modulo $h$. Such a witness $\ell$ is odd since $P$ even or $4\mid Q$ rules out the first occurrence of two past index two. Also $\ell\nmid h$, since the reduced order $h$ divides $\ell\pm1$. Its odd valuation in $C_h$ persists after multiplication by $\Phi_m(1)^\delta$, whose prime divisors divide $m$. Thus by quadratic reciprocity, varying $p\bmod\ell$ while keeping its classes modulo four, $h$ and the other odd prime divisors fixed gives equally many positive and negative characters. Apply CRT and the prime number theorem in progressions. This is a density of certificates only.

## 3. Applying the test after sampling

Write the index of the theorem as $n=2^a N$ with $N$ odd, and put $w=2^{\max(a-1,0)}$. The target in the sampled sequence with roots $\alpha^w,\beta^w$ is $N$ for $a=0$ and $2N$ otherwise. Absence of a witness at $n$ implies absence at that sampled target by [the sampling lemma](index-reduction.md). At a prime $p$ among $41,397,389$, write $n_p=n/p^{v_p(n)}$. Formula (2) gives
$$
                          (C_{n_p}/p)=1.                         \tag{3}
$$
Indeed the sampled roots are still real, and their coefficients satisfy the same parity alternative by recurrence. The untwisted factor has positive sign at every embedding, since at $s=1$ it is the squared absolute value of $\alpha^w-\zeta_N^j\beta^w$ and at $s=-1$ use $-\zeta_N^j$. The odd cofactor $m$ retains two other odd primes. Finally $\Phi_h(\alpha^w,\beta^w)=C_{n_p}$ since $w=1$ or $h$ is even and $w$ a power of two.

Thus the rest of the proof applies unchanged to either root type whenever the sampled coefficients have second coefficient not congruent to two modulo four and the sampled signs match. Even for odd sampled coefficients the second case of (2) applies, since $3\nmid N$ and the three primes are one modulo four. The sign hypothesis here is at the sampled index. In particular it is not a claim about all powers of two for a fixed nonreal pair.

## 4. Turning (3) into three short equations

The modulus of the coefficient condition is $41\cdot397\cdot389$. Coprimality ensures $p\nmid Q$ at each of these primes. The trace $x=P^2/Q-2$ reduces as follows. The ratio $u=\alpha/\beta$ on reduction has the order $h$ shown, found by iterating $D_0=2,D_1=x,D_{j+2}=xD_{j+1}-D_j$ until the first positive subscript with value two. Here $h$ denotes a residual order, separate from the index in §2.

| $p$ | $x$ | $h$ | $y=D_{(h+1)/2}(x)$ | $f(0),\ldots,f(5)$ | $b_p$ |
|---:|---:|---:|---:|:---|---:|
| 41 | 14 | 7 | 37 | 001001 | 2 |
| 397 | 193 | 9 | 275 | 001001 | 2 |
| 389 | 176 | 13 | 302 | 000111 | 1 |

Take $v=u^{(h+1)/2}$ so $v^2=u$ and $v+v^{-1}=y$. Define
$$
 T(k)=\frac{v^k-v^{-k}}{v-v^{-1}},\qquad
 f(j)=\text{nonsquare bit of }T(2^j)\bmod p .
$$
The quantities $T(k)$ lie in the prime field by the recurrence with coefficients $y,1$. They are nonzero when $k$ is prime to $h$. Since $-1$ is square at each $p$, the bit of $T(k)$ depends only on $k$ up to sign modulo $h$. Thus $f$ is read cyclically modulo six, repeating a three-term word for the first two rows.

For $k\mid n_p$, every $k$ is prime to $h$. Under reduction the two original roots can be written $Bv,Bv^{-1}$ with $B=P/y$ a nonzero prime-field element. By the Möbius identity,
$$
 C_{n_p}=\prod_{k\mid n_p}(\alpha^k-\beta^k)^{\mu(n_p/k)}
          =B^{\varphi(n_p)}\prod_{k\mid n_p}T(k)^{\mu(n_p/k)}
 \quad\bmod p .
$$
The common factor $v-v^{-1}$ cancels and the power of $B$ is square. No constituent vanishes.

For each $r\mid n_p$ prime choose $j_r$ with $r\equiv\pm2^{j_r}\bmod h$. Put $e_r=v_r(n_p)$ and write $A$ for cyclic translation, $(Af)(x)=f(x+1)$. The nonsquare bit of the last product is
$$
       \left(\prod_{r\mid n_p}(1+A^{j_r}) f\right)
             \left(\sum_{r\mid n_p}(e_r-1)j_r\right),              \tag{4}
$$
where products and sums over $r$ range over distinct primes. This just lists the divisors with nonzero Möbius coefficient, using that a sign bit does not change on inversion.

In the third row replace $f(j)$ by $f(j)+(j\bmod2)$. The discarded linear bit is killed by any two differences, and there are always two other required primes. This leaves the three-periodic words $001,001,010$. Each has a single one in position $b_p$, numbering from zero. Add the constant one, which any difference kills. We now have a three-periodic word $g$ of weight two with its unique zero at $b_p$.

All shifts $\rho_h(r)$ occurring in (4) are nonzero. For such a shift $j$, the identity $g(x)+g(x+1)+g(x+2)=0$ gives $(1+A^j)g=A^{-j}g$. Therefore (3) requires the equation
$$
              \sum_{r\mid n_p}(e_r-2)\rho_h(r)=b_p\bmod3.         \tag{5}
$$
The coefficient columns for the three compulsory primes, assigning zero at the removed prime, are
$$
 \begin{pmatrix}
 0&1&2\\
 2&0&1\\
 1&2&0
 \end{pmatrix}.
$$
The same check verifies that every off-diagonal shift is nonzero. Every additional allowed prime, including two when present, has a constant column. Each column sums to zero modulo three. But the right sides of (5) sum to $2+2+1\equiv2\bmod3$. This contradiction proves the theorem.

**Reproduction.** Run `python3 audit_three_anchors.py` in this directory. The [script](audit_three_anchors.py) checks the small trace and character tables and independently evaluates 486 triples of cyclotomic characters by binary powers of the original recurrence. The unrestricted exponents come from identity (4), not the sample count. The proof uses the earlier parity and sampling lemmas and is not Lean verified. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, exposition and checks.
