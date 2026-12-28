---
title: "Primitive divisors and conjugate square classes at Lucas indices 21 and 42"
author: "Ian Doxsee"
subtitle: "With an extension at 17 and 19 · Research draft for review"
geometry: margin=0.88in
fontsize: 11pt
colorlinks: true
header-includes: |
  \setlength{\emergencystretch}{4em}
  \raggedbottom
---

# 1. The statements

Let $U_0=0,U_1=1$ and $U_{j+2}=P U_{j+1}+C U_j$ with coprime integers $P>0,C\ne0$ and $\Delta=P^2+4C>0$. Thus $Q=-C$ in standard notation. A primitive divisor of $U_N$ is a prime dividing neither $\Delta$ nor any earlier positive-index term.

**Proposed theorem.** There is a primitive divisor of odd multiplicity at every index
$$
 2^a 3^b 7^c\quad(a\ge0,\ b,c\ge1),\qquad
 2^a q^b\quad(a\ge0,\ b\ge1,\ q\in\{17,19\}).
$$

In particular the first assertion supplies the two missing base indices of totient twelve. The earlier papers handle 13 and 26 [2], and 28 and 36 [3]. With [1–3] this would classify every index with $8\le\varphi(N)\le12$ for these parameters, with only the Pell exception $(P,C,N)=(2,1,30)$. The proof here uses the descent and local uniqueness arguments of [1, §§4–5]. It does not assume the longer modular proofs about Pell or Fibonacci numbers. This is a contribution toward Granville's question [4, §7] on varying the index. The set of index primes covered is restricted.

**Idea.** At 21 and 42 the classes of conjugate linear factors can differ. We track their permutation. Three chosen factors supply an elliptic curve using only the **product** of their classes. One triple has a rank-zero advantage at 21. At 42 switching to a rank-two curve gives a stronger rational-coordinate test than our first rank-one attempt. A smaller rank alone need not give a better test.

# 2. The precise arithmetic reduction

Write $\alpha,\beta$ for the roots of $X^2-PX-C$ and put $A_N=\Phi_N(\alpha,\beta)$ with homogeneous $\Phi$. The base indices for the first assertion are 21 and 42. Write $x=C/P^2>-1/4$, so $A_L=P^{12} f_L(x)$ with
$$
\begin{aligned}
 f_{21}(x)&=1+13x+64x^2+146x^3+148x^4+48x^5+x^6,\\
 f_{42}(x)&=1+11x+44x^2+78x^3+60x^4+16x^5+x^6.
\end{aligned}
$$
In each case it suffices to exclude $A_L=y^2$ and $A_L=7y^2$ for $y\in\mathbb Z$. Indeed a prime of $A_L$ not dividing $L$ has exact order $L$ for the root ratio in the residue field. Its valuation in $U_L$ is therefore unchanged. For $\ell\mid L$ the order would be $L/\ell^{v_\ell(L)}$, which at 2 or 3 is too large to divide $\ell\pm1$ or be one.

**Formal scope.** The Lean theorem [Paired.families](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/Base.lean) proves the first family from exactly the two hypotheses that the absolute values of these respective homogeneous polynomials are never squares or seven times squares for these parameters. It uses explicit Bézout identities to separate the earlier terms. The positivity below identifies these hypotheses with the two exclusions just stated. The proof of those exclusions is outside Lean.

For clarity, the general lifting lemma works without any assumptions on cyclotomic factors. If $N=Lw$ with every prime of $w$ dividing $L$, use the sampled recurrence with coefficients $V_w=\alpha^w+\beta^w$ and $-(-C)^w$. These again satisfy the hypotheses. Its discriminant equals $\Delta U_w^2$. Consequently a primitive prime of the sampled term at $L$ does not divide $U_w$. From $U_{wj}=U_w U'_j$ it keeps its full multiplicity. Its first index in the original sequence divides $N$ by the recurrence addition formula. If that index were smaller it would divide $N/p=w(L/p)$ for some prime $p\mid L$. This contradicts primitivity at $L$. See [Transfer.lean](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/FirstPrimes/Transfer.lean).

# 3. Four possibilities and two different triples

Put $\zeta=\exp(2\pi i/21)$, $u=\zeta+\zeta^{-1}$, $K=\mathbb Q(u)$,
$$
 I=(1,2,4,5,8,10),\qquad
 \theta_i=(2+\delta(\zeta^i+\zeta^{-i}))^{-1},
 \qquad\delta=1\ (21),\quad -1\ (42).
$$
The product of the denominators is one since $\Phi_{21}(1)=\Phi_{21}(-1)=1$. The six factors $C+P^2\theta_i$ are integral and totally positive since each conjugate of $\theta_i$ exceeds $1/4$. Their product is $A_L$. Away from 3 and 7 the roots of unity keep order 21, so the $\theta_i$ stay distinct. A prime dividing $P$ cannot divide a factor. Therefore the factors have disjoint support away from 3 and 7. At 3 none vanishes, by §2. Thus under either square hypothesis every valuation of every factor away from 7 is even.

The polynomial of $u$ is $Y^6-Y^5-6Y^4+6Y^3+8Y^2-8Y+1$. Put
$$
 v=-2u^5-2u^4+10u^3+8u^2-12u-3,\qquad
 B=2-u,\qquad A=(7+v)/2 .
$$
Here $v^2=21$. The field has a power basis, discriminant $453789$, class number one and unit signature dimension five. The totally positive unit classes are $1,B$. The prime above 7 is unique, and $A$ is totally positive with norm $7^3$. Thus $A$ has valuation three there and zero elsewhere. By taking a generator for a square ideal and removing its square, the only possible classes of the first factor are
$$
                      1,\quad B,\quad A,\quad AB .
$$
Dividing by $P^2$ preserves classes. Label these possibilities 1, 2, 3, 4 in order. The field and unit assertions are certified by the accompanying PARI/GP script.

**Discard class 3.** Modulo 5 the polynomial of $u$ splits into $Y^3+4Y+2$ and $Y^3+4Y^2+3$, both irreducible. The residues of $v$ are $1,-1$ respectively. For $x$ integral at 5 take the two cubic norms of $A(x+\theta_1)$ modulo 5.

| $L$ | $x=0$ | 1 | 2 | 3 | 4 | norms of $A$ |
|---|---|---|---|---|---|---|
| 21 | 1,3 | 2,4 | 4,3 | 1,2 | 2,3 | 4,2 |
| 42 | 3,1 | 3,1 | 3,4 | 2,2 | 4,2 | 4,2 |

At least one norm is nonsquare in each column. A pole of odd valuation precludes a square. At a pole of even valuation, clearing by a square gives the last column times a common nonzero scalar. The characters are opposite. See the [hand calculation](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/quartic/frontier.md). This rules out class 3 at both levels.

**Conjugate the remaining classes.** The element $B$ is fixed modulo squares. Conjugation by $i=1,4,5$ fixes $v$, while $i=2,8,10$ negates it. The conjugate of $A$ in the latter case is $7/A$ and $7/B$ is a square in $K$. Thus in class 4 the classes of $x+\theta_i$, in order $I$, are
$$
                    AB,\quad A,\quad AB,\quad AB,\quad A,\quad A .
$$
In cases 1 and 2 all six are respectively 1 and $B$.

**The product trick.** Let $(a,b,d)$ be the three $\theta$ values indexed by the triple in the next table. Choose $T$ in the product class of $x+a,x+b,x+d$. Then $T^3(x+a)(x+b)(x+d)$ is a square in $K$. This gives the point
$$
 X=T(x+a),\qquad Y^2=X(X-r)(X-t),\quad r=T(a-b),\quad t=T(a-d).
$$
In class 4 at 42 we must screen residues with **different** twists on individual factors, despite using the one coefficient $T=A$ on the curve.

# 4. Verifiable bounds and uniqueness

The fields and models use exactly the two-descent of [1, §4]. All six curves have full two-torsion, and only the primes above 7 and 2 are needed. Both primes are unique. The table gives the dimensions before subtracting two for torsion.

| $L$ | class | triple | $T$ | initial | real | at 7 | at 2 | rank bound |
|---:|---:|---|---|---:|---:|---:|---:|---:|
| 21 | 1 | 1,2,4 | 1 | 16 | 10 | 8 | 3 | 1 |
| 21 | 2 | 1,2,4 | $B$ | 16 | 10 | 8 | 3 | 1 |
| 21 | 4 | 1,4,5 | $AB$ | 16 | 10 | 8 | 2 | 0 |
| 42 | 1 | 1,2,4 | 1 | 16 | 10 | 8 | 3 | 1 |
| 42 | 2 | 1,2,4 | $B$ | 16 | 10 | 8 | 4 | 2 |
| 42 | 4 | 1,2,4 | $A$ | 16 | 10 | 8 | 3 | 1 |

For class 4 at 21 the good reductions above 5 have orders 108 and 140, with gcd four. Good reduction above 13 has order 188, excluding 5-primary torsion as well. Only the four points of order dividing two remain, none with a permissible finite coordinate.

For the other rows apply the following procedure of [1, §5]. The prime $p$ is inert and good. For a point reducing after multiplication by $M$ to infinity, use the vector $(-X/Y)(MG)/p\bmod p$ in the residue field. The displayed points in the checker give as many independent vectors as the rank bound. Their span $W$ contains every normalized leading logarithm direction of a global point reducing to infinity, by clearing denominators of a linear combination and reducing at its first nonzero digit. This step needs no generator or saturation assertion.

A pole would require $Tw^2$ scalar for a nonzero $w\in W$. None exists. At integral $x$ retain the required square classes for all six factors. For each possible ordinate the next-digit direction is $MT/(2Y)$. Test whether the affine line of possible vectors meets $W$. In every surviving disk the direction is outside $W$. Two distinct rational coordinates in that disk would yield a forbidden leading direction at the first digit where they differed. This proves uniqueness to all orders.

| $L$ | class | $p$ | $M$ | disks | survivors | actual coordinates |
|---:|---:|---:|---:|---:|---:|---|
| 21 | 1 | 11 | 1773620 | 16 | 2 | $0$ |
| 21 | 2 | 11 | 1773620 | 16 | 2 | $-1/4$ |
| 42 | 1 | 19 | 47050704 | 22 | 0 | none |
| 42 | 2 | 19 | 47050704 | 22 | 4 | $0,-1/4$ |
| 42 | 4 | 11 | 1771904 | 6 | 0 | none |

For example the two independent directions in class 2 at 42 are $(15,0,7,5,13,12)$ and $(15,9,11,15,11,7)$ modulo 19 in ascending powers of $u$. All surviving coordinates violate $C\ne0$ or $\Delta>0$. This completes the first proposed assertion.

# 5. Enlarging the prime list

For $q=17,19$ use the real subfield of the $q$th cyclotomic field and $u=\zeta_q+\zeta_q^{-1}$. The steps of [2] extend as follows. Work at $L=q,2q$ and use $\delta=1,-1$ respectively in the definition of $\theta_i$, with $1\le i\le g=(q-1)/2$. The product of the denominators is respectively 1 or $q$. The prime 2 cannot occur since the order would exceed three. Under failure, valuations of $A_L$ away from $q$ are even. Therefore each $C+P^2\theta_i$ has even valuations away from $q$ by disjoint support.

The fields have power bases, discriminants $q^{g-1}$, class number one and full unit signatures. At the unique prime over $q$ all conjugate factors have the same valuation, possibly negative. The totally positive $\pi=2-u$ has norm $q$. Choose $T=1,\pi$ (twist 0 or 1) to make all valuations even. A totally positive unit is a square, so all $T(x+\theta_i)$ are squares. Use the triple $1,2,k$. The descent includes all primes above 2 and, except in the last twist at $2q$, the prime above $q$.

| $L$ | twist | $k$ | bound | $p$ | $M$ | disks | left | $x$ values |
|---:|----:|---:|----:|---:|-------:|---:|----:|--------|
| 17 | 0 | 3 | 2 | 5 | 390148 | 8 | 2 | $0$ |
| 17 | 1 | 5 | 1 | 5 | 390064 | 2 | 2 | $-1/4$ |
| 34 | 0 | 7 | 1 | 5 | 391044 | 0 | 0 | none |
| 34 | 1 | 3 | 1 | 5 | 389728 | 10 | 4 | $0,-1/4$ |
| 19 | 0 | 3 | 1 | 3 | 19616 | 4 | 2 | $0$ |
| 19 | 1 | 6 | 1 | 3 | 19772 | 4 | 2 | $-1/4$ |
| 38 | 0 | 3 | 1 | 3 | 19856 | 6 | 0 | none |
| 38 | 1 | 3 | 1 | 3 | 19856 | 6 | 4 | $0,-1/4$ |

The same pole, disk and uniqueness tests apply. This proves the second proposed assertion by §2. The general-prime challenge is to control the unit signatures, ideal classes, ranks and choice of independent points uniformly. The table alone implies no such pattern for other primes.

# Reproduction and sources

The folder [on GitHub](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/quartic) includes the explicit local abscissas in **descent.gp**, the global points and residue tests in **paired.py** and **primepower.py**, and a second multiplication algorithm in **replay.py**. The tests share input data and ring operations. No numerical cutoff on rational coordinates is used.

1. I. Doxsee, *Primitive divisors of odd multiplicity at Lucas indices of totient eight and their multiples*, working draft in the same folder, §§2, 4–5.
2. I. Doxsee, *Primitive divisors of odd multiplicity at Lucas indices of the form $2^a q^b$ for $q=11,13$*, addendum in the same folder.
3. I. Doxsee, *Odd multiplicity after doubling the index*, [companion draft](https://github.com/iandoxsee/polygon-tilings/tree/main/working-notes/nine).
4. A. Granville, *Primitive prime factors in second-order linear recurrence sequences*, [§7](https://arxiv.org/abs/1212.6306).
5. N. Bruin, *Chabauty methods using elliptic curves*, J. reine angew. Math. **562** (2003), 27–49.

This is an internally checked proposal awaiting independent review. No priority claim is made. Astra 6.3 was used extensively in the project. ChatGPT and Codex assisted with the extensions, proofs, programs, checks, Lean formalization and exposition.
