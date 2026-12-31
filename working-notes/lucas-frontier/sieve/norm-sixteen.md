# A norm obstruction when exactly four factors of two divide Q

**Proved in Lean. Independent review pending.** [Signed statement](CheckNorm.lean) · [Four cases](NormSixteen.lean) · [Rebuild](verify_norm.sh) · [Transcript](norm-lean.txt)

The [signed cutoffs](signed-cutoffs.md) use a parity test after division by two. If a factor is $w+4T$, that test can lose all dependence on $T$. Here we take the product of the conjugates first. Modulo eight the linear term survives whenever the trace of $T$ is odd. This gives a pointwise result for both signs and allows nonsquare coefficients.

## Statement

Take coprime integers $P,Q$ with $\Delta=P^2-4Q>0$ and $Q=\pm16q$ for a positive odd integer $q$. Write

$$
U_0=0,\qquad U_1=1,\qquad U_{j+2}=PU_{j+1}-QU_j.
$$

For a positive integer $a$ let $s(a)$ be the product of the primes with **odd** exponent in $a$, so $a/s(a)$ is a square. Let $m>3$ be odd and squarefree, with $4\mid\varphi(m)$. Assume

* $s(q)\mid m$ for either sign,
* $s(\Delta)\mid m$ as well when $Q<0$.

Choose the index from the table.

| Coefficient | $q\equiv1\pmod4$ | $q\equiv3\pmod4$ |
|---|---|---|
| $Q=16q$ | $n=m$ | $n=2m$ |
| $Q=-16q$ | $n=2m$ | $n=m$ |

**Theorem.** There is a prime $\ell\nmid\Delta$ with $v_\ell(|U_n|)$ odd and $\ell\mid U_j$ exactly when $n\mid j$ for $j\ge0$.

Take $P=47$ and $q=3$. For $Q=48$ the discriminant is $2017$. For $Q=-48$ it is $2401=49^2$. Every odd squarefree multiple $m>3$ of 3 works, since it has at least two odd prime factors. The claim covers index $2m$ for the first sequence and index $m$ for the second. Taking $m=15$ gives 30 and 15. The [example_both theorem](CheckNorm.lean) proves this for every such $m$. More generally, for any fixed eligible coefficients the product of the required distinct odd primes can be multiplied by arbitrarily many other distinct odd primes. With at least two odd primes the totient condition is automatic. This gives infinitely many indices, with no guarantee about consecutive indices.

![The norm keeps a linear term modulo eight for both signs of Q.](norm-sixteen.svg)

## 1. Which field contains the two factors?

We can take $P>0$ by $U_j(-P,Q)=(-1)^{j-1}U_j(P,Q)$ for $j\ge1$. Put $\zeta=\exp(2\pi i/m)$, $L=\mathbb Q(\zeta)$ and $K=\mathbb Q(\zeta+\zeta^{-1})$. The real field $K$ has degree $r=\varphi(m)/2$. Its embeddings use one representative from each pair of units $a,-a$ modulo $m$.

We need one elementary fact about radicals. For positive odd $b$ with $s(b)\mid m$, the square root of $(-1)^{(b-1)/2}b$ belongs to $L$ and is congruent to 1 modulo $2\mathcal O_L$. Indeed, for each prime $p\mid s(b)$ take $\zeta_p=\zeta^{m/p}$ and the quadratic Gauss sum

$$
g_p=\sum_{a=1}^{p-1}\left(\frac ap\right)\zeta_p^a.
$$

Conjugation gives $\bar g_p=(-1)^{(p-1)/2}g_p$. In $g_p\bar g_p$ group the pairs of nonzero residues by their ratio $t$. The inner sum of $\zeta_p^{(t-1)a}$ is $p-1$ for $t=1$ and $-1$ otherwise. The quadratic character sums to zero, so $g_p\bar g_p=p$. Modulo two the character signs disappear and $g_p\equiv-1\equiv1$. Multiply the sums and the odd integer $\sqrt{b/s(b)}$. The signs multiply as asserted since odd squares are 1 modulo four. Either choice of square root has the same reduction.

Use $Z=\zeta$ when $n=m$ and $Z=i\zeta$ when $n=2m$. Then $x=Z^2$ has exact order $n$ and belongs to $L$ in both cases. Put $\xi=x+x^{-1}$. Define $w,T$ by

$$
\begin{array}{c|c|c}
 & w & T\\ \hline
 Q>0 & P & \sqrt q\,(Z+Z^{-1})\\
 Q<0 & \sqrt\Delta & \sqrt{-q}\,(Z-Z^{-1}).
\end{array}
$$

Although $Z$ may be outside $L$, the chosen index makes $T$ a real algebraic integer in $L$. For $Z=i\zeta$ the sum becomes $i(\zeta-\zeta^{-1})$ and the difference becomes $i(\zeta+\zeta^{-1})$. Thus in all four cases $T$ is, up to sign, either $\sqrt q\,(\zeta+\zeta^{-1})$ for $q\equiv1\pmod4$ or $\sqrt{-q}\,(\zeta-\zeta^{-1})$ for $q\equiv3\pmod4$. The radical fact applies to these choices. Also $P$ is odd and $\Delta\equiv1\pmod8$, so $w\in\mathcal O_K$ for the indicated supports. We obtain

$$
w\equiv1,\qquad T\equiv\zeta+\zeta^{-1}\pmod{2\mathcal O_L}.
$$

## 2. Why failure forces the norm to be a square up to sign

Put $A_\pm=w\pm4T$. Direct multiplication gives

$$
A_+A_-=B=P^2-Q(2+\xi).
$$

In particular, for $Q<0$ this uses $\Delta+16q(\xi-2)=P^2+16q(2+\xi)$. Let $C_n$ be the final cyclotomic factor defined by $U_j=\prod_{d\mid j,\ d>1}C_d$ for $j>0$. For the two roots $\alpha,\beta$ of $X^2-PX+Q$, the factorization of $\alpha^j-\beta^j$ gives $C_n=\prod_y(\alpha-\beta y)$ over the primitive $n$th roots $y$. Pairing $y$ with its inverse gives $P^2-Q(2+y+y^{-1})$. Since $m$ is odd, the conjugates of $x=\zeta^2$ or $-\zeta^2$ exhaust the primitive $n$th roots. Hence

$$
C_n=N_{K/\mathbb Q}(B)=N_{K/\mathbb Q}(A_+)\,N_{K/\mathbb Q}(A_-).
$$

Suppose the claimed prime is absent. The [square criterion](square-criterion.md), specifically the two failure implications in [SampleComplete](SampleComplete.lean), shows that $|C_n|$ is a square and that $\gcd(C_n,n)=1$. Its hypotheses hold since $4\mid Q$, $P\ne0$, $P^2>4Q$, $\gcd(P,Q)=1$ and $n>3$. Also $\gcd(C_n,2Q)=1$ since $C_n\mid U_n$ and $U_n\equiv P^{n-1}\pmod Q$.

We check **coprimality of the two rational norms**. Suppose a prime $p$ divides both and choose a prime ideal of $\mathcal O_L$ above $p$. The norm products give embeddings $\sigma,\tau$ of $K$ with $\sigma(A_+)$ and $\tau(A_-)$ both zero modulo this ideal. Thus $\sigma(B)$ and $\tau(B)$ vanish, forcing $\sigma(\xi)=\tau(\xi)$ in the residue field since $p\nmid Q$.

Reduction preserves distinct $n$th roots because $p\nmid n$ and the polynomial $X^n-1$ has no repeated roots in characteristic $p$. Two nonzero elements with equal sums with their inverses are equal or inverse, by their common quadratic equation. Therefore the two embeddings use the same inverse pair, so $\sigma=\tau$ on $K$. Subtraction now gives $\sigma(T)=0$ in the residue field, since $p$ is odd. Yet

$$
T^2=q(2+\xi)\quad(Q>0),\qquad
T^2=-q(\xi-2)\quad(Q<0).
$$

As $p\nmid q$, the corresponding primitive root reduces to $-1$ or $1$, contradicting preservation of order $n>3$. This proves coprimality. The square absolute product consequently forces $|N_{K/\mathbb Q}(A_+)|$ to be a square.

## 3. The surviving bit

Expand the norm modulo $8\mathcal O_L$. All products with two or more factors of $4T$ vanish. In the linear term the remaining conjugates of $w$ are 1 modulo two, giving

$$
N_{K/\mathbb Q}(A_+)\equiv N_{K/\mathbb Q}(w)+4\operatorname{Tr}_{K/\mathbb Q}(T)\pmod8.
$$

This is an integer congruence since a rational algebraic integer is an integer. The trace modulo two is

$$
\sum_{a\bmod m,\ (a,m)=1}\zeta^a=\mu(m)\equiv1\pmod2.
$$

Indeed each inverse pair contributes both powers. The displayed identity follows by Möbius inversion from the sum of all $d$th roots for $d\mid m$. The last step uses squarefreeness.

The degree $r$ is even. For positive $Q$ we have $N(w)=P^r\equiv1\pmod8$. For negative $Q$ we have $N(w)^2=\Delta^r$, hence $N(w)=\pm\Delta^{r/2}\equiv\pm1\pmod8$. It follows that $N(A_+)$ is 3 or 5 modulo eight. An odd integer whose absolute value is a square is 1 or 7 modulo eight. This contradiction proves the claim.

## 4. How to audit the formalization

The [public statement](CheckNorm.lean) uses a **signed** integer $q'=Q/16$, so the two rows above become one rule. Use $m$ if $q'\equiv1\bmod4$ and $2m$ otherwise. An equation $|q'|=D u^2$ with $D\mid m$ and $u$ odd identifies $D=s(|q'|)$ since $m$ is squarefree. The extra negative-coefficient hypothesis has the same form for $\Delta$.

The proof in Lean obtains the square norm in §2 through integral pairings. A selected factor has a coprime complement making a square in the real order, by [the original split](SplitFixed.lean), [negative split](NegFactor.lean) or [even index version](NormEven.lean). If $A$ is the selected factor and $A B=y^2$, compare the order and the ideal $(A,y)$ with the [divided pairing](four-families.md). Their Gram determinants are units. Diagonalization over the real embeddings shows that their ratio times $N(A)$ equals the squared index of the ideal. Thus $N(A)$ is a square up to sign, with no positivity assumption on the individual conjugates. See [NormSquare](NormSquare.lean).

The remaining ingredients are the [signed radical](NormRoot.lean), [primitive sum](NormTrace.lean), [modulo-eight expansion](NormDigit.lean) and [comparison inside the cyclotomic order](NormLink.lean). The [four applications](NormSixteen.lean) include the two cases with the root $-\zeta^2$ of order $2m$. The [example](CheckNorm.lean) also checks the totient condition directly.

From the repository root, run

~~~sh
bash working-notes/lucas-frontier/sieve/verify_norm.sh
python3 working-notes/lucas-frontier/sieve/audit_norm_sixteen.py
~~~

The default script builds the [signed proof](signed-lean.txt) first. The [norm transcript](norm-lean.txt) uses those dependencies prebuilt, compiles the twelve additional modules in a fresh directory and replays the combined declarations. The separate [integer test](audit_norm_sixteen.py) passed 10,136 cases, including 134 additional negative cases through index 29,407. It also checks the counterexample $P=11,Q=16,m=5$, where index 5 passes but index 10 fails. The index choice matters.

## Scope and sources

The support conditions place the radicals in the same cyclotomic field as the blocks. Extending the field by a quadratic radical can double the trace and lose its parity. For example, if $Q>0$ and adjoining $T$ doubles the field degree, the relative norm of $P+4T$ is the whole block $B$. Its linear term disappears. For nonsquarefree $m$ the primitive-root sum vanishes. For odd $r$ the constant norm need not be 1 or 7 modulo eight. The argument does not give a consecutive cutoff for arbitrary $16\mid Q$.

For the cyclotomic Galois action and maximal real subfield see L. C. Washington, *Introduction to Cyclotomic Fields*, second edition, Springer, 1997, Chapters 1–2. The signed Gauss sum construction in [NormRoot](NormRoot.lean) uses [LatticeGauss](LatticeGauss.lean) and proves the two radical cases directly in the order of odd conductor. The [paired product](SplitProduct.lean) and [return-prime reduction](SampleComplete.lean) are formalized ingredients. No claim of priority is made. For the broader first-prime question see [Granville, §7](https://arxiv.org/abs/1212.6306).

Ian Doxsee used Astra 6.3 extensively for the investigation, proof development, Lean formalization and exposition.
