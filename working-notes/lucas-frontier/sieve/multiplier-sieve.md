# One small exceptional set for entire families of returning indices

**Proof draft for independent review.** The [neighbor obstruction](neighbor-compression.md#3-why-searching-all-auxiliary-primes-still-cannot-suffice) leaves a positive proportion of candidate primes even at fixed first index. For small enough $|P|/\sqrt Q$ we can use the angle as well. A failure would make an unusually long list of small integers have identical quadratic character. Products amplify this list enough to apply the quadratic large sieve.

Write $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. Assume coprime nonzero integer coefficients with $P^2<4Q$ and nontorsion root ratio. Let $q$ be a prime outside $Q(P^2-4Q)$ first dividing at $H$, and suppose the odd part $h$ of $H$ is at least five.

**Statement.** Fix $0<\eta<1$. Take any $B=B(X)\ge5$ with
$$
                 B=o(\log X/\log\log X).
$$
There is a set of at most $X^{o(1)}$ exceptional primes in $[X,2X]$ outside which the following holds simultaneously for **every** admissible sequence and first index satisfying
$$
               H\le B,\qquad |P|\le q^{(1-\eta)/\varphi(H)} .
$$
At every $Hq^b$, $b\ge1$, a prime outside the discriminant first divides there to odd order. Here $X^{o(1)}$ means a bound $O_\epsilon(X^\epsilon)$ for every fixed $\epsilon>0$, with the other parameters held as specified.

**More generally** assume $\log B+\log\log X=o(L)$, $L=L(X)\le\log X$ positive. Replace the displayed coefficient bound by $|P|/\sqrt Q\le e^{-L}$, retaining $H\le B$. Then the same conclusion holds, including when $B$ grows faster than any power of $\log X$ if $L$ allows it.

For fixed $H$ with odd part at least five, the first conclusion therefore reaches almost every prime in the positive-density sets of the neighbor obstruction. Those primes can all be realized with $P=1$ and varying $Q$. These bounds concern **varying sequences**. For fixed $P,Q$ the first formulation eventually has no candidates in its short range of $H$, by the same height estimate used below. They neither show finiteness of the exceptional primes nor settle Granville's question.

![Many small primes in one class produce almost X distinct squarefree products.](multiplier-sieve.svg)

## 1. An angular comparison for all powers of two

Write $H=2^c h$, $D=hq^b$, $t=1$ if $c=0$ and $t=2^{c-1}$ otherwise. Set $\delta=\pi^{-1}\arcsin(|P|/(2\sqrt Q))$. Take $t\delta$ small. At conductor $D$ the [folded angle](power-centers.md#1-one-normalization-for-all-coefficients) is $1/2-t\delta$ if $c=0$ or $c\ge2$, and $t\delta$ if $c=1$.

Use integers $3\le s<q-2$ with $s t\delta<1/6$. Under failure their Legendre symbols modulo $q$ must all agree within the following prescribed set.

* For $c=0$ or $c\ge2$, take even $s\equiv1\bmod h$. This is precisely the [half comparison](two-multipliers.md). When $c\ge2$ the normalization is automatically available since $t$ is even. The same old valuation is one at $C_{Hq^b}$ and is visible at conductor $D$ by the norm identity.
* For $c=1$, take odd $s\equiv2\bmod h$. Use the [zero comparison](power-centers.md#3-a-first-gap), here with $K=\lfloor Dt\delta\rfloor$. For clarity the two mixed counts test the images of the unit prefix through $K$ under $s$ and $s/2$. The contributions of the prefix itself are identical since $(s+2)K<D$, and those of a nonzero reference at a third or a sixth are fixed. Indeed $s$ sends all entries below the sixth, while $s/2$ sends even entries there and odd entries beyond the third by modular division. Thus the sum is constant. The first multiplier lies in a fixed class outside $\pm1\bmod h$ since $h\ge5$, while the second lies in the identity class. By inertia its varying bit is the character of $s/2$, which proves the assertion.

In the second case if $Q\equiv2\bmod4$, keep $Z_0=P^2-2Q+Q\xi$ without a denominator. As in [the dyadic proof](two-multipliers.md#why-twice-odd-coefficients-work-too), the extra bit in comparing two multipliers $v$ in one class is the difference of the values
$$
                         c_D(1-v)+c_D(1+v)
$$
modulo two. These are fixed separately for $v=s$ and $v=s/2$. Indeed the $h$ components are fixed and the $q^b$ components are $\mu(q^b)$ since neither multiplier is $\pm1\bmod q$. This gives exactly the same conclusion for all coefficient parities.

## 2. No theorem on primes in growing progressions is required

Put
$$
 k=\lceil 2\log X/L\rceil,\quad Y=X^{1/k},
                 \qquad e^{L/3}\le Y\le e^{L/2}.
$$
For each $H\le B$, some reduced class modulo $h$ contains $N\gg Y/(\varphi(h)\log Y)$ odd primes $r\le Y$, by the ordinary prime number theorem and pigeonholing after removing divisors of $2h$. Choose a single integer $1\le a\le2h$ so that $s=ar$ has the required parity and residue on this class. This uses only that $h$ is odd. Also $s<q-2$ and $st\delta\le 2B Y e^{-L}=o(1)$ uniformly since $ht\le H$ and $\delta\le |P|/\sqrt Q$.

If any such sequence fails at any exponent, all these primes $r$ have the same character modulo $q$ since $a$ is common. The set $\mathcal A_H$ of products of $k$ distinct selected primes consists of odd squarefree integers through $X$, also with constant character. It depends on $X,H,B,L$, independently of $q,P,Q,b$. Unique factorization gives
$$
 |\mathcal A_H|=\binom Nk\ge (N/k)^k\ge X^{1-o(1)}
$$
uniformly since $k(\log B+\log\log X)=o(\log X)$.

Apply D. R. Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. **72** (1995), 235–275, [Theorem 1, p. 237](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=3), the quadratic large sieve (halve the exponent parameter). With both sums restricted to positive odd squarefree integers and $(a/m)$ the Jacobi symbol, it gives
$$
 \sum_{m\le 2X}^{*}
     \left|\sum_{a\in\mathcal A_H}(a/m)\right|^2
       \ll_\epsilon X^{1+\epsilon}|\mathcal A_H|.
$$
Each exceptional prime for this $H$ contributes $|\mathcal A_H|^2$, since the selected prime factors are smaller than $X$. Division and summation over at most $B=X^{o(1)}$ choices of $H$ prove the general assertion.

## 3. Removing the angular parameter

Since $q$ first appears at $H$, it divides the nonzero homogeneous factor $\Phi_H(\alpha,\beta)$ by cyclotomic factorization. Each factor in its complex product has magnitude at most $2\sqrt Q$. Consequently
$$
      q\le (2\sqrt Q)^{\varphi(H)},\qquad
      |P|/\sqrt Q\le2q^{-\eta/\varphi(H)}
$$
under the first coefficient bound. Take $L=\eta\log X/(2B)$. This meets the required growth conditions and proves the first statement.

The [finite audit](audit_multiplier_sieve.py) checks the common multipliers, character amplification and angular count identities. The estimates and the reciprocity steps remain paper arguments. No literature priority or Lean verification of this theorem is claimed. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.
