# A weaker height estimate suffices from index 607

[Program](tail-cost.py) · [Log](tail-cost.txt) · [Direct recurrence audit](tail-cost-cross.py) · [Audit log](tail-cost-cross.txt) · [Definitions and first reduction](explicit-cost.md)

**Conditional result.** For all admissible coprime pairs and every $n\ge607$ the odd-multiplicity rule follows from inequality (1) in [the first reduction](explicit-cost.md) with **$C=256$** and the splits below. The inequality is only needed for these Lucas triples and one primitive root per split. No numerical bound on the constant follows from the upstream theorem. This tail argument stands separately from the repository's earlier computer-assisted work through 606.

Use $n=mk$, $F=\mathbb Q(\zeta_m)$, $E=F(\alpha)$, $x=g^k/\zeta_m$ and $h=h(g)$. We ask for
$$
 kh\le \frac{24}{23}\left(R_E(x)+T(E/F)\right)
        +256 [F:\mathbb Q]^{1/8}(1+\delta_F).
$$
For $n<10^6$ choose $m=\gcd(n,2)$, so the base cost is one. Starting at $10^6$ use the reciprocal-sum split of the first reduction. This switch prevents any need for a large degree estimate in the numerical range.

## Eliminating large indices

For $n\ge10^6$, (2) gives $k>10^5$. Apply the first inequality of (4), with $M=3k^{1/12}$. At $k=10^5$ one has $M<9$, $1+\log M<4$, $M^{1/8}<3/2$, $\log(8kM)<16$. Thus the right hand side is below $2961$ while $k/27>3703$. The ratio of the right hand side to $k$ is decreasing from there, by differentiation. This excludes failure for the entire range under the stated hypothesis.

## Counting old contacts once

Suppose $607\le n<10^6$. Let $L$ be the odd primes dividing $k$ and put $t=|L|$. Consider the polynomial
$$
 D(X)=\frac{X^k-\zeta_m}{\Phi_n(X)}
 =\prod_{\substack{v\mid\prod_{p\in L}p\\v>1}}
 (X^{k/v}-\zeta_m)^{-\mu(v)}.
$$
For $m=2$ all $v$ in this product are odd. The identity follows by grouping the roots by their exact orders, or by Möbius inversion. If $L$ is empty the quotient is 1. Its degree is $k-\varphi(n)$.

At a contact outside $mQ$ the reduced order divides $n$. If smaller, it must divide $n/p$ for some $p\in L$ with $g^{k/p}=\zeta_m$ in the residue field. Indeed for $m=2$ the full two-part of the order is forced by $g^k=-1$ in odd characteristic. Each $X^{k/p}-\zeta_m$ divides $D$ over the integers, so the homogenized value $D(\alpha,\beta)$ covers all such old contacts. A simple contact of exact order $n$ would give the required prime by the [local proof](granville-proof.md). Bad characteristics where the order could not be $n$ are thus accounted for as well.

Write $J=\max_{|z|\le1}|D(z)|$. Reversal has the same supremum by the maximum modulus principle. At each embedding the homogenized value has modulus at most $J\exp((k-\varphi(n))h)$. It is a nonzero algebraic integer by nontorsion. The normalized weight of all its prime ideal factors is at most $(k-\varphi(n))h+\log J$. Repeating the multiplicity count for (3), we obtain under failure
$$
  \left(\varphi(n)-\frac{k}{12}-6\right)h
  \le\frac{23}{12} C+3\log 2+\log m+\log J.  \tag{5}
$$
The old bound (3) still holds with the actual sum of reciprocals, even when it exceeds $4/5$. We use whichever bound is stronger where its left coefficient is positive.

For $k\ge12000$, there are at most six distinct odd primes in $k<10^6$. The first six give $\varphi(n)/k\ge6144/17017>0.36$. In the product above, for $t\ge1$ there are $2^{t-1}$ numerator factors, and one fewer denominator factors. On $|z|=k/(k+1)$ each numerator factor is at most 2 and each denominator factor is at least $1/(k+1)$. Passing to radius one by applying the maximum modulus principle to the reversed polynomial costs at most $(1+1/k)^k\le e$. Thus $\log J\le1+32\log(4k)<513$, also true for $t=0$. The left side of (5) exceeds $0.275k/3\ge1100$, while the right side is below 1008. This excludes the range under the same height hypothesis.

## Finite computation

For the remaining $k<12000$, the script uses (3) first. Where needed, it computes the coefficients of $D$ exactly by multiplying and dividing power series with constant coefficient one, truncating at its known degree. The code uses the minus version also for even indices. Writing $k=2^a b$ with $b$ odd and $Y=X^{2^a}$, each exponent $b/v$ is odd. Substituting $-Y$ for $Y$ therefore switches the versions up to a global sign and preserves the coefficient norm. It bounds $\log J$ by $\lceil\log_2\|D\|_1\rceil\log 2$, with $\|D\|_1$ the sum of absolute coefficients. All enclosures use rational arithmetic. A height cap $H$ gives a rational upper bound $U$ for $e^H$. For $P>0$, every admissible pair in the region satisfies $P\le2U$, $|Q|\le e^{2H}$, and $U^2-PU+Q\ge0$ by considering the two real roots or the complex conjugate pair. The checks include a little extra space from rounding. Changing the sign of $P$ preserves absolute values of the terms.

For the larger regions the first program uses the [product test](single-twist.md) modulo auxiliary primes $\ell\equiv1\pmod4$. It tests both the square and possible twisted square, ignoring vanishing samples. For $\ell\nmid P$ the table uses $Q/P^2$ and first coefficient 1. Indeed $U_j(P,Q)=P^{j-1}U_j(1,Q/P^2)$ and the sum of $j-1$ over the product is even. If $n$ is odd every summand is even. For even $n$ the number of even indices in the product is even, since either $4\mid n$ or there is an odd prime dividing $n$. Absolute values introduce no sign cost modulo these primes. Any survivor goes to the [exact LCM test](exception-audit.md) with the index primes removed.

This gives 1,277,811 positive-$P$ triples in 2,545 index-specific regions. The local checks exclude 1,213,502 and exact recurrence tests exclude the other 64,309. These are unconditional computations. The inference that every possible failure is included depends on the height bound above.

The second program uses the same regions, a different doubling recurrence and no modular filters. It repeatedly strips all primes shared with the discriminant or with $U_{n/p}$ for $p\mid n$, then checks the residual by integer square root. Every earlier prime still present at $n$ occurs in at least one such term by the rank law.

Run both with Python 3.10 or later and assertions enabled.

~~~sh
python3 tail-cost.py
python3 tail-cost-cross.py
~~~
