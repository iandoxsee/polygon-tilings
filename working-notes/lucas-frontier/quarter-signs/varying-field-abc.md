# A varying-field abc route to all sufficiently large Lucas indices

[Earlier rational radical estimate](../sieve/radical-budget.md) · [Order and counting lemmas](CyclotomicOrderSieve.lean) · [Finite checks](check_cyclotomic_sieve.py) · [Log](cyclotomic-checks.txt)

**Research draft for independent review.** The implication below uses the three-term case of OpenAI's varying-field height inequality, with the precise input stated in §1. The source is the public [OpenAI mathematics collection](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185) at revision a2bbc6fd. I have inspected the statement, source declaration and definitions. This note does not certify the imported theorem or claim an end-to-end formalization. No claim of priority is made.

Take coprime nonzero integers $P,Q$, put $\Delta=P^2-4Q$, and let $\alpha,\beta$ be the roots of $X^2-PX+Q$. Require that $g=\alpha/\beta$ is not a root of unity. Write
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=P U_{j+1}-Q U_j,\qquad
 h=\log\max(|\alpha|,|\beta|).
$$
Let $S_n$ be the product of primes $\ell\nmid\Delta$ with $v_\ell(U_n)=1$ and $\ell\nmid U_j$ for $1\le j<n$.

**Proposed consequence of (A).** Uniformly over all these integer pairs, including nonreal roots,
$$
                     \log S_n=(1+o(1))\varphi(n)h
                     \qquad(n\longrightarrow\infty).
$$
In particular there is an absolute $n_0$ such that **every** $n\ge n_0$ has a primitive divisor of multiplicity one, for **every** admissible pair. This would imply the eventual statement in [Granville §7](https://arxiv.org/abs/1212.6306). No value for $n_0$ is obtained. In particular this does not establish $n_0=31$.

The earlier rational approach estimates a quantity on scale $nh$ and needs to see an individual contribution on scale $\varphi(n)h$. With many small prime divisors the latter can be a vanishing fraction of the former. Here we use one primitive root of unity at a time and remove small index primes before making the estimate.

## 1. The precise external input

For a number field $F$ of degree $f$ write $\delta_F=f^{-1}\log|\mathrm{disc}(F)|$. Use absolute logarithmic heights. Put
$$
 R_F(x)=\frac1f\sum_{\mathfrak p}
       [v_{\mathfrak p}(x)\ne0\ \text{or}\ v_{\mathfrak p}(1-x)\ne0]
                                  \log N\mathfrak p .
$$
We use just this assertion. For every fixed $\varepsilon>0$ there exists $C_\varepsilon\ge0$, independent of $F$, such that for every $x\in F\setminus\{0,1\}$,
$$
 h(x)\le(1+\varepsilon)R_F(x)
                +C_\varepsilon f(1+\delta_F).                         \tag{A}
$$

**Where the uniformity comes from.** See the [family 383 scope](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/383.md), [solution declaration](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean), [height and radical](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/ProjectiveRadical.lean), [field terms](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean), [normalized discriminant](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Vojta/Statements.lean) and [comparator specification](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/SharpHigherABC.lean). The source theorem is named `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc`.

* Use arity parameter 2, relative degree bound 1, cost exponent $u=1$ and the **same** field for $F$ and $E$. Use the tuple $(x,1-x,-1)$.
* The tuple sums to zero, has no zero coordinate, and its ratio field over $F$ has degree one. The exception polynomial equals 1 for this arity. The relative ramification charge is zero.
* The tuple height is at least $h(x)$ by retaining the first and last coordinates. Because the last coordinate is a unit, the radical is exactly $R_F(x)$. The cost is $f(1+\delta_F)$, with the constant chosen **before** the field.
* The comparator challenge is a specification. The linked solution supplies the declaration. OpenAI provides [verification instructions](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/README.md) separately. The ordinary fixed-field statement in the manuscript on abc would not justify (A) by itself.

## 2. The choice of index divisor

For sufficiently large $n$, set $y=(\log n)/20$ and
$$
            m=\prod_{p\mid n,\ p\le y}p,\qquad k=n/m,\qquad
            \mathcal L=\{p:p\mid k,\ p\nmid m\},
$$
where $p$ always denotes a rational prime. Empty products are 1. Do **not** require $(m,k)=1$. By the elementary Chebyshev bound $\sum_{p\le y}\log p\le4y\log 2$ we have $m\le n^{1/4}$, hence $k\ge n^{3/4}$. The bound follows by summing $\sum_{s<p\le2s}\log p\le\log\binom{2s}{s}\le 2s\log 2$ for powers of two up to the next dyadic endpoint. Also
$$
 \sigma_n=\sum_{p\in\mathcal L}1/p\le\frac{\log n}{y\log y}=o(1),
 \qquad
 \varphi(n)=k\varphi(m)\prod_{p\in\mathcal L}(1-1/p)
           =(1+o(1))k\varphi(m).                                    \tag{1}
$$
The remaining primes are all larger than $y$. Only this elementary bound on their reciprocal sum is needed.

## 3. Heights and field cost

Let $K=\mathbb Q(\alpha,\beta)$ and $F=K(\mu_m)$, with $f=[F:\mathbb Q]\le2m$. Both roots are algebraic integers and cannot vanish together at a finite place by coprimality of $P,Q$. The homogeneous height of $(\alpha:\beta)$ therefore has zero finite contribution. At every archimedean embedding the maximum of their moduli is the same. Thus $h(g)=h$. Also $h\ge\frac12\log2$, by the product for $|Q|\ge2$ and by the quadratic formula and nontorsion for $|Q|=1$. In particular
$$
 |Q|\le e^{2h},\qquad |\Delta|\le4e^{2h}.
$$

We have $\delta_F\le\log m+\log2+h$. Indeed the cyclotomic field has logarithmic root discriminant at most $\log m$ by the cyclotomic discriminant formula. If $K$ is contained in it this suffices. Otherwise $K$ is quadratic and linearly disjoint from it. Products of integral bases give an order in the compositum with discriminant equal in absolute value to the product of the two discriminants raised to the opposite degrees. The maximal order has no larger absolute discriminant, and $|\mathrm{disc}(K)|\le|\Delta|$. In particular all primes ramified in $F$ divide $m\Delta$.

For every primitive $m$th root $\zeta$ in $F$ apply (A) to
$$
                            x=g^k/\zeta.
$$
Nontorsion gives $x\ne0,1$ and $h(x)=kh$. The field error divided by $kh$ is
$$
 \frac{C_\varepsilon f(1+\delta_F)}{kh}
 \ll_\varepsilon \frac{m^2}{n}(1+\log n)=o(1)                     \tag{2}
$$
uniformly in the coefficients. We keep $\varepsilon$ fixed throughout the limit.

## 4. Count multiplicity one before discarding old orders

Call a finite place good if its rational prime $\ell$ does not divide $2nQ\Delta$. Give it weight $w_{\mathfrak p}=\log N\mathfrak p/f$ and use the integer valuation with value one on a uniformizer. At good places $g$ is a unit. Let
$$
 R=\sum_{\rm good,\ v(1-x)>0}w_{\mathfrak p},\quad
 M=\sum_{\rm good}v(1-x)w_{\mathfrak p},\quad
 T=\sum_{\rm good,\ v(1-x)=1}w_{\mathfrak p}.
$$
Bad places cost at most $B_n=\log|2nQ\Delta|\le\log(8n)+4h$ in the radical, since the sum of residue degrees over $\ell$ is at most $f$. Thus
$$
 R\ge\frac{kh-C_\varepsilon f(1+\delta_F)}{1+\varepsilon}-B_n.
$$
By the product formula the total weighted positive finite valuation of a nonzero $z$ is at most $h(z^{-1})=h(z)$. Hence $M\le h(1-x)\le kh+\log2$. Each nonsimple contact has valuation at least two, so $T\ge 2R-M$. This step prevents the radical estimate from counting a prime of multiplicity two as a witness.

## 5. A proper order must lose a large prime

At a good contact $g^k$ reduces to $\zeta$, of **exact** order $m$ since $\ell\nmid m$. Write $d$ for the reduced order of $g$. Then $d\mid km=n$. If $d<n$, take any prime $p\mid n/d$. We have $d\mid n/p$. If $p\mid m$ this would give $(g^k)^{m/p}=1$ after reduction, impossible. Thus $p\in\mathcal L$ and $g^{k/p}$ reduces to an $m$th root of unity whose $p$th power is $\zeta$. The power map is bijective on these roots, so for this $p$ the reduced value is prescribed **uniquely**:
$$
              g^{k/p}\equiv\zeta^{p^{-1}\bmod m}.
$$
At $m=1$ the prescribed value is simply 1. Consequently the **entire** weight of old contacts at this fixed $\zeta$ is at most
$$
 \sum_{p\in\mathcal L}h(1-g^{k/p}/\zeta^{p^{-1}\bmod m})
       \le kh\,\sigma_n+|\mathcal L|\log2.                           \tag{3}
$$
This is a union bound over $p$, with no extra factor of $m$. Each quantity being evaluated is nonzero by nontorsion. This argument also explains why repeated small primes in $k$ do not reintroduce a loss.

Let $T_\zeta$ count only the simple contacts of exact order $n$, with the same weights. Combining the estimates gives
$$
 \frac{1-\varepsilon}{1+\varepsilon}kh-
 \frac{2C_\varepsilon f(1+\delta_F)}{1+\varepsilon}
 -2B_n-(1+|\mathcal L|)\log2-kh\sigma_n
 \ \le\ T_\zeta\ \le\ kh+\log2 .                                   \tag{4}
$$
All errors here are per root. Since $|\mathcal L|\le\log_2 n$, (1) and (2) make the lower bound $(\frac{1-\varepsilon}{1+\varepsilon}-o_\varepsilon(1))kh$ uniformly.

## 6. Descend without double counting

At a good place the least positive index of divisibility of $U_j$ by $\ell$ is the reduced order of $g$, by
$$
                 U_j=\beta^j(g^j-1)/(\alpha-\beta).
$$
If that order is $n$, the reduced $g^k$ has order $m$ and matches exactly one of the primitive $\zeta$ in $F$. In
$$
                   g^n-1=\prod_{\xi^m=1}(g^k-\xi)
$$
only this factor has positive valuation. Its valuation equals $v_{\mathfrak p}(1-x)=v_\ell(U_n)$ since $\ell$ is unramified and the other factors and the Binet denominator are units. This holds at **every** place over $\ell$, although the matching root may change. Their total weight is $\log\ell$. Hence summing over $\zeta$ counts an eligible simple primitive prime once, with no extra degree or splitting factor.

Conversely for $n>3$ every prime in $S_n$ is good. Primes dividing $Q$ miss every positive term by the recurrence. At an unramified prime outside $Q\Delta$ Frobenius fixes or exchanges the roots, giving order dividing $\ell-1$ or $\ell+1$. Thus a first divisor at $n>3$ cannot be 2 or divide $n$. Here unramifiedness for the order calculation is needed only in the root field, before adjoining roots of unity. It follows that
$$
                         \log S_n=\sum_{\zeta\ {\rm primitive}\ m}T_\zeta.
$$
Divide by $\varphi(n)h$, use (1) and (4), and take $n\to\infty$ first. The uniform lower limit is at least $(1-\varepsilon)/(1+\varepsilon)$ for each fixed $\varepsilon>0$, and the upper limit is at most one. This proves the proposed implication. For positivity alone, one fixed choice such as $\varepsilon=1/4$ suffices.

## 7. What this leaves for the cutoff at 30

There is also a qualitative finiteness consequence for **all coefficients together**. For fixed $n>30$ put $s=\varphi(n)/2$ and
$$
       F_n(X)=\prod_{\{\xi,\xi^{-1}\}\ {\rm primitive}\ n}
                       (1-(2+\xi+\xi^{-1})X).
$$
This integral polynomial has degree $s\ge6$ and distinct roots. The elementary lower bound on the degree follows by checking the integers with totient at most 10. The homogeneous final factor is $P^{2s}F_n(Q/P^2)$. If no odd-multiplicity witness exists, every prime outside $n$ dividing that factor occurs to even order by cyclotomic reduction. Thus the factor is $aY^2$ with $a$ a signed squarefree divisor of $n$. Each such failure gives a rational point
$$
                F_n(X)=aZ^2,\qquad X=Q/P^2,\quad Z=Y/P^s .
$$
Each smooth projective model has genus $\lfloor(s-1)/2\rfloor\ge2$, hence finitely many rational points by Faltings. The reduced denominator of $X$ determines $|P|$, and the numerator determines $Q$. Combining with the uniform tail would therefore leave only finitely many failing triples $(P,Q,n)$ with $n>30$. This is a finiteness statement. It gives neither a list nor a proof that the list is empty. The square-class argument in this paragraph concerns **odd** multiplicity, not the stronger multiplicity-one requirement.

## 8. Why this input was selected

The other [family 383 statements](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/383.md) include an explicit rational abc estimate. The [older project analysis](../sieve/radical-budget.md) explains the extra rate needed if one works directly with a rational triple. The present route needs only a fixed error parameter for positivity, at the cost of varying the field.

The [family 385 repunit manuscript](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex) has a useful special case, with the square part due to Ljunggren as noted there. For integer roots $a,1$ with $a\ge2$ and $n=p^j$ for $p\ge7$ prime, the final factor is the length-$p$ repunit at $x=a^{p^{j-1}}$. If $p\nmid a-1$, then $p$ does not divide the repunit (reduce $x$ modulo $p$). It cannot be a square, so it has an odd-valuation prime off the index. The manuscript's general order-one-or-two conclusion alone would leave the possibility of multiplicity two. The varying-field approach avoids both this parity issue and the restriction to repunits.

## 9. Verification boundary

Run `sh verify_cyclotomic.sh` in this directory with Lean 4.24.0 and Python 3.10 or later. The local Lean file checks the proper-order deduction from the order law, the multiplicity inequality for lists of nonnegative integer weights, and a scaled budget implication. The inequality for real weights follows directly term by term as in §4. The Python audit compares the order rule with exact recurrence data using Möbius inversion on sampled terms. It does not test (A).

OpenAI's independent library at the cited revision uses Lean 4.34.1. I have not rebuilt it, run its comparator or formally connected it to this proof. The field and height estimates, local-to-rational passage, limits and finiteness deduction are mathematical arguments on paper. Both the external result and this application should receive independent review before relying on the conclusion.
