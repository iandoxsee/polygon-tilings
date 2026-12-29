# Why a missing prime would force one cutoff

The [prime case](seven.md) and the [fixed multiples](multiples.md) need the same fact. If the required prime is missing, the signs of **one** interval of real embeddings must reproduce a prescribed collection of quadratic residue symbols. We may vary the unit used to test the signs. We may not vary the interval with it.

## The comparison

Let $P,Q$ be coprime nonzero integers, $Q\equiv2\bmod4$, $\Delta=P^2-4Q<0$. Write $\alpha,\beta$ for the roots of $X^2-PX+Q$ and suppose $\alpha/\beta$ has infinite order. Put $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$. We call a prime primitive at $n$ if it divides $U_n$, divides no $U_i$ for $1\le i<n$, and does not divide $\Delta$.

The infinite-order condition makes the use of the cyclotomic factorization explicit. In this family it follows already from coprimality and $Q$ even. If $\alpha/\beta$ were a root of unity, then $2+\alpha/\beta+\beta/\alpha=P^2/Q$ would be a rational algebraic integer. This would force $Q\mid P^2$, impossible for even $Q$ and odd $P$.

Let $n=Mp$ with $M$ a positive integer and $p$ an odd prime greater than $M+1$ and $p\ge5$. Remove a single factor of two from $n$ only when $n\equiv2\bmod4$. Call the resulting integer $N=mp$. Thus $N=n$ or $2N=n$ with $N$ odd. For positive odd $r$ coprime to $N$, put

$$
 S_N(k,r)=\sum_{\substack{1\le j\le k\\(j,N)=1}}\left\lfloor\frac{rj}{N}\right\rfloor,\qquad
 (-1)^{J_N(r)}=\left(\frac{2^{(1-r)/2}(2^r-1)}{\Phi_N(2)}\right).
$$

Here $\Phi_N$ is the ordinary cyclotomic polynomial. The parentheses on the right denote a Jacobi symbol, with negative powers interpreted by modular inversion. We add sign bits modulo two.

**Lemma.** If $U_n$ has no primitive prime factor of odd multiplicity, there is an integer $0\le k<N/2$ such that, simultaneously for all these $r$,

$$
 S_N(k,r)+J_N(r)\equiv
 \begin{cases}
 e\,\lambda_p(r)&m=1,\\
 L(r)&m>1
 \end{cases}\pmod2.
$$

Here $(-1)^{\lambda_p(r)}=(r/p)$ is the Legendre symbol and $e$ is a single bit. For $m>1$, $L$ is a function of $r\bmod2m$ with $L(1)=0$. For $m=12$ it also satisfies $L(m-r)=L(r)$ and $L(r+m)=L(r)+s$ for one bit $s$.

### 1. Isolate first appearances

A divisor of $U_n$ may have appeared at a smaller index. To separate the possible new part, factor $U_n=(\alpha^n-\beta^n)/(\alpha-\beta)$ as the product over $d\mid n$, $d>1$, of $\beta^{\varphi(d)}\Phi_d(\alpha/\beta)$. Each factor is a rational integer by symmetry and integrality. None vanish by the infinite-order hypothesis.

Let $\zeta=\exp(2\pi i/N)$, $\xi=\zeta+\zeta^{-1}$, $K=\mathbb Q(\xi)$. The factor at $d=n$ is the norm from $K$ of

$$
 B=\begin{cases}
 P^2-2Q-Q\xi&n=N,\\
 P^2-2Q+Q\xi&n=2N.
 \end{cases}
$$

Indeed $(\alpha-\beta z)(\alpha-\beta z^{-1})=P^2-2Q-Q(z+z^{-1})$. Pair inverse roots, using that the negatives of primitive $N$th roots are primitive $2N$th roots when $N$ is odd. This explains the choice of $N$.

For a prime $\ell$ dividing this norm, $\ell\nmid Q$ since $U_n\equiv P^{n-1}\bmod Q$. In a residue field above $\ell$, the reduced ratio has order $d=n/\ell^{v_\ell(n)}$. For $\ell\nmid n$ this follows from separability of $X^n-1$. For $a=v_\ell(n)>0$ use $\Phi_{\ell^a d}(X)\equiv\Phi_d(X)^{\varphi(\ell^a)}\bmod\ell$. Frobenius fixes or exchanges the two roots, so $d\mid\ell-1$ or $d\mid\ell+1$. This rules out $\ell\mid M$, since then $p\mid d$ and $p>M+1$.

If $\ell\nmid n$, order $n$ implies $\ell\nmid\Delta$ and first appearance at $n$. No factor at a proper divisor of $n$ contributes to its valuation. Thus under the lemma's hypothesis its valuation in the norm is even. This parity passes to ideals because $\mathcal O_K=\mathbb Z[\xi]$ and $B=0$ prescribes $\xi$ in $\mathbb F_\ell$. The quotient by $(\ell,B)$ is therefore $\mathbb F_\ell$. Exactly one prime ideal above $\ell$ divides $B$, with residue degree one. **Only a place above $p$ may contribute an odd valuation.** The same uniqueness applies there if $p$ divides the norm.

### 2. Choose a reference to handle two

A comparison with $1$ would require knowing the Hilbert symbols of $B$ at two. We choose an element with the same residue modulo four whose odd symbols we can calculate. Since $P$ is odd and $Q\equiv2\bmod4$, both signs give $B\equiv1-2\xi\bmod4$. Take

$$
 R=5-2\xi=(2-\zeta)(2-\zeta^{-1}).
$$

It is totally positive, has norm $\Phi_N(2)$, and $B,R$ are units at two. Locally $B/R=1+4u$ with $u$ integral. The polynomial $T^2-T-u$ is separable modulo the maximal ideal, so adjoining $\sqrt{B/R}$ gives a split or unramified extension. Every unit is a norm in this situation.

Test $B/R$ against the real unit

$$
 E_r=\zeta^{(1-r)/2}\frac{1-\zeta^r}{1-\zeta}.
$$

It is integral by the geometric series. The same series with an inverse of $r$ modulo $N$ gives an integral inverse up to a root of unity. This choice makes the dyadic symbols trivial and gives signs that can be read off from a sine quotient.

### 3. Compare the finite and real places

By quadratic Hilbert reciprocity the product of the local symbols of $(B/R,E_r)$ is one. At any odd finite place the symbol of an element against a unit is the quadratic character of the reduced unit raised to the valuation of the element. Hence only the reference and the possible place over $p$ matter. If both occur at the same place, their contributions still multiply.

At primes dividing $R$ we have $\xi=5/2$ in the residue field. As above, each prime of the norm gives a unique place of degree one. The symmetric Laurent polynomial $E_r$ is a polynomial in $\xi$, so we may substitute $\zeta=2$ since $2+2^{-1}=5/2$. This yields the Jacobi bit $J_N(r)$. The numerator is coprime to the denominator since $\gcd(2^r-1,2^N-1)=1$.

At a place over $p$ dividing $B$, extend to the full cyclotomic field to evaluate $E_r$. The reduced root has order $m$ by the same cyclotomic reduction as above. For $m=1$ the geometric sum reduces to $r$, giving either zero or $\lambda_p(r)$ as the contribution, according to valuation parity. For $m>1$ this evaluation depends only on $r\bmod2m$, and gives $1$ at $r\equiv1\bmod2m$. Denote the resulting bit, including the valuation parity, by $L(r)$, taking $L=0$ if there is no such place. For $m=12$ the order-$m$ root has half-power $-1$. Substitution gives $E_{r+m}=-E_r$ and $E_{m-r}=E_r$ after reduction, yielding the claimed relations. These are identities for the reduced expression even when a new representative is inadmissible modulo $p$.

At the embedding indexed by $0<j<N/2$, $(j,N)=1$, the unit has value $\sin(\pi rj/N)/\sin(\pi j/N)$. Its sign bit is $\lfloor rj/N\rfloor\bmod2$. The real places contributing to reciprocity are exactly those with $B$ negative. Since $\cos(2\pi j/N)$ decreases, they form a prefix when $n=N$ and a suffix when $n=2N$. This cutoff is fixed by $B$ alone.

### 4. Replace a suffix by a prefix

Only odd $N$ need this step. Write $rj\equiv\pm j'\bmod N$ with $j'$ in the same half-system. The floor modulo two equals $j-j'$ plus the bit of the minus sign, since $r,N$ are odd. The $j'$ permute the representatives. Thus the full floor sum counts sign changes modulo two. It is also the sign bit of multiplication by $r$ on all units modulo $N$, because permuting pairs is even.

For $N=p$ this is $\lambda_p(r)$ by Gauss's lemma, so switching from the suffix to its complementary prefix only toggles $e$. For $m>1$ the unit group splits by the Chinese remainder theorem into two factors of even order, modulo $m$ and $p$. A permutation on either factor acts an even number of times on the product. The full bit is then zero. This proves the lemma.

## Inputs and checks

The cyclotomic integer-ring identity, quadratic Hilbert reciprocity and the local norm criterion are standard. See L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., and J. Neukirch, *Algebraic Number Theory*, Chapters V–VI. The choice of reference and its use with these interval tests are part of this proof draft.

[check_comparison.py](check_comparison.py) tests the identity **before** discarding any even valuations, on eleven sequences and indices, including nine cases with $p$ dividing the norm. It computes the cyclotomic factor from the integer recurrence and the unit by its trace polynomial. To locate the signs exactly, let $\theta=\arccos(|P|/(2\sqrt Q))$. The signs at $|P|$ are those of $\sin(j\theta)$, so their changes up to $n$ count $\lfloor n\theta/\pi\rfloor$. The inequality for $B<0$ is $j<N\theta/\pi$ for $n=N$ and $N-2j<2N\theta/\pi$ for $n=2N$. This gives an integer check of the cutoff. The [1,892 comparisons](check_comparison.txt) test conventions and examples. They cannot establish the lemma for all coefficients.

~~~sh
python3 -B check_comparison.py | diff - check_comparison.txt
~~~
