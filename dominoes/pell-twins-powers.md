# All positive powers of two twin primes

**Proposed computer-assisted theorem.** Suppose $p,p+2=q$ are both prime and $a,b\ge1$. For the [primitive Pell factors](pell-result.md) we get the following conclusions.

* For $a+b\ge4$, $L_{p^aq^b}$ is never square, at any size.
* For $a+b\le3$ a square requires the midpoint $p+1$ to be divisible by $D(2417)=55440\prod_{13\le r\le2417,\ r\ {\rm prime}}r$.

Consequently **every twin pair with $p\le10^{1000}$ passes simultaneously for all positive powers**. At first powers alone the [larger midpoint calculation](pell-twins.md) goes substantially further. This separate proof uses its own [Python checker](pell-twins-powers.py) and the earlier trace estimate. We used Astra extensively. Independent review is needed.

~~~text
Exponent pair           v                 Argument
    1,1                 1                 midpoint residues
    2,1                 p                 midpoint residues
    1,2                 q                 reflected midpoint
  a+b ≥ 4              ≥ p²               trace estimate and small cases
~~~

## 1. Where the finite check is needed

Set $v=p^{a-1}q^{b-1}$. By Möbius inversion the primitive factor at $pqv$ is

$$
L_{pqv}=\frac{P_{vpq}P_v}{P_{vp}P_{vq}} .
$$

Its being square would make the product of these four Pell numbers a square. A negative quadratic character at any odd prime excludes this possibility. Zero is always allowed.

If $a+b\ge4$ then $v\ge p^2>\varphi(pq)/4=(p^2-1)/4$. Since $4\mid\varphi(pq)$, the [trace estimate](pell-prime.md#extending-the-prime-to-arbitrary-powers) rules out squares whenever $v\ge64$. Smaller $v$ here implies $p<8$. The program checks every twin pair with $p\le2417$ directly at $v=1,p,q$ and at every $v=p^i q^j<64$ for nonnegative $i,j$.

## 2. Two lists suffice

For larger primes set $n=p+1$. This is a multiple of six. Use the even-indexed center $n$ and the sign test above with $p=n-1,q=n+1$. Track two versions of the test, $v=1$ and $v=n-1$. Changing $n$ to $-n$ replaces $(p,q)$ by $(-q,-p)$. Since $P_{-j}=P_j$ for odd $j$, the version $v=n-1$ at the reflected center also tests $v=q$ at the original one. The necessary residue conditions on the center will be invariant under negation.

The checker uses ordinary Pell recurrence tables modulo odd primes $\ell$. For a period $H$ it requires $(P_H,P_{H+1})=(0,1)$ modulo $\ell$, so the four-factor test depends only on $n$ modulo $H$ for each version. Exhausting the candidates $n$ modulo $4\cdot55440$ with $6\mid n$ and both neighbors coprime to the modulus leaves exactly the multiples of 55440 for each version. The coprimality holds because both inputs are primes above 2417.

Given $M\mid n$, at the next prime $r$ from 13 through 2417, try all centers $0,M,\ldots,(r-1)M$ whose neighbors remain nonzero modulo $r$. Use Pell tables whose checked periods divide $Mr$. The only survivors for both versions are at zero, proving $Mr\mid n$. This proves the claim by induction. Unlike the faster first-power checker, this implementation uses exact Python integers throughout and stores one full recurrence period per test.

## 3. Replay

Run `python3 dominoes/pell-twins-powers.py` with Python 3.10 or later, without optimization flags. No extra packages are needed. The exact final modulus is built by multiplication. Expected output follows.

~~~text
224 small tests
8 base survivors
4134 lift tables
modulus digits 1032
~~~

## 4. The stronger odd-valuation conclusion

In every case just excluded an odd prime outside $pq$ occurs to odd valuation in $L_{pqv}$. Indeed, this factor is odd by the displayed Pell quotient. If an odd index prime divides it, the [order calculation](pell-result.md#assembling-all-powers) requires the other prime to divide that index prime plus or minus one. For twin primes only $3\mid 5+1$ is possible, leaving 5 as the only potential exception. At odd indices $j$, the values $P_j\bmod8$ for $j=1,3,5,7\bmod8$ are $1,5,5,1$, respectively. The recurrence repeats after eight and this rule is multiplicative. The quotient therefore gives $L_{pqv}\equiv1\bmod8$. Thus $5L_{pqv}$ cannot be square either.

In particular the [irreducibility criterion](irreducibility.md), combined with the earlier prime-power tests, would give irreducibility of Stanley's explicit polynomial for $n=p^a q^b$ with $p\le10^{1000}$ except at the pair $5,7$, where the seventh block obstructs it. This last implication requires the separate Galois proof.
