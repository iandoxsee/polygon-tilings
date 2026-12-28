# Looking for an exception above 30

For coprime nonzero $P,Q$ and a characteristic-root ratio of infinite order, a witness at $n$ is a prime outside $P^2-4Q$ that first appears there with odd exponent. We tested all $1\le P\le30000$, $1\le |Q|\le30000$ meeting these requirements and all $13\le n\le140$. Negating $P$ only alternates signs. We omit $P^2/Q=1,2,3,4$ because a root-of-unity ratio has rational integral trace $P^2/Q-2$ in $[-2,2]$ and conversely.

**1,094,287,092 pairs, 140,068,747,776 triples, 291 candidates after filtering and [18 confirmed exceptions](large.txt).** The result is limited to this box. The classical primitive divisor theorem of Bilu, Hanrot and Voutier (*Existence of primitive divisors of Lucas and Lehmer numbers*, 2001) addresses existence above 30. The extra requirement of odd multiplicity is essential here.

| Index | Exceptions in the box |
|---:|:---|
| 13 | ▰ 1 |
| 14 | ▰▰▰▰▰ 5 |
| 16 | ▰ 1 |
| 18 | ▰▰▰▰▰▰▰▰ 8 |
| 30 | ▰▰▰ 3 |
| 31–140 | 0 |

## Why the filter is safe

Let $A_n=\beta^{\varphi(n)}\Phi_n(\alpha/\beta)$, with $\alpha,\beta$ the two roots. It is integral by symmetry, and $U_n=\prod_{d\mid n,d>1} A_d$. At any prime $\ell\mid A_n$ the roots are units since $\ell\nmid Q$ by the recurrence. Write $n=e\ell^a$ with $(e,\ell)=1$. In characteristic $\ell$ the reduced ratio has order exactly $e$ by the cyclotomic identity $\Phi_{e\ell^a}\equiv\Phi_e^{\varphi(\ell^a)}\pmod\ell$ for $a>0$ and separability for $a=0$. Frobenius fixes or inverts this ratio, so $e\mid\ell-1$ or $e\mid\ell+1$, including the repeated-root case $e=1$.

* If $\ell\nmid n$, the order is $n>1$. The prime avoids the discriminant, appears first at $n$ and has the same valuation in $U_n$ and $A_n$.
* Otherwise the code enumerates the primes $q\mid n$ satisfying this order test and asserts there is at most one for each index in the range. Thus failure implies $A_n=b y^2$ with $b=\pm1$ or $b=\pm q$ when such a $q$ exists.

For each prime $5\le l\le179$, precompute $A_n$ modulo $l$ from the recurrence by dividing by the proper factors. A zero or unavailable divisor produces a wildcard, as does zero output. For a nonzero available value require $b A_n$ to be a nonzero square modulo $l$. If $l\mid b$, a nonzero $A_n$ already rules out that candidate. Therefore no successful rejection depends on dividing by zero. The program processes the 128 indices using bit masks.

For every survivor we compute $U_n$ with GMP, remove all factors shared with any earlier term or the discriminant by repeated gcd, then check whether the remainder is a square. The column labelled `new` is that remainder. [A separate Python test](direct.py) checks all 18 rows using each earlier term separately and runs [additional checks](direct.txt) on the nonsquare-coefficient drafts. That test alone cannot check the completeness of the sieve.

## Reproduce

Run in this directory with GMP development headers, C++17 and Python 3.10 or later. Keep assertions enabled. The last search is much more expensive than the others.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra threshold.cpp -lgmpxx -lgmp -o /tmp/lucas-threshold
/tmp/lucas-threshold 5000 | diff - threshold.txt
python3 direct.py | diff - direct.txt
/tmp/lucas-threshold 30000 | diff - large.txt
~~~
