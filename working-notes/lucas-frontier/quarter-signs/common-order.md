# One prime can handle an arbitrary list of differences

[Analytic proof](common-order-count.md) · [Checks](check_common_order.py) · [Results](common-order-checks.txt) · [Earlier recurrence](arbitrary.md)

**Research result for review.** There is a set $\mathcal P$ of primes of positive lower relative density with the following property. Let $m$ be any odd integer whose largest prime divisor $p$ belongs to $\mathcal P$. Let $S$ be **any finite list** of odd primes coprime to $m$, each at most $p^{1/3}$. There is no restriction on the number of smaller prime divisors of $m$, the exponents in $m$, or repetitions in the list. For each $t=2,4,8$,
$$
                 \delta_t\prod_{s\in S}\delta_s T_m(x,u)=1
$$
for some inputs. Here $\delta_s f(x)=f(sx)+f(x)$ in bits and
$$
 T_m(x,u)=\sum_{m/4<j<m/2,\ (j,m)=1}
 \left(\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor\right)\pmod 2,
$$
with $x$ integral and $u$ a positive odd unit modulo $m$.

This covers prime indices in the stated set by themselves, as well as **every** combination with smaller primes. The proof below gives a deterministic certificate. The [counting proof](common-order-count.md) supplies the primes and a stronger density-one consequence. The sign theorem uses the earlier projective argument of [Five ratios](five-ratios.md), including its modular nonvanishing input. Its application to Lucas sequences uses separate arithmetic drafts. No Lean proof of these results is claimed.

## 1. One common order

Choose a prime $p\ge7$ dividing $m$ and a prime $r\ge5$ with $r\mid p-1$. Write $h=(p-1)/r$ and let $H$ be the subgroup of order $r$ in $\mathbb F_p^\times$. Say a unit $s$ **passes** if $s^h\ne1\pmod p$, equivalently if its order modulo $p$ is divisible by $r$. Use three conditions.

1. The five-block test of [Five ratios §1](five-ratios.md) passes for the cosets of $H$. It suffices that $p\ge10000h^3$ by §2 below.
2. Every $s\in S$ passes. For $t=4,8$ require 2 to pass too.
3. Every other prime $q\mid m$ either passes or satisfies $r\nmid q-1$.

**Claim.** These conditions imply the asserted nonvanishing. The prime $p$ need not be the largest.

*Proof.* Keep $p$ and all other primes that fail the power test. Let $d$ be the squarefree product of the retained primes. Project to $d$ by $x=(m/d)y$ as in [the arbitrary-list reduction](arbitrary.md). Folding the interval uses oddness of $m/d$ and evenness and periodicity of the floor difference. Removing the multiples of discarded primes introduces one difference per discarded prime. All unit multipliers lift. Thus an identical miss gives a miss at $d$ with an enlarged list $W$ consisting entirely of passing multipliers.

For clarity, write $J$ for the projective quarter function in [Five ratios §2](five-ratios.md). Its change under arbitrary units equals $\delta_2 T_d(2x,u)$ on affine inputs. Since $1+X^k=(1+X)(1+\cdots+X^{k-1})$ for $k=\log_2 t$, a miss forces
$$
                 \prod_{s\in B}(1+\sigma_s)J
                 \quad\text{to depend only on the boundary slots},
 \qquad \sigma_sJ(x)=J(sx).
$$
Here $B=W$ for $t=2$, and $B$ appends $t$ to $W$ otherwise, by taking one further doubling difference. Indeed units act transitively at fixed affine gcd and the factor move replaces infinity by zero with a unit change on the remaining coordinates. At prime level we use only the nonzero finite inputs. For $t=4,8$ the appended multiplier passes because $r\ge5$ and the exponent on 2 is at most 3.

For each occurrence of $s$ take its multiplicative order $e_s$ modulo $d/p$, taking 1 at modulus 1. All retained primes other than $p$ have $r\nmid q-1$, so $r\nmid e_s$. Replace each difference by $1+\sigma_{s^{e_s}}$, a multiple of the original. This fixes the other coordinates, and $s^{e_s}$ still generates a group containing $H$. For a fixed generator $z$ of $H$, replace each of these differences in turn by $1+\sigma_z$ acting at $p$ alone, again a multiple. Every substitution preserves constancy in the nonzero finite $p$ slot. Applying one more such difference kills the constant. Each section $v$ of $J$ therefore satisfies
$$
                      (1+\sigma_z)^{|B|+1}v=0.
$$
Since $r$ is odd, $1+X^r$ is squarefree in bits and the gcd with $(1+X)^{|B|+1}$ is exactly $1+X$. Thus **every section is constant on $H$-cosets**, regardless of the length of $B$.

Here is where the five blocks enter. For each fixed tuple of other coordinates the five-term identity gives five possibly different sections evaluated at
$$
              x,\quad 2x+1,\quad x/(2x+1),\quad x+1,\quad (2x+1)/(x+1).
$$
The test forces the first section to depend only on the quadratic residue bit. [Five ratios §3](five-ratios.md) then kills that bit using inversion, translation and the same identity. At composite level it also kills the possible separate values at zero and infinity, contradicting mixed nonvanishing. At prime level it contradicts nonconstancy on units. This proves the claim.

## 2. Why almost all triples suffice

The earlier explicit bound required $h^3\ll\sqrt p$. Here **$h^3\le p/10000$ suffices**. This improvement crosses the threshold needed for the shifted-prime theorem.

Let $G=\mathbb Z/h$ and $\lambda$ be the multiplicative coset label, using a generator. Let $A,B,C$ be the labels of $x,2x+1,x+1$ for $x$ uniform outside $0,-1,-1/2$. Suppose five bit functions satisfy
$$
         f_1(A)+f_2(B)+f_3(A-B)+f_4(C)+f_5(B-C)=0.             \tag{1}
$$
We prove they are constants plus homomorphisms to the bits satisfying the same relation on **all** triples. In particular $f_1$ depends only on parity. The rank of the five-block matrix is exactly $5h-6$ for even $h$, since four constants and two slopes are free.

### Missing triples

Put $W=2\sqrt p+3$. Every nontrivial character average of $(A,B,C)$ has magnitude at most $W/(p-3)$, by the Weil bound for products of the three distinct linear forms. A nonzero exponent modulo $h$ at any root precludes an $h$th power. If $w$ is the density relative to uniform measure on $G^3$, Parseval gives
$$
 \mathbb E (w-1)^2\le (h^3-1)W^2/(p-3)^2\le 1/1000=:\epsilon.
$$
Every missing triple contributes one to the integrand. Thus (1) fails on at most an $\epsilon$ fraction of **independent uniform** triples.

### Repair on the uniform cube

Write $F_i=(-1)^{f_i}$. Conditional on $B=b$ the uniform sign correlation in (1) is
$$
 F_2(b)\,U(b)V(b),\qquad U(b)=\mathbb E_a F_1(a)F_3(a-b),
 \quad V(b)=\mathbb E_c F_4(c)F_5(b-c).
$$
Its average is at least $1-2\epsilon$. Both $U,V$ consequently have mean absolute value at least $1-2\epsilon$ and mean square at least $(1-2\epsilon)^2$.

Use normalized complex Fourier coefficients on $G$. Parseval for $U$ says
$$
 \sum_\chi |\widehat F_1(\chi)|^2 |\widehat F_3(\chi)|^2
                          \ge (1-2\epsilon)^2.
$$
Each list of squared magnitudes sums to one. Each has an entry at least $(1-2\epsilon)^2$, and the locations agree. Indeed if different, the dot product is at most twice $1-(1-2\epsilon)^2$. Each dominant character is real by conjugate symmetry and uniqueness. Thus $F_1,F_3$ each agree with signed copies of the same real character except on a fraction at most $\epsilon$. The same proof for $V$ treats $F_4,F_5$. These four replacements force a signed character at position 2 that makes the product identically one. The original $F_2$ differs from it on a fraction at most $5\epsilon$ by the union bound.

### No sparse error survives

Subtract that exact solution in bits. Let $E_i$ be the error set in block $i$, with density $\alpha_i$ and maximum $\alpha\le5\epsilon$. Suppose $\alpha>0$ and fix a maximizing block $i$. On the actual inputs its error occurs at least $(p-1)\alpha-2$ times since each ratio is a projective bijection and the generic domain has $p-3$ points. It must always be accompanied by another error.

For any two different blocks the label forms $(A,B,A-B,C,B-C)$ taken two at a time have a unit two-column minor. Thus every nontrivial joint character gives a nontrivial triple character, with sum bounded by $W$. The Fourier one-norm of an error indicator is at most $\sqrt{h\alpha_i}$ by Cauchy–Schwarz. Hence the number of simultaneous errors at $i,j$ is at most
$$
              (p-3)\alpha^2+Wh\alpha.
$$
Summing over the four partners and using $\alpha\ge1/h$ gives
$$
           p-1-2h\le4((p-3)5\epsilon+Wh),
$$
impossible for $p\ge10000h^3$ (use $W\le3\sqrt p$ and $h/\sqrt p\le1/100$). This proves the exact rank assertion. The sparse-error step is necessary since a small fraction of missing triples could otherwise conceal an entire coset.

## 3. Finite example and tests

At $p=29$, $r=7$, $h=4$, direct binary rank is 14. All odd primes below 29 except 17 pass the power test. The prime 17 can be retained since $7\nmid16$. Thus **any** odd part with largest prime 29 works in all three sign tests whenever the missing primes are among $3,5,7,11$, or more generally whenever they pass. This includes $29^i17^j3^k$ for $i>0$ and arbitrary $j,k\ge0$. A projection to 29 that discards 17 would introduce a multiplier acting trivially on the order-seven component.

Run `python3 check_common_order.py` in this directory. The [log](common-order-checks.txt) records the results. One rank calculation labels cosets by $r$th powers, while the earlier implementation uses discrete logs and checks the required vectors. For primes from 7 through 10,000 with largest prime factor $r\ge5$ of $p-1$ satisfying $r^3>p^2$, the rank was $5h-6$ in all 383 cases. Among these, 379 meet the other conditions for every smaller odd prime and all integer multipliers from 2 through $p^{1/3}$. In 158 of those, at least one smaller prime requires retention under this rule. These are direct finite rank tests, independent of the much larger sufficient numerical bound.

The sole remaining conflict among the 380 primes passing the small-input condition is $p=1031$, $r=103$, $q=619$. If 619 occurs, use **619 itself** with the same $r$ and $h=6$. The rank is 24, every multiplier from 2 through 10 passes, and every other odd prime through 1031 can be discarded or retained. If 619 is absent, the original choice works. This covers all 380 largest primes with no restriction on the smaller index primes. More generally when $r^2>p$, any obstructing partner $q<p$ also has largest prime factor of $q-1$ equal to $r$ and a smaller coset index. Switching still requires checking its multipliers and partners.

The checker also uses literal quarter floors in 60 cases with repeated lists, tests seven deliberate sign failures with actual Lucas witnesses, and checks 743 recurrence instances in the four arithmetic rows. These computations do not certify the asymptotic estimates.
