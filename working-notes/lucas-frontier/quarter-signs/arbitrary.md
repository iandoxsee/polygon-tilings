# A five-ratio reduction for any number of missing primes

This is a sufficient criterion for **every finite list** of multipliers, with no condition on its length. A list may even have repetitions. It is a practical reduction to linear algebra. A general lower bound on the resulting ranks is still missing.

## 1. From the quarter test to a cyclic recurrence

Fix an odd $m$ and a list $S$ of odd primes coprime to $m$. Let $t=2,4$ or $8$. We seek
$$
             \delta_t\prod_{s\in S}\delta_s T_m(x,u)=1
$$
with the notation of [Five ratios](five-ratios.md). We may work at **any** squarefree divisor $d>1$ of $m$, adding to $S$ one occurrence of each prime dividing $m$ but not $d$. This follows by setting $x=(m/d)y$, folding, then excluding the multiples of the extra primes as in [Simultaneous density, §2](simultaneous-density.md). Denote the resulting list by $W$.

Write $\sigma_b J(x)=J(bx)$, so $\delta_b=1+\sigma_b$. Take $J$ from [Five ratios, §2](five-ratios.md). If the test vanishes identically, then
$$
              A_t(\sigma_2)\prod_{s\in W}\delta_s J
                    \quad\text{is constant on each support class},          \tag{1}
$$
where $A_2=1$, $A_4=1+X$, $A_8=1+X+X^2$. Indeed $(1+X)A_t(X)=1+X^{\log_2 t}$, and equation (3) there converts a change under an arbitrary unit to $\delta_2 T_d$. The support records slots at zero or infinity. On affine inputs constancy follows by transitivity at fixed gcd, then the factor move extends it. At prime level we use only units. This step retains the different polynomials for 4 and 8.

## 2. The sharpened test at a prime

Take $d=p\ge7$. Use a generator $g$ of the group of order $N=(p-1)/2$ of units modulo signs, and write $b(a)$ for the exponent modulo $N$ of a nonzero residue in this group. Here $J$ is even since the defining rational difference changes sign under negation. Write $X$ for the shift by one on $v_i=J(g^i)$. Define over $\mathbb F_2$
$$
 H=\gcd\left(X^N+1,\ (1+X)A_t(X^{b(2)})\prod_{s\in W}(1+X^{b(s)})\right).
$$
Then $H(X)v=0$ by (1) and Bézout, because $1+X$ kills the constant. This uses ordinary polynomial gcd with all multiplicities retained. Passing to distinct roots alone could lose solutions at even $N$.

Put $D=\deg H$. Form the following rows in the $D$-dimensional space $\mathbb F_2[X]/(H)$, using the ordered arguments $R_i$ of Five ratios,
$$
          \sum_{i=1}^5 X^{b(R_i(a))}\pmod H,\qquad a\ne0,-1,-1/2.
$$
**If they span the space, the original test succeeds.** Indeed evaluation $X^j\mapsto v_j$ defines a linear functional on the quotient by the recurrence. It is zero on all rows by the five-term identity. Full rank would imply $J=0$ on units, impossible by Five ratios §2. This uses the *same* section of $J$ in all five positions. It would be invalid to do this if other coordinates were varying.

## 3. Keeping the other primes

Suppose $d$ is composite, $p\mid d$, $p\ge7$. Start with the list $B=W$, appending $t$ if $t>2$. In that case apply $1+\sigma_2$ to (1). For each occurrence of $s\in B$ let $e_s$ be the order of $s$ on the other primes, namely modulo $d/p$. When the other coordinates are fixed we may use
$$
      (1+X)\prod_{s\in B}(1+X^{b(s^{e_s})})                              \tag{2}
$$
as an annihilator. Now $X$ acts on the **full** cyclic group of order $p-1$ and $b$ is the exponent in that group. Indeed $\delta_{s^{e_s}}$ is a multiple of $\delta_s$, so the product still makes $J$ a support function. Each power fixes every other slot. Finally $1+X$ kills the section of a support function on the nonzero finite $p$ entries.

Take $H$ the gcd of (2) with $1+X^{p-1}$ and $V$ the space of sections satisfying its recurrence. The sufficient condition is (4) in Five ratios §3. Explicitly use five blocks of residues modulo $H$, placing $X^{b(R_i(a))}$ in block $i$. Require their row span to contain $1+X^{2j}$ and $X+X^{2j+1}$ in block one alone for every $0\le j<(p-1)/2$. This forces every compatible first section to be constant on each parity of the exponent, exactly the required condition. The boundary and inversion argument there rules this out. Both the use of five blocks and the full order $p-1$ matter. The other arguments of $J$ change, and evenness holds only under simultaneous negation.

An analytic sufficient condition follows too. Set $h_s=\gcd(p-1,b(s^{e_s}))$ and take $h=\gcd(p-1,2^u\operatorname{lcm}_{s\in B}h_s)$ where $2^u\ge 1+|B|$ and $u\ge1$. Then $H$ divides $1+X^h$. Indeed each factor shares with $X^{p-1}+1$ precisely the gcd $1+X^{h_s}$, allowing $h_s=p-1$ for a zero factor. The product of these gcds and $1+X$ divides the $(1+|B|)$th power of $1+X^{\operatorname{lcm} h_s}$, with the empty lcm one. That product is a multiple of $H$ by comparing multiplicities. Raising instead to $2^u$ and taking the gcd with $1+X^{p-1}$ proves the claim. Thus the single-coset test of Five ratios §1 at this even $h$ suffices, including its explicit Weil inequality. The recurrence version retains more information when the orders have different factors.

## 4. Independent finite checks

[The checker](check_arbitrary.py) implements §2. The following counts concern $t=2$ and primes from **7** through 2000, or pairs of distinct primes from **7** through 500, always excluding the stated multipliers. At two primes, project to either prime with the other one added to the list. This is a different range and method from the counts in Five ratios.

| Missing set | Prime levels certified | Two-prime levels certified by §2 |
|---|---:|---:|
| 7 | 299/299 | 4094/4095 |
| 11 | 298/299 | 4093/4095 |
| 3, 5 | 299/300 | 4182/4186 |
| 7, 11, 13 | 295/297 | 3912/3916 |
| 3, 5, 7, 11 | 295/298 | 3999/4005 |

All residual two-prime levels pass by a direct floor comparison in the checker. For 3,5 the four levels are 91, 221, 493 and 20737. At $x=2$ the respective multipliers $u$ are 11, 3, 5 and 9. The script also compares with direct floor tests on certified prime levels below 160 and reports the two other operators. These data do not imply that this rank test must eventually pass, even on primes. In particular §2 alone says nothing when every projection adds a multiplier equal to a sign at the retained prime.

The last part of the script implements §3 as a second test. For the five rows in order it certifies 3971, 3983, 3968, 3631 and 3656 of the indicated two-prime levels. In particular it handles $233\cdot89$ in all five rows, independently of the direct checks. For $\{3,5\}$ it also handles $29\cdot17$.

## 5. A smaller general conjecture to try next

On primes $p\ge7$ let $\rho(p)$ be the least dimension of the binary span of the cyclic shifts of a **nonconstant** even function on units satisfying the generic five-ratio identity and inversion. This is defined because $J$ is one such function. For $d=p$, a failure with fixed list $W$ implies
$$
 \rho(p)\ \le\ \deg H\ \le\
 1+N\frac{\sum_{s\in W}\log s+[\ t>2\ ]\log t}{\log(p-1)}.
$$
For the first inequality all shifts satisfy the same recurrence and the first $\deg H$ bits determine a solution. For the second use subadditivity of kernel dimension under composition, the fact that a shift difference at $s$ has nullity $N/\operatorname{ord}_{G_p}(s)$, and $s^{\operatorname{ord}_{G_p}(s)}\ge p-1$. For $t>2$ the kernel of $A_t(\sigma_2)$ lies in that of $\delta_t$. This proves the bound even if a factor is identically zero.

Consequently $\rho(p)\log(p-1)/N\to\infty$ would settle prime supports for every fixed list simultaneously, and would also settle levels $m$ having arbitrary exponents on one growing prime and a fixed finite set of other primes, by adding those other primes to the list. This is a proposed sufficient target only. A counterexample to growth in the larger space need not be a genuine missed test. In particular, projections that add a growing list or even one arbitrarily varying multiplier are a separate issue.
