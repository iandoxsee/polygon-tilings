# Shorter neighbor moduli and a limit on universal auxiliary primes

**Proof draft for review.** Work with coprime nonzero integer coefficients in $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$. Assume the root ratio is not a root of unity and the roots are distinct. A witness at $n$ first divides the sequence there, avoids $P^2-4Q$ and occurs to odd order.

**Application across coefficient classes.** Suppose a prime $q>11$ outside $Q(P^2-4Q)$ first divides the sequence at $H>12$ with an odd prime factor. If **any** of $3,5,7,11$ is a quadratic nonresidue modulo $q$, there is a witness at **every** $Hq^b$, $b\ge2$. More generally this works at $n=Hq^b$ for $b\ge1$ if $8\mid Q^{n/\operatorname{rad}(n)}$ or $Q$ is odd.

**More tests.** When $72\mid H$, if **any** of
$$
                      5,7,11,17,19,31
$$
is a quadratic nonresidue modulo $q$, there is a witness at **every** $Hq^b$, $b\ge1$. This allows either sign of the discriminant, arbitrary coefficient parities and arbitrary additional factors in $H$. In the real case the [earlier result](return-rank.md) is stronger.

**Application without checking the first index.** If $Q\equiv2\bmod4$, $72\mid H$, every odd prime of $H$ occurs at least twice and $q$ is a prime larger than every prime of $H$, the same conclusion holds for $b\ge2$ without testing the first index. This uses the [square exclusion](squareful.md).

**Limitation.** Even after the improvement, the [two-neighbor test](return-filter.md) and its group algebra extension together miss a set of candidate returning primes of positive lower relative density for **each fixed** $H$ with an odd prime factor. This holds for both signs of the return. Such candidates need not be failures. Testing the actual reduced roots can give more information.

![The moduli at 19 and 31 shrink after sampling.](neighbor-compression.svg)

## 1. Use repeated primes before checking either neighbor

Let $n=Hq^b$ with $H$ divisible by an odd prime, $q$ an odd prime not dividing $H$, $b\ge1$. Write
$$
 h=\operatorname{rad}(H),\quad t=H/h,\qquad q^*=(-1)^{(q-1)/2}q.
$$
Assume only $C_n=\Phi_n(\alpha,\beta)=q^* z^2$ for a nonzero integer $z$, where $\alpha,\beta$ are the characteristic roots. Take an odd prime $\ell<q$ not dividing $H$, with $H$ dividing neither neighbor of $\ell$. Then
$$
 q\equiv\pm1\pmod{D_-},\quad q\equiv\pm1\pmod{D_+},
 \qquad D_\pm=\frac{\ell\pm1}{(\ell\pm1,t)}
 \quad\Longrightarrow\quad (\ell/q)=1.
$$
The two signs may differ. In the earlier criterion the denominators in $D_\pm$ were absent.

Indeed if $\ell\mid Q$, reduction gives $C_n=P^{\varphi(n)}\bmod\ell$, a nonzero square. Otherwise the reduced ratio $\gamma=\alpha/\beta$ has order dividing $L=\ell-1$ or $\ell+1$ by Frobenius. Raising to $t$ lowers this order to a divisor of $D=L/(L,t)$. Set $w=\gamma^{t q^{b-1}}$. Then $w^q=w^{\pm1}$. Also $h\nmid D$, since $h\mid D$ would imply $H=ht\mid L$ by comparing valuations at every prime of $h$.

Use the integral polynomial $R_h(x+x^{-1})=x^{-\varphi(h)/2}\Phi_h(x,1)$ as in [the original criterion](return-filter.md#1-a-criterion-independent-of-the-coefficients). The identity $\Phi_n(X)=\Phi_{hq}(X^{t q^{b-1}})$ gives
$$
 C_n=Q^{\varphi(n)/2}\frac{R_h(w^q+w^{-q})}{R_h(w+w^{-1})}
$$
in the residue field. The denominator is nonzero since $\ell\nmid h$ and $w$ cannot have order $h$. The quotient is one, and $4\mid\varphi(n)$. Quadratic reciprocity gives $(\ell/q)=(q^*/\ell)=1$.

The [group algebra version](return-filter.md#3-combining-different-primes-in-the-index) also works with $D$ in place of $L$. Apply it at index $hq$ to the roots raised to $tq^{b-1}$. Their ratio now has order dividing $D$, so equality of exponents up to sign modulo $D$ suffices. Keep a reserve prime $r>\ell+1$ as in that proof, so the trace factors are nonzero. This extension allows different sets of index primes at the two neighbors.

## 2. Why the criterion works for arbitrary coefficients

Assume $q>11$ first divides at $H>12$ as above. The [order and valuation argument](return-rank.md#1-locate-the-old-factor) gives $H\mid q\pm1$ and $v_q(C_n)=1$. Other odd prime divisors of $C_n$ are primitive outside the discriminant, with the same valuation as in $U_n$.

Under the hypotheses of the first application $C_n\equiv1\bmod8$. Put $T=n/\operatorname{rad}(n)=tq^{b-1}$. We extend the [initial congruence argument](divisor-angle.md#1-what-the-returning-prime-sees).

* If $Q$ is even, the roots lift separately at two. One is odd and the other even. In $\Phi_{hq}(\alpha^T,\beta^T)$ the even root raised to $T$ vanishes modulo eight since $8\mid Q^T$ (automatic for $b\ge2$). The remaining odd root has even exponent.
* If $P$ is even, $Q$ is odd. The identity $C_n=Q^{\varphi(n)/2}R_n(P^2/Q-2)$ reduces to $R_n(\pm2)=1$ modulo eight. Indeed $\Phi_n(1)=\Phi_n(-1)=1$ and $4\mid\varphi(n)$.

Suppose now that both coefficients are odd. Put $x=P^2/Q-2$ and use $D_j(u+u^{-1})=u^j+u^{-j}$, an integral polynomial by the recurrence starting at $2,x$. Take $y=D_{q^{b-1}}(x)$, odd since $x$ is odd and a root of $u+u^{-1}=1$ in characteristic two has order three.

If the odd part of $H$ is not three, $R_H(y)$ is odd. Indeed in characteristic two the roots of $\Phi_H$ have order the odd part of $H$. The quotient identity gives
$$
          C_n=Q^{\varphi(n)/2}\,R_H(D_q(y))/R_H(y).
$$
Here $D_q(y)\equiv y\bmod8$. To see this, take $a=\pm1$ with $a\equiv y\bmod4$. Evaluating at primitive roots of order three or six gives $D_q(a)=a$, and differentiating the defining identity gives $D_q'(a)=\pm q$ since $q\equiv\pm1\bmod6$. Thus the linear term in the Taylor expansion is congruent to $y-a$ modulo eight and higher terms vanish.

If the odd part of $H$ is three, then $8\mid H$ and $T$ is even and prime to three. As $D_2(x)=x^2-2\equiv-1\bmod8$, composition gives $D_T(x)\equiv D_{T/2}(-1)=-1\bmod8$. This time use $C_n=Q^{\varphi(n)/2}R_{6q}(D_T(x))$ and $R_{6q}(-1)=R_6(D_q(-1))/R_6(-1)=1$ over the rationals. This proves the congruence.

Thus a missing witness forces $C_n=q^*z^2$ and $q^*\equiv1\bmod8$. Also $H\mid q-(-1)^{(q-1)/2}$. Indeed for $\Delta=P^2-4Q<0$, every odd prime $r$ dividing $-\Delta$ sees a nonzero square modulo $r$ in $C_n$ by equal roots and $\Phi_n(1)=1$. Hence $(r/q)=(q^*/r)=1$ by reciprocity. This also holds at two, so $(-\Delta/q)=1$. Frobenius on the reduced roots now gives the stated divisibility. For $\Delta>0$ the same equal-root calculation gives $(\Delta/q)=1$, and $C_n>0$ by pairing conjugate primitive roots in its product. Thus $q^*=q$ and $H\mid q-1$.

We can now apply [the four tests](return-filter.md#2-the-four-tests). For $72\mid H$ the hypothesis on $Q^T$ when $Q$ is even holds even at $b=1$, since $12\mid t$. For each test prime dividing $H$ use $q^*\equiv1$ modulo that prime. Otherwise apply §1 since $q\ge71$ and $H>32$. The entries below are multiples of the two reduced moduli, obtained using only the factor 12.

| $\ell$ | $D_-$ divides | $D_+$ divides |
|---|---:|---:|
| 5 | 1 | 1 |
| 7 | 1 | 2 |
| 11 | 5 | 1 |
| 17 | 4 | 3 |
| 19 | 3 | 5 |
| 31 | 5 | 8 |

At 5 the positive symbol gives $q\equiv\pm1\bmod5$ by reciprocity. This and $q^*\equiv1\bmod24$ justify every later row, proving the extra tests. For the application without checking the first index, the [squareful argument](squareful.md) forces $q$ to have first index $H$ under failure, so the extra tests apply.

For example, $q=112031$ has first index 72 for $P=1,Q=3202$. It passes the tests at $3,5,7,11,17$ but fails at 19 and 31. The old two-neighbor and product tests find no detecting prime below $q$, even allowing all the index primes in the product without the reserve restriction. This example compares these tests alone. Other methods may also give a witness.

## 3. Why searching all auxiliary primes still cannot suffice

Fix any $H$ with an odd prime factor and any sign $\epsilon\in\{1,-1\}$. Consider primes $q\equiv\epsilon\bmod\operatorname{lcm}(24,2H)$. We show that a subset of positive lower relative density survives all the tests below simultaneously at every $Hq^b$, $b\ge1$.

For each odd prime $\ell<q$ and each $L=\ell\pm1$, let $D=L/(L,t)$. Permit the test whenever
$$
             \prod_{p\in S}(1+[p])=0
  \quad\text{in }\mathbb F_2[(\mathbb Z/D)^\times/\{\pm1\}]
$$
for some subset $S$ of the primes dividing $Hq$ coprime to $D$. We even drop the reserve requirement. For $D=1,2$ use the trivial group. Call $\ell$ eligible if the test succeeds at both neighbors. This is a relaxation, so eligibility alone need not justify a square conclusion. The test includes all the original products since reduction from $L$ to $D$ preserves zero. It also includes a single multiplier $q$ congruent to either sign at each neighbor. Survival means that every eligible $\ell$ is a square modulo $q$.

**For large $\ell$ the product cannot help.** Take $D>h^2+h$. Remove $q$ from the selected primes, and let $s$ be the product of the others. The partial product consists exactly of the distinct classes of the divisors of $s$ since $s\mid h$ and $2h<D$. It cannot vanish. Thus $q$ must have been selected and its class permutes these divisor classes. The image of 1 gives $q\equiv\pm a\bmod D$ for some $a\mid s$. The image of $s$ then gives $as\equiv\pm d\bmod D$ for some $d\mid s$. Since $as+d\le h^2+h<D$, we have $as=d$, forcing $a=1$.

Consequently for $\ell>1+t(h^2+h)$ eligibility implies $D_\pm\mid q\pm1$, with independent signs. Put $J=(\ell^2-1)/2$, the least common multiple of the two neighbors. Then
$$
              tq\equiv t,-t,t\ell\text{ or }-t\ell\pmod J.
$$
Indeed $\ell$ realizes the opposite signs at the two neighbors. There are at most four classes for $q$ modulo $J'=J/(J,t)$. Since $q>\ell$, the differences in these congruences are nonzero and $J\le2tq$.

**Make all small primes harmless.** Set $F=\operatorname{lcm}(120,2H)$ and take a large fixed $B>1+t(h^2+h)$ exceeding every prime of $F$. Use one progression modulo $W$ specified by
$$
 \epsilon q\equiv1+p^v\bmod p^{v+1}\quad(p^v\parallel F),
 \qquad \epsilon q\equiv4\bmod p\quad(p\le B,\ p\nmid F,\ p\text{ prime}).
$$
Here $W$ is the product of the displayed pairwise coprime moduli. These are reduced classes. For primes $q>B$ in this progression, $q^*=\epsilon q$ so every odd prime through $B$ is a square modulo $q$ by quadratic reciprocity. Also $(J',W)\mid F$ whenever a large eligible $\ell$ occurs. Indeed $J'=\operatorname{lcm}(D_-,D_+)$ by taking the maximum exponent at every prime. Thus $q$ is congruent to a sign modulo each prime power dividing $J'$, with signs allowed to vary. For $p\mid F$ the progression forbids either sign modulo $p^{v+1}$, using $v\ge3$ at two. For the other primes in $W$ the residue $\pm4$ excludes both signs since $p\ge7$.

**Bound the tail inside that progression.** Count $q\le x$ with $B<\ell\le x^{1/4}$. Each compatible class above has combined modulus $A=\operatorname{lcm}(J',W)\le W x^{1/2}$ and
$$
 \frac{\varphi(W)}{\varphi(A)}
 =\frac{\varphi((J',W))}{\varphi(J')}
 \le\frac{Ft}{\varphi(J)}.
$$
The Brun–Titchmarsh inequality $\pi(x;A,a)\le2x/(\varphi(A)\log(x/A))$ for reduced classes with $x>A$ and the prime number theorem for the fixed progression modulo $W$ therefore bound the upper relative density in this progression by
$$
                  40Ft\sum_{\ell>B}\frac1{\varphi((\ell^2-1)/2)}.
$$
This tends to zero as $B$ grows by the elementary bound $\varphi(j)\gg j^{3/4}$, obtained by bounding each $1-1/p$ below by $p^{-1/4}$ outside finitely many primes. Fix $B$ making the bound less than one half. Although $W$ can now be huge, it stays fixed as $x$ tends to infinity.

For $\ell>x^{1/4}$ we have $\ell\le\sqrt{4tx+1}$. Counting all integers in the four classes modulo $J'$ and ignoring $W$ gives
$$
 \ll_t \sum_{x^{1/4}<j\le\sqrt{4tx+1}}(x/j^2+1)
   \ll_t x^{3/4}.
$$
This has relative density zero even in the fixed progression. Thus a positive proportion in that progression, and hence positive lower relative density among primes in the original class, survive everything specified above.

**These first indices are realizable.** For each such $q$ take an element $g$ of order $H$ in the split group of order $q-1$ or the norm-one group of order $q+1$ over the quadratic extension, according to $\epsilon$. Set $P=1$ and take arbitrarily large positive $Q\equiv2\bmod4$ with $Q\equiv g/(1+g)^2\bmod q$. This residue lies in the prime field since inversion fixes the expression. The reduced roots are $g/(1+g)$ and $1/(1+g)$, so $q$ has first index $H$. The complex roots have nontorsion ratio since $1/Q-2$ is rational and not integral. The coefficients vary with $q$. The argument concerns the range of a method and gives no examples of missing witnesses.

Run the [finite audit](audit_neighbor_compression.py) with SymPy. It checks the example, the parity product obstruction and direct trace computations. The density argument is on paper. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics and verification.

## What Lean checks

[Auxiliary.lean](Auxiliary.lean) checks the local cyclotomic identity, the Frobenius alternatives, quadratic reciprocity, the four tests under their residue hypotheses and the compressed test with individual modulus certificates. In `compressed_test` the Lean parameter `H` is the paper's $h$, and the exponent is $j+1$. In `four_tests` the parameter `H` is the original $H$. Both use the reduced signed-square identity as input. The passage from a missing witness to that identity at every test prime, the group algebra variant, the extra table at 72 and the density argument remain paper proofs.

Run `bash verify_auxiliary.sh | diff - auxiliary-lean.txt` with the adjacent Lean project available. [Fourteen declarations](auxiliary-lean.txt) were checked with standard axioms only.
