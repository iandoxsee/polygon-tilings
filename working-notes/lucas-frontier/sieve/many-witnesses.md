# Several first prime divisors at the same index

**Proof draft for independent review.** In $U_0=0,\ U_1=1,\ U_{k+2}=P U_{k+1}-Q U_k$, call a prime a witness at $n$ if it avoids $P^2-4Q$, divides $U_n$ to an odd power and divides no earlier positive-index term.

**Two witnesses.** Let $Q=16a^2$ with $a$ odd, and take any integer $P$ coprime to $Q$. Every odd squarefree composite $n$ has at least **two distinct witnesses**. This includes real roots and complex conjugate roots.

For example $U_{15}(1,16)=3\cdot5^2\cdot11\cdot19\cdot59\cdot89$. The last two primes are new. Why two? Write the roots as $u^2,v^2$. An element of order 15 and one of order 30 both have order 15 after squaring. A single prime cannot supply both original orders. The work is to force *odd valuation* at each of them.

![The original orders 15 and 30 yield 89 and 59 at the same sampled index.](many-witnesses.svg)

## 1. A pair of cyclotomic factors

Let $A=(u+v)^2$ and $T=uv$ be coprime nonzero integers with $T\equiv4\bmod8$. Put $D=A-4T$ and $g=u/v$. The trace $g+g^{-1}=A/T-2$ is rational and nonintegral, so $g$ has infinite order. The [Lehmer terms](lehmer-support.md) are $(u^h-v^h)/(u-v)$ at odd $h$ and $(u^h-v^h)/(u^2-v^2)$ at even $h$.

**Lemma.** For every odd squarefree composite $m$, each homogeneous factor $\Phi_m(u,v)$ and $\Phi_{2m}(u,v)$ has an odd prime $\ell\nmid m$ of odd valuation. It avoids $ADT$ and the reduction of $g$ has order exactly the subscript. In particular it first divides the Lehmer terms at that subscript, with the same valuation.

It suffices to prove the first statement at $m$. Negating $v$ exchanges the two factors and replaces $(A,T)$ by $(D,-T)$, keeping the hypotheses. If necessary multiply both roots by $i$ to make $A>0$. This negates $A,T$, and $4\mid\varphi(m)$ leaves the factor unchanged. Choose $u+v=\sqrt A$. Changing the signs of both roots makes no difference.

The proof extends the [neighboring-index argument](four-complex.md). The point requiring care is that $u+v$ may be irrational. We only use the trace of the ratio and **normalized** sums of odd powers.

Put $f=\varphi(m)/2$, which is even. Pair primitive roots of unity $\zeta$ with their inverses to get
$$
 C=\Phi_m(u,v)=\prod_{\{\zeta,\zeta^{-1}\}}
 \big(A-2T-T(\zeta+\zeta^{-1})\big)\equiv5\pmod8.
$$
Indeed the symmetric coefficients are rational algebraic integers. The constant term in this expansion in $T$ with $A-2T$ held fixed is $(A-2T)^f\equiv1$, the linear term is $-T\mu(m)(A-2T)^{f-1}\equiv4$, and higher terms vanish modulo eight.

At every odd prime of $ADT$ the residue is a nonzero square. At primes of $T$ it is $A^f$. At primes of $A$ or $D$, use $v^2=T/g$, $g=\mp1$ respectively and $\Phi_m(\pm1)=1$. At any prime $\ell\mid C$, cyclotomic reduction gives order $m$ if $\ell\nmid m$ and $m/\ell$ otherwise. Indeed in characteristic $\ell$ the cyclotomic polynomial for $\ell h$ with $\ell\nmid h$ reduces to the $(\ell-1)$st power of that for $h$. Since $g+1/g$ is rational, Frobenius fixes or inverts $g$, so this order divides $\ell-1$ or $\ell+1$. Thus the only possible prime common to $C,m$ is the largest prime $q$ of $m$. At order $m$ the other cyclotomic factors in $u^m-v^m$ are units, proving the first-occurrence and valuation assertions. The identical order argument works at $2m$.

If the lemma fails, neither sign of an odd square is 5 modulo eight. Hence
$$
 C=e q y^2,\qquad e=(-1/q),\qquad (2/q)=-1,
$$
in Legendre notation, and $g$ has order $H=m/q>2$ at $q$. Whenever $C$ is a nonzero square modulo an odd $\ell$, reciprocity gives $(\ell/q)=(eq/\ell)=1$. This applies at all odd primes of $ADT$. For $D>0$ the roots are real and the cyclotomic product is positive, so $e=1$. For $D<0$ we have $T>0$. Taking signs and $v_2(T)=2$ into account gives
$$
 (A/q)=(T/q)=1,\qquad (D/q)=e.
$$
Consequently $\sqrt A$ reduces into the prime field and Frobenius fixes or swaps the roots according to $e$. Set $j=(q-e)/2$, $k=(q+e)/2$. We have $H\mid j$ since $H$ is odd and divides $2j$. Here $j$ is even and $k$ odd.

## 2. Three rational integers

Every odd prime of $H$ has symbol $+1$ modulo $q$ since $eq\equiv1\bmod H$. At any odd $\ell\nmid qHT$ where the order divides $q-1$ or $q+1$ and differs from $H$, the same symbol follows from
$$
 C=v^{(q-1)\varphi(H)}\frac{\Phi_H(g^q)}{\Phi_H(g)}
 \equiv T^f\pmod\ell .
$$
Indeed the denominator is nonzero, the quotient is $1$ or $g^{-\varphi(H)}$ by reciprocity of the polynomial, and $v^2=T/g$ cancels the remaining power of $g$ in either case since $\varphi(H)$ is even.

Apply this to
$$
 V_j=u^j+v^j,\qquad B_k=(u^k+v^k)/(u+v),\qquad
 L_k=(u^k-v^k)/(u-v).
$$
These are odd integers by symmetry and homogeneity, since reduction at two leaves one root zero and the other one. None vanishes. Away from $ADT$, a prime of $V_j$ has $g^j=-1$, excluding order $H$. At primes of $B_k,L_k$ the order divides $2k$, again excluding $H$ since $\gcd(j,k)=1$. Thus $q$ divides none of the three integers and every prime of their absolute values is a square modulo $q$.

Write $W=u^j=v^j$ at $q$, a nonzero element fixed by Frobenius. For $e=1$ we have $V_j=2W$ and $B_k=W$ modulo $q$. Both symbols are $+1$ even for negative integers, contradicting $(2/q)=-1$.

For $e=-1$ we have $D<0$, $k=j-1$ and
$$
 V_j\equiv2W,\qquad B_k\equiv W/T,\qquad L_k\equiv-W/T\pmod q.
$$
Each integer's symbol equals its sign. Hence $V_j,L_k$ have sign opposite to $B_k$. This contradicts
$$
 2V_j=A B_k+D L_k,
$$
since both summands have the sign of $B_k$. This proves the lemma.

## 3. Count the original orders

Take **any positive even stride** $s$, including repeated prime factors. The powers $u^s,v^s$ give Lucas coefficients
$$
 P_s=u^s+v^s,\qquad Q_s=T^s.
$$
These are integers since $u^2,v^2$ have sum $A-2T$ and product $T^2$. They are coprime since $P_s\equiv A^{s/2}$ at primes of $T$. The ratio $g^s$ still has infinite order.

Let $n>1$ be odd squarefree and coprime to $s$. Write $w$ for the number of distinct odd primes dividing $s$ and
$$
 E=\#\{\ell\text{ odd prime}:\ v_\ell(s)\text{ odd},\quad
                 \ell\equiv\pm1\pmod n\}.
$$
The number of distinct witnesses at $n$ for $(P_s,Q_s)$ is at least
$$
 2^{w+1}-2\,\mathbf 1_{\{n\ \mathrm{prime}\}}-E.
$$

Indeed for each squarefree $d\mid s$, except $d=1,2$ when $n$ is prime, the lemma supplies an odd prime of order $h=nd$ for $g$. These primes are distinct since the order is determined by the trace up to inversion. The order of $g^s$ is $h/\gcd(h,s)=n$, so each avoids the new discriminant and first occurs at $n$.

At a chosen $\ell$, the valuation in the new Lucas term is
$$
 v_\ell\left(\frac{u^{sn}-v^{sn}}{u^s-v^s}\right)
 =v_\ell(\Phi_h(u,v))+v_\ell(s/d).
$$
Indeed $\ell\nmid hADT$, so the field of the roots, obtained by adjoining $\sqrt A,\sqrt D$, is unramified there. The denominator is a unit. Starting at $g^h$, raising to a power coprime to $\ell$ preserves the valuation of the difference from one, and raising to $\ell$ increases it by one by binomial expansion. A loss therefore requires odd $v_\ell(s)$, and $h\mid\ell\pm1$ forces the congruence in $E$. Each lost prime can spoil only one order.

* For $s=2$ choose $T=4|a|$ and $A=P+2T$. Then $(P_2,Q_2)=(P,16a^2)$, proving the opening claim.
* For $s=30$, every eligible $n$ has all prime factors at least seven. Neither three nor five contributes to $E$. This gives six witnesses at every eligible prime index and eight at every eligible composite index.
* The correction is real. At $(P,Q)=(1,16)$ the witness 59 at index 15 has valuation one. Sampling this Lucas sequence at stride 59 raises that valuation to two, even though the first index stays 15. This illustrates loss of a particular witness, without asserting sharpness of the count.

**Checks and limits.** Run [audit_many_witnesses.py](audit_many_witnesses.py) with Python 3. It checks 2,640 Lehmer terms and 4,488 sampled instances, including 1,428 with complex roots. It separates the sampled primitive part by gcd with the original order factors. These are finite checks. The proof allows unbounded numbers of witnesses by varying the sequence. It does not cover all indices in one fixed sequence, or arbitrary coefficients. The [partial Lean result](four-neighbors.md) is for the earlier Lucas argument. The Lehmer lemma and count here remain paper proofs. No priority claim is made.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, exposition and checks.
