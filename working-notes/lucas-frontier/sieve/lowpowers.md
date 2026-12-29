# Elliptic descent at 32 and 48

**Partial reductions, pending review.** Let $P,Q$ be nonzero coprime integers with nonzero discriminant and nontorsion quotient of the characteristic roots $\alpha,\beta$ of $X^2-PX+Q$. Put $V_j=\alpha^j+\beta^j$ and let $C_n=\Phi_n(\alpha,\beta)$ be the homogeneous cyclotomic factor. Either root type is allowed.

* At index **32**, a witness is guaranteed whenever $Q$ is even. The even-$Q$ conclusion already holds at 16. When $Q$ is odd a failure forces $C_{32}=-Y^2$ for odd $P$, and $C_{32}=2Y^2$ for even $P$.
* At index **48**, a witness is guaranteed whenever $Q$ is odd. For even $Q$ a failure forces a highly restricted fourth-power equation below, and in particular $24\mid Q$.

The same conclusions hold at **$32\cdot2^k$ and $48\cdot2^k$** for all $k\ge0$ as regards parity. Apply these results to $(V_{2^k},Q^{2^k})$, still coprime and nondegenerate. If a reduced root ratio raised to $2^k$ has even order $h$, its original order is exactly $2^kh$. The cyclotomic factors agree by $\Phi_h(X^{2^k},Y^{2^k})=\Phi_{2^kh}(X,Y)$ for even $h$, so the valuation is unchanged. In particular $3\nmid Q$ also always suffices for the second family.

A witness has the meaning in [the index reduction](index-reduction.md). None of these conclusions eliminates either index for unrestricted coefficients.

![At least one of the two indices has a witness.](lowpowers.svg)

## Three rank calculations by hand

We need the rational points of
$$
 E_1:y^2=x^3-4x^2+2x,\quad
 E_2:y^2=x^3+8x^2+4x,\quad
 E_3:y^2=x^3+4x.
$$
We use the standard descent by a rational point of order two (see Silverman and Tate, *Rational Points on Elliptic Curves*, Chapter III). For $E:y^2=x^3+ax^2+bx$, its partner has $(a',b')=(-2a,a^2-4b)$. The descent map sends the origin to 1, $(0,0)$ to $b$, and other points to $x$ modulo rational squares. Denote its image by $I$ and the partner's by $I'$. Then $|I||I'|=4\cdot2^{\operatorname{rank}E(\mathbb Q)}$. Each image class has a signed squarefree representative $d$ dividing $b$ on its own curve. Apart from the origin and $(0,0)$, writing $x=d(u/v)^2$ in lowest terms gives the necessary test
$$
 w^2=d u^4+a u^2v^2+(b/d)v^4,\qquad \gcd(u,v)=1.
$$
Indeed the right side is the square of $yv^3/(du)$, so its rational square root is integral.

* For $E_1$, negative $x$ is impossible, so $I=\{1,2\}$. The partner has $(8,8)$ and contains class 2. Exclude $d=-1$ by reducing $-u^4+8u^2v^2-8v^4$ modulo eight for odd $u$, and modulo sixteen for even $u$. The residues are 7 and 8 respectively. This also excludes $-2$ by multiplication.
* For $E_2$, the point $(-2,4)$ gives $-2$. Exclude $d=2$ since $2u^4+8u^2v^2+2v^4$ is 2 modulo eight for opposite parities and 12 modulo sixteen for two odd arguments. Thus $I=\{1,-2\}$. The partner $(-16,48)$ has positive nonzero $x$ and contains class 3. For $d=2$ the expression $2u^4-16u^2v^2+24v^4$ is 2 modulo eight for odd $u$ and 8 modulo sixteen otherwise. This excludes 2 and hence 6.
* For $E_3$, positivity and $(2,4)$ give $I=\{1,2\}$. Its partner $(0,-16)$ contains $-1$ and excludes 2 since $2u^4-8v^4$ gives the same two impossible residues as in the preceding case. Hence it excludes $-2$ as well.

Thus all three ranks vanish. Counting points including the origin at good primes gives orders $(6,8)$ at $(5,7)$ for $E_1$, $(4,4)$ at $(5,7)$ for $E_2$, and $(8,12)$ at $(5,11)$ for $E_3$. Reduction injects prime-to-residue-characteristic torsion. The two counts in each case therefore bound the orders over $\mathbb Q$ by 2, 4 and 4 respectively (neither residue characteristic divides the other count). We have found that many points. Besides the origin and $(0,0)$ the only ones are $(-2,\pm4)$ on $E_2$ and $(2,\pm4)$ on $E_3$. The PARI/GP calculation is an independent check.

## What goes wrong at 32

We have $C_{32}=V_{16}=V_4^4-4V_4^2Q^4+2Q^8$. Every odd prime in this factor gives an order of exactly 32 for the reduced root ratio since it does not divide 32. Thus it first appears here outside the discriminant with its valuation unchanged.

If $Q$ is even then $V_{16}$ is odd and 1 modulo eight, so failure forces $V_{16}=Y^2$. With $x=V_4/Q^2$ and $y=Y/Q^4$ this yields $y^2=x^4-4x^2+2$. The point $(x^2,xy)$ on $E_1$ is impossible since $x\ne0$ by nontorsion.

At 16 the same argument for even $Q$ uses $C_{16}=V_8=V_2^4-4V_2^2Q^2+2Q^4$, $x=V_2/Q$ and $y=Y/Q^2$. This factor too is 1 modulo eight.

For odd $Q$, if $P$ is odd then $V_4=P^4-4P^2Q+2Q^2$ is odd and $V_{16}\equiv-1\bmod8$. For even $P$, $V_4$ is even and $V_{16}\equiv2\bmod8$. Thus the only possible failure forms are as asserted.

## What goes wrong at 48

Here
$$
 C_{48}=V_{16}-Q^8=V_8^2-3Q^8=V_4^4-4V_4^2Q^4+Q^8.
$$
The prime 3 cannot divide this value. Otherwise the reduced root ratio would have order 16, but Frobenius fixes or inverts the ratio, so the order divides 2 or 4. Other odd primes have order exactly 48, so the same witness argument applies.

**Both odd.** Then $C_{48}\equiv-2\bmod8$, so a failure implies $C_{48}=-2Y^2$. With the same $x,y$ as above the point $(-2x^2,4xy)$ on $E_2$ forces $x=0,\pm1$. These are impossible since $x=(\alpha/\beta)^2+(\beta/\alpha)^2$ would give a root of unity.

**Even $P$, odd $Q$.** Now $V_4,V_8\equiv2\bmod8$ and $C_{48}\equiv1\bmod8$. A failure would imply $C_{48}=Y^2$. The factors $V_8\pm Y$ are odd and coprime since their product is $3Q^8$ and $\gcd(V_8,Q)=1$. The only other possible common divisor 3 cannot divide both, by the product valuation when $3\nmid Q$. Thus, up to order and a common sign, they equal $A^8$ and $3B^8$ for coprime positive odd integers $A,B$ with $AB=|Q|$. The sign must be positive since $2V_8\equiv4\bmod16$.

It follows that
$$
 2V_4^2=2V_8+4Q^4=(A^4+B^4)(A^4+3B^4).
$$
The odd parts of the two factors are coprime. The first factor has valuation one at two, so $A^4+B^4=2Z^2$. Setting $a=A/B,z=Z/B^2$ gives a point $(2a^2,4az)$ on $E_3$. Thus $a=1$ and $A=B=1$, forcing $V_4=\pm2$ and a torsion root ratio.

**Even $Q$.** We still need $C_{48}=Y^2$. The factors $(V_8\pm Y)/2$ are coprime by the same argument, and $V_8\equiv1\bmod8$. Their product is $3Q^8/4$. The odd factor is therefore a positive eighth power $A^8$ since its only possibilities modulo eight are $\pm1,\pm3$ and the other factor is divisible by eight. The even factor is $192B^8$ with $A,B>0$ coprime, $2AB=|Q|$. Thus
$$
 V_4^2=V_8+2Q^4=(A^4+8B^4)(A^4+24B^4).
$$
These factors are coprime, so let them be $C^2,D^2$ respectively with $C,D>0$. Here $3\nmid A$ since otherwise $D^2$ would have valuation one at three.

Every prime $l\mid CD$ has $l\equiv\pm1\bmod8$ since it divides $V_4$, which gives order eight. In particular 2 is a square at $l$. At primes of $C$, $-8$ is also a square, so all such primes are 1 modulo eight and $C\equiv1\bmod8$.

Now $D^2-C^2=16B^4$. The coprime positive factors $(D+C)/2,(D-C)/2$ multiply to $4B^4$. Thus for coprime $s,t>0$ with $s$ odd, $st=B$, we have
$$
 D=s^4+4t^4,\qquad C=\pm(s^4-4t^4).
$$
Since $C\equiv1\bmod8$, $t$ is even and the sign is positive. Each prime $l\mid D$ sees $-1$ as a square by the displayed expression for $D$, and also $-24$ by $D^2=A^4+24B^4$. Thus $l\equiv1\bmod8$ and $-3$ is a square at $l$, forcing $l\equiv1\bmod24$.

Consequently both factors $s^2\pm2st+2t^2$ of $D$ are 1 modulo 24. Reduction modulo eight shows $4\mid t$. Modulo three, subtract the two congruences to get $3\mid st$, and $3\mid s$ would give $2t^2\equiv1\bmod3$, impossible. Thus $12\mid t$ and $24\mid Q$. Finally
$$
 A^4=s^8-16s^4 t^4+16t^8,\qquad
 V_4=s^8-16t^8,\qquad V_2^2=s^8-16t^8+8A^2s^2t^2.
$$
Indeed $V_4=CD$ by reduction modulo eight. We do not know whether this remaining system is impossible.

Run [the rank script](lowpowers.gp) with PARI/GP. The proof is a draft without Lean verification or priority claims. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
