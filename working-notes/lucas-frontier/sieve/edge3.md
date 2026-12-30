# Every cutoff at three times a prime, including a returning prime

**Proof draft for review.** Put $N=3q$ for a prime $q\ge5$. Set $J=\{1\le j<N/2:(j,N)=1\}$, let $|y|_N$ denote least absolute residue magnitude, and $B_a(j)=|aj|_N\bmod2$. Write $\chi$ for the **bit** of the Legendre symbol modulo $q$, one for a nonsquare.

**Sign theorem.** Suppose for a prefix $I$ of $J$ and a bit $E$ that
$$
 \sum_{j\in I} B_a(j)=
 \begin{cases}
 E\chi(-1)&3\nmid a,\\
 E\chi(2)&3\mid a
 \end{cases}
 \qquad(a=q,2^k,3\cdot2^k,\ k\in\mathbb Z). \tag{1}
$$
Then $I$ is empty or full. Use indices modulo $N$. This tests individual masks. The [finite experiment](levels-lean.md) uses differences and different hypotheses.

**Application.** Take coprime nonzero integers $P,Q$ with distinct characteristic roots of nontorsion ratio. Let $U_0=0,U_1=1,U_{j+2}=P U_{j+1}-Q U_j$. Take $n=N,2N$ with $n>30$, $s=1,-1$ respectively. If $P$ is even or $4\mid Q$, there is a prime outside $P^2-4Q$ first dividing at $n$ to odd order whenever
$$
          -2\cos(\pi/N)<z=s(P^2/Q-2)<2\cos(2\pi/N).
$$
In particular for fixed nonreal roots, $3q>2\pi\sqrt Q$ suffices subject to $n>30$. No class number, signature rank or nonreturn condition enters. The test does not force a witness at an exterior angle, including real roots.

![A sharper cutoff and another factor of two in q plus one.](edge3.svg)

## 1. Reduce to two short lists

Each mask has even weight on $J$. For a unit $a$ this follows by permutation from the odd positions, numbering $\lfloor(3q+1)/4\rfloor-\lfloor(q+1)/4\rfloor-1$, even. For $3\mid a$ each folded nonzero residue modulo $q$ occurs twice. Finally $B_q=1$ on $J$ of even size. Thus we may complement. A proper nonempty prefix yields one of the lists
$$
 \begin{array}{ll}
 \text{lower:}&1\le x\le T<q,\quad 3\nmid x,\\
 \text{upper:}&1\le x\le T<q,\quad x\text{ odd},\quad 3\nmid x .
 \end{array}
$$
Use the prefix itself up through $q$. For cuts beyond $q$, use the suffix and put $x=N-2j$, replacing the multiplier by $-a/2$. This preserves the tests since signs of multipliers do not matter and the constant mask stays constant. Take $T$ equal to the largest retained entry.

For $x<q$,
$$
 B_{1/2}(x)+B_{3/2}(x)=x\bmod2 .
$$
Indeed even $x$ and $3x$ halve directly, while odd ones use the distances $(N-x)/2,(N-3x)/2$. Since $B_1(x)=x\bmod2$, (1) gives $E\chi(2)=0$. On either list $B_q=1$ forces $E\chi(-1)$ to equal the length parity.

## 2. Detect a complete pair with one mask

For a list of even size $2b>0$ all the required sums vanish. Put $B=2^{v_2(b)}$. For any power $D\ge2$ of two choose $cN\equiv1\bmod 2D$. By the [inverse-power formula](two-masks.md#1-why-inverse-powers-of-two-help),
$$
 B_{1/D}(x)=\left\lfloor\frac{cx+D/2-1}{D}\right\rfloor\bmod2,\qquad 0<x<N .
$$

**Lower.** The list consists of $3i+1,3i+2$ for $0\le i<b$. For $B=1$ its $B_1$ sum is odd. Otherwise take $D=B$. On a block of $B$ pairs each progression in the floor numerator gives all residues modulo $B$. On the first block the floor sum is
$$
 \big(3cB^2+2B(B/2-1)-B(B-1)\big)/B=3cB-1 .
$$
Translating by $3B$ adds an even total. With an odd number of blocks this is odd, a contradiction.

**Upper.** The list consists of $6i+1,6i+5$ for $0\le i<b$. Take $D=4B$. Reflect the second progression to obtain $6i+1$ for $-b\le i<b$. The floor parity is unchanged by reflection on odd arguments, since no numerator before the shift is $D/2\bmod D$. In each block of $2B$ positions the shifted numerators run through the even residues modulo $4B$. For $-B\le i<B$ the sum of the arguments is $-4B$, and the shifts add exactly the sum of the even residues. Thus the floor sum is $-c$. Translating by $2B$ indices preserves its parity. Since $b/B$ is odd we again get an odd total.

## 3. Make the return impossible by doubling

There remains a list with odd size. Thus $E=1$, $\chi(-1)=1$, $\chi(2)=0$, so $q\equiv7\bmod8$. Write $y=T/q$. For even multipliers $a$ the parity $B_a(x)$ is that of the nearest integer to $ax/(3q)$. It changes at
$$
              x/q=s_i=3i/(2a),\qquad i>0\text{ odd},\quad 3i<2a.
$$
Each threshold below $y$ adds one to the sum if the number of retained positions above it is odd. The **active** thresholds are determined by
$$
                     \text{lower: }\lfloor qs_i\rfloor\not\equiv1\bmod3,\qquad\text{upper: }\lfloor qs_i\rfloor\bmod6\in\{0,5\}. \tag{2}
$$
Indeed on the lower list the number through an integer $l$ is $l-\lfloor l/3\rfloor$. On the upper list only residues one and five modulo six occur. In both cases an even number up through the threshold is required for an odd number above it. Ties are impossible because the denominator is even.

With $a=2$ the only threshold is $3/4$. The required one forces $y>3/4$. For $a=6$ both $1/4,3/4$ lie below $y$. If $q\equiv7\bmod24$, only the latter is active, impossible. Hence $q\equiv-1\bmod24$.

**Lower list.** Suppose for a power of two $m\ge4$ we have
$$
               q+1=3mw,\qquad y>1-1/m .
$$
This holds at $m=4$. Test $a=3m$. Its thresholds are $i/(2m)$ for odd $i<2m$. Only the very last could be missing. Indeed
$$
 \left\lfloor qi/(2m)\right\rfloor=\left\lfloor3wi/2-i/(2m)\right\rfloor.
$$

For even $w$ every threshold is active. For odd $w$ exactly the upper half are active, since the residues are one below the midpoint and zero above it. Either way the total is even and the last is active. The required zero forces $y>1-1/(2m)$.

Now test $a=m$. Every threshold $3i/(2m)<1$ is below $y$. If $w$ were odd, the same floor calculation with $3i$ in place of $i$ would count exactly the odd $i$ with $m<3i<2m$. They pair under $i\mapsto m-i$ without fixed points since $4\mid m$. But (1) requires one. Thus $w$ is even. We have recovered both hypotheses with $2m$ replacing $m$, impossible indefinitely.

**Upper list.** Start instead with $q+1=6mw$ and the same inequality at $m=4$. For every odd $i<2m$ we have $\lfloor qi/(2m)\rfloor=3wi-1$. If $w$ is odd this is two modulo six, so no threshold even of the form $3i/(2m)$ is active. This contradicts the required one for $a=m$. Thus $w$ is even. Every threshold for $a=3m$ is now active. Since all but the last are already below $y$ and the total is even, the last is below $y$ too. This doubles $m$ again and proves the sign theorem.

For the lower list at $q=47$ the odd case would start with $q+1=3\cdot4\cdot4$. The tests force successively $y>7/8,15/16,31/32$. At $m=16$ they would also require the final quotient $1$ to be even.

## 4. Why a missing prime would give (1)

Use $\eta_i=\zeta_N^i+\zeta_N^{-i}$ in $K=\mathbb Q(\zeta_N)^+$ and $D=P^2-2Q-sQ\eta_1$. Its norm is the homogeneous cyclotomic factor at $n$. At failure all valuations are even except possibly at one prime of $K$ over $q$, with parity $E$. Here is the [primitive factor argument](comparison.md) in this setting. At a rational prime $\ell$ of the norm, the ratio of the reduced roots has order $n/\ell^{v_\ell(n)}$, by reduction of the cyclotomic polynomial. Neither root vanishes, since a prime dividing $Q$ cannot divide the norm. The order divides $\ell-1$ or $\ell+1$ by Frobenius. This excludes $\ell=2,3$ since $q\ge7$. For $\ell\ne q$ the order is therefore $n$, giving distinct reduced roots and first occurrence at $n$. Its valuation in the norm equals that in $U_n$, since no proper divisor factor contributes. This is even by failure. At any prime dividing $D$ the trace $\eta_1$ is prescribed in the prime field, since $Q$ is coprime to the norm. As $\mathbb Z[\eta_1]$ is the ring of integers, there is exactly one such prime above that rational prime, of degree one.


As in [the prime case](two-masks.md#4-implications-for-lucas-sequences), $D$ is a signed square modulo four. For $4\mid Q$ it is one, and for even $P$ it is $-Q(2+s\eta_1)$, using $2+\eta_1=\eta_{1/2}^2$ and $2-\eta_1\equiv-(2+\eta_1)\bmod4$. Adjust the overall sign and pair with the unit $\eta_{a/2}$ by Hilbert reciprocity. It is a unit since $1+\zeta_N^a$ is one for nontrivial odd order. The dyadic symbols vanish by unramifiedness. At $q$ the root of unity reduces to order three, giving exactly $-1$ or $2$ as in (1). The remaining odd symbols vanish by even valuation. At infinity the unit has sign bit $B_a(j)$, while $D=sQ(z-\eta_1)$ gives a prefix up to complement. This proves (1).

The extreme traces occur at $1,(N-1)/2$. Equality with either trace contradicts nontorsion. The stated sufficient estimate for fixed coefficients follows as in [the prime case](two-masks.md#4-implications-for-lucas-sequences) from $\sin\theta,\cos\theta\ge1/(2\sqrt Q)$ for $\theta=\arccos(|P|/(2\sqrt Q))$.

## 5. Unbounded exponents, including both odd coefficients

Take $q\ge11$ prime and an index $2^e3^a q^b$ with $a,b\ge1$, $e\ge0$. Use $n=3q$ if $e=0$, otherwise $6q$, and let $t$ be the original index divided by $n$. Apply the criterion with
$$
  P'=V_t=\alpha^t+\beta^t,\qquad Q'=Q^t,\qquad
  z'=s\big(V_t^2/Q^t-2\big).
$$
By [sampling](index-reduction.md#what-changes-under-sampling), a witness lifts with its valuation unchanged because every prime of $t$ divides $n$.

For $a\ge2$ **every coefficient parity is allowed**. If $Q$ is even then $4\mid Q'$. If $Q$ is odd, $V_{3j}=V_j^3-3Q^j V_j$ is even, and $3\mid t$. Thus the interior condition on $z'$ suffices. For fixed $P,Q$ with nonreal roots and fixed $t$ the two omitted angular intervals shrink with $q$. Varying $t$ also changes the angle, so this does not settle arbitrary exponents without a test.

See the [Lean proofs of the threshold steps](third-step.md), [finite audit](audit_edge3.py) and [full-block limitation](unit-blocks.md). The arithmetic application and the entire sign theorem have not been formalized end to end. The single excluded residue class modulo three is crucial in this proof. The analogous shifted sign patterns and general odd conductors remain open by this method.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, verification and writing.
