# A sign test without the power-of-two hypothesis

**Proof draft and computational question.** Keep the setting of [the quadratic extension](sign-extension.md) with $Q\equiv2\bmod4$, negative discriminant and $n=N$ or $2N$ for odd nonsquarefree $N$ with at least two distinct prime factors. Let $m=\operatorname{rad}N=Mq$ where $q$ is the largest prime. Here we impose **no condition on the order of two**. A witness is a prime outside the discriminant first dividing the Lucas sequence at $n$ and occurring there to odd order.

In a cyclic group of size $q-1$ the projection identifying opposite elements can forget crucial information. We can recover it by counting just **one** sign from each opposite pair. At $q=29$ this distinguishes two patterns giving exactly the same projected data.

![Two different lifts of the same sign pattern at 29.](oriented.svg)

## 1. The actual list of signs

For $0\le K\le(m-1)/2$ form a subset $T_K$ of $\mathbb F_q^\times$ by toggling the residue
$$
 (-1)^j j\bmod q\qquad\text{for each } K< j\le(m-1)/2,\qquad (j,m)=1 .
$$
Toggling twice cancels. Put $C_K(a)=|T_K\cap aT_K|\bmod2$. If a witness is absent and $k$ is the original sign cutoff, then at $K=\min(k\bmod m,m-1-(k\bmod m))$ one must have
$$
 C_K(a)=C_K(ab^2)\qquad(a,b\in\mathbb F_q^\times). \tag{1}
$$
In other words the overlap parity depends at most on whether the multiplier is a square.

To see the extra information, choose the positive imaginary square root for $\lambda$ in [§1 of the extension proof](sign-extension.md#1-the-larger-real-field), and take $u=(N+1)/2$. At an embedding indexed by $j$, the element $X$ there becomes
$$
 2i\sin(2\pi uj/N)=2i(-1)^j\sin(\pi j/N).
$$
For $0<j<N/2$ one of $W(j),W(-j)$ is positive. Their product is $A(j)/R$. In the odd case $R=\Delta<0$ and the negative signs of $A$ are a prefix. In the doubled case $R=P^2>0$ and the negative signs of $A$ are a suffix. Thus in **both** cases the product is negative exactly above the cutoff. The negative embedding then has index $(-1)^j j$. This proves the rule with the original upper bound $N/2$ and cutoff $k$.

It remains to reduce to $m$. Within the first block of length $m$ the positions $j,m-j$ toggle the same residue, so each full block contributes zero and its final partial prefix folds by reflection. Moving a block forward negates the toggled residues. At the half block the pattern is unchanged by negation, since for any opposite residue pair modulo $q$ there are $\varphi(M)$ positions from that pair among the units below $m/2$, an even number. As $N/m$ is odd, the original suffix therefore gives $T_K$ up to simultaneous negation.

On taking the norm to $L_q$ the binary signs are summed on exactly these residue classes. For every $b$ the proof of [§§2–3](sign-extension.md#2-finite-places) gives zero autocorrelation for the sign vector of a conjugate quotient, here $T_K\mathbin{\triangle} bT_K$, taking the inverse automorphism if necessary. Expanding at multiplier $a$ gives $C_K(ab)+C_K(a/b)=0$. This is equivalent to (1). The power-of-two condition enters the earlier proof only **after** this step.

## 2. The missing implication

Let $Y_K$ be the binary projection of $T_K$ on the pairs $\{x,-x\}$. Since the full half block has zero projection, this is exactly the projected prefix in [the sign-fiber calculation](sign-fibers.md#2-two-lists-of-endpoints).

**Question.** For $q>M$ does (1) force $Y_K$ to be constant?

A positive answer would remove the modular condition from the [dominant-prime result](sign-extension.md#4-completing-the-witness-argument). In fact the constant would equal the old valuation bit by pairing with a nonsquare unit multiplier at $q$. The return calculation rules out constant one. Constant zero forces the end or midpoint by separated endpoints. The rest of that argument is independent of the modular condition. **Finite result.** The [computation](audit_oriented.py) answers the question affirmatively for every prime $5\le q\le200$ and every odd squarefree $1<M<q$. It checks 1,660 pairs and 7,108,746 prefix lengths with nonconstant projection. The program starts with the empty suffix and toggles one unit at a time, skipping nonunits because these never change the set. For a primitive root $b$, (1) is equivalent to zero autocorrelation of $T_K\mathbin{\triangle} bT_K$ since $b^2$ generates the squares. The overlap at the identity is automatically even for that difference, and opposite shifts have the same count. The test finds an odd overlap in every nonconstant case. Thus the witness conclusion for this range of $q>M$ follows independently of the power-of-two condition, conditional on the earlier arithmetic arguments. This computation does not prove the implication for arbitrary primes.

## 3. Why the projected data alone fall short

Take $M=17,q=29,K=82$. In the cyclic order given by the primitive root 2, write binary vectors as polynomials modulo $Z^{28}-1$. Consider the artificial vector
$$
 B(Z)=(Z+1)^2(Z^3+Z+1)^4(Z^3+Z^2+1).
$$
The cubic factors are reciprocal and their product times $Z+1$ is $Z^7+1$. Consequently $B(Z)B(Z^{-1})=0$ modulo $(Z^7+1)^4=Z^{28}-1$. Even the original vector has zero autocorrelation, hence so does every conjugate difference. Its projection modulo $Z^{14}-1$ has support at exponents
$$
 0,1,2,5,7,8,9,12 .
$$
The corresponding least absolute residues are exactly the support of $Y_{82}$, namely $1,2,3,4,5,7,10,12$. This projected pattern is orthogonal to all the translates of the sine-unit signatures at 29, as the [direct check](audit_oriented.py) verifies. It is the exceptional projection also seen in [the two-interval calculation](mixed_rigidity.md#6-checks-and-limits).

The actual lift instead has
$$
 T_{82}=\{1,2,8,10,11,12,14,15,18,21,22,24,25,26\}.
$$
It gives $C_{82}(1)=0$ and $C_{82}(4)=1$. This violates (1) because 4 is a square. Thus the artificial vector refutes a purely algebraic strengthening, while the actual cutoff is excluded. Neither example is a counterexample to the Lucas conjecture.

## 4. What Lean checks

[**CyclicSigns.lean**](CyclicSigns.lean) verifies the earlier projection implication under its power-of-two hypothesis for all lengths $D=2^{b+1}e$ with $e$ odd and $e\mid 2^j+1$. It starts from
$$
 Z^D-1 \mid P(Z)P(Z^{D-1})
$$
over the binary field and concludes $Z^{D/2}-1\mid P(Z)$. This is the polynomial form of zero projection. Instead of using roots in an algebraic closure, Lean strips one factor $Z^e-1$ at a time. Substitution $Z\mapsto Z^{D-1}$ acts modulo this factor as a Frobenius power. Its image of the factor is squarefree because $e(D-1)$ is odd.

~~~sh
bash verify_cyclic_signs.sh | diff - cyclic-signs-lean.txt
python3 -B audit_oriented.py
~~~

The theorem uses only the standard Lean axioms in [the verification log](cyclic-signs-lean.txt). The link to the arithmetic signs, the example and the finite search are outside the formalization. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, experiments and formalization. No claim of priority is made.
