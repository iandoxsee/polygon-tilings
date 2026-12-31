# From a pair of trace forms to the Lucas coefficient test

**Proof draft for independent review.** Start with [the square criterion](square-criterion.md). For coprime $P,Q$ with $\Delta=P^2-4Q>0$ and $4\mid Q$, failure at $n>3$ forces the absolute final factor to be a square coprime to $n$. How can we exclude such squares?

When $v_2(Q)=2$ or $3$, [the split-factor argument](split-four.md) produces ratios $r$ that are totally positive and have even valuations. We give a second derivation of its parity test. The idea is to compare two integer quadratic forms that look identical modulo two. Their real signatures constrain how much their norms can differ modulo four. Running this comparison twice removes an unknown trace multiplier. The numerical cutoffs stay the same.

![With S to the fourth equal to minus one, squaring one plus S squared gives twice S squared. Halving before reduction retains the middle coefficient.](lattice-digit.svg)

## 1. The integral comparison

Let $B,H$ be symmetric unimodular integer matrices of the same size and signature. Suppose their bilinear forms have been identified modulo two. In matching bases let $y$ be any integral lift of the vector dual under $B$ to
$$
       x \longmapsto (x^t H x-x^t B x)/2\bmod 2 .
$$
This is linear by the pairing congruence. **Then $y^t B y\equiv 0\bmod 4$.** Equivalently, the hypotheses on the matrices are entrywise equality modulo two and $H_{jj}\equiv B_{jj}+2(By)_j\bmod4$. Unimodularity makes the dual unique modulo two.

Here is the proof implemented in [LatticeCompare](LatticeCompare.lean) and [LatticeLift](LatticeLift.lean). Write $s=y^tBy$. We can arrange $s\ge0$ by adjoining a positive unit line to both forms and taking the extra coordinate $2s$ in $y$. This adds $4s^2$ without changing the desired congruence. Set $z=By$ and $D=B+2zz^t$. Then $D$ and $H$ agree modulo two with matching diagonals modulo four. They can be made equal entrywise modulo four by changing the basis of $H$. Indeed $(D-H)/2\bmod2$ is symmetric with zero diagonal, hence $U+U^t$ for a strictly upper triangular $U$. Lift $I+2H^{-1}U\bmod4$ by products of integral elementary shears and diagonal sign changes. Multiplication adds these corrections modulo four. If one starts with a specified identification modulo two, it too lifts to a unimodular basis change by elimination over the binary field.

We have $\det D=\det B(1+2s)$ and $z^t\operatorname{adj}(D)z=\det B\cdot s$ by the determinant lemma and $Dy=(1+2s)z$. The signature of $D$ is unchanged, as witnessed by the real congruence using $I+c\,yz^t$ with $c=2/(1+\sqrt{1+2s})$. Since $\det H=\det B=\pm1$, the congruence of determinants forces $s$ even. Apply the project's [integral matrix reciprocity theorem](../../lean/FirstPrimes/IntegralQR.lean) to $D$ with vector $z$ and the transformed $H$ with zero vector. The required coprimality follows from $\gcd(s,1+2s)=1$ and unimodularity of $H$. Equal inertia cancels the signature factors, giving
$$
   1=\left(\frac{\det B\cdot s}{1+2s}\right)
    =\left(\frac{-2}{1+2s}\right)=(-1)^{s/2}.
$$
Here $s\equiv-2s^2\bmod(1+2s)$ and the denominator is 1 modulo four. This proves the assertion, including the trivial case $s=0$.

## 2. Why cyclotomic ratios yield these matrices

Use $S,t,e,M,L,K$ from [§2 of the draft](split-four.md). In particular $e$ is a power of two at least four, $S$ has order $2e$, $t$ has odd order $M>1$, $L=\mathbb Q(S,t)$ and $K$ is its maximal real subfield. Put $O=\mathcal O_K$. Let
$$
   r=A_{l,j}/A_{l',j'}=1+2m,\qquad
   A_{l,j}=1+2c(Z+\epsilon Z^{-1}),\qquad Z=S^l z^j .
$$
The element $m$ is integral at two. We assume here that $r$ is totally positive with even valuations everywhere finite. The earlier valuation argument for these ratios simplifies because the [new reduction](SampleComplete.lean) excludes all primes of $n$ from $C_n$ under failure.

By the cyclotomic integer ring theorem, $O=\mathbb Z[\theta]$ for $\theta=\zeta+\zeta^{-1}$ with $\zeta$ primitive of order $2eM$. Indeed $\mathbb Z[\zeta]=\mathbb Z[\theta]+\zeta\mathbb Z[\theta]$ and invariance kills the second coefficient. Let $\lambda_0$ extract the top coefficient in the power basis, extended rationally. Its product pairing is unimodular by the ones on the antidiagonal and zero entries before it. Write $rO=I^2$ for a fractional ideal $I$, possible by even valuations. For each global real unit $v$ compare
$$
 B_v(x,y)=\lambda_0(vxy)\text{ on }O,\qquad
 H_v(x,y)=\lambda_0(vrxy)\text{ on }I^{-1}.
$$
The $\lambda_0$-dual of an invertible ideal $J$ is $J^{-1}$, since integrality on $xJ=xJO$ means $xJ\subset O$. Thus both forms are integral unimodular, even if $I$ is nonprincipal. Over the reals each embedding contributes one diagonal entry, multiplied by a positive number in the second form. At two $I$ is locally trivial, so the two underlying modules agree modulo four. Their forms agree modulo two. By §1 the dual vector $Y_v$ to $x\mapsto\lambda_0(vm x^2)\bmod 2$ satisfies
$$
                \lambda_0(vY_v^2)=0\bmod4.                         \tag{A}
$$

## 3. Recovering the digit

Work first modulo eight in $\mathcal O_L$, using the presentation
$$
 T=(\mathbb Z/8)[t]/\Phi_M(t),\qquad R_8=T[S]/(S^e+1).
$$
The cyclotomic description follows from coprimality of the conductors and equality of ranks. Write $\Lambda$ for the trace from $T$ of the constant coefficient in $S$. It is conjugation invariant. Its product pairing is perfect by separability at two of the odd level and the signed permutation matrix for constant coefficients. Let $\eta=t/(1+t)$, so $\eta+\bar\eta=1$. On $O/8O$ put $\lambda(a)=\Lambda(\eta a)$. For arbitrary $w$ we have $\Lambda(w)=\lambda(w+\bar w)$. This proves perfectness on the real part too, since an annihilator there annihilates the whole ring under $\Lambda$. Here $O/8O$ embeds by integrality, and a fixed class lifts to a real one by tracing any lift multiplied by $\eta$. Thus $\lambda_0(a)=\lambda(ha)$ for a fixed unit $h$ modulo eight by perfectness of the two pairings.

Reduce now to $R=k[S]/(S^e-1)$, with $k=T/2T$ a product of finite fields. Write $W=hv$, $b=e/2$, $i=S^b$ and $Y=Y_v$. For every $x\in R$,
$$
       \Lambda(WYx)=\Lambda(Wm x^2).
$$
Indeed apply the defining duality to $x+\bar x$, using Frobenius. Put $w=Wm=\sum_j w_j S^j$. Testing on $d S^{-j}$ for all $d\in k$ determines the coefficient of $WY$ at $j$ as $\sqrt{w_{2j\bmod e}}$ by the perfect trace pairing and trace invariance under squaring. Hence
$$
    WY=(1+i)Z,\qquad Z=\sum_{0\le j<b}\sqrt{w_{2j}}S^j.
$$
The equation is modulo two. Lift it before squaring. Changing the lift by twice any element changes its square by a multiple of four. Since $i^2=-1$ upstairs, $(1+i)^2=2i$, giving
$$
      WY^2/2=i W^{-1} Z^2=i W^{-1}(w+\delta w)\pmod 2 ,
      \qquad \delta=S\,d/dS .
$$
Halving identifies $2R_4$ with $R$, where $R_4=R_8/4R_8$. The derivation is well-defined because $e$ is even. It selects the odd exponents, so $w+\delta w$ selects the even ones.

Apply (A) for $v=1,V$ and add the resulting bits. The multiplier $h$ and the derivative of $m$ cancel by the product rule, leaving
$$
                  \Lambda(\eta\, i\, m\,\delta V/V)=0 .
$$
The ratio digit $m$ reduces to $d+\bar d$ with $d=c(Z_1-Z_2)$ for the two original roots $Z_1,Z_2$. The element $i\,\delta V/V$ is fixed by conjugation since in characteristic two the derivation commutes with inversion of the generator. Thus the last equation is $\Lambda(i\,d\,\delta V/V)=0$. This is a **single** middle-coefficient test over all the primitive roots $t$. Conjugate pairs have not been counted twice.

For $V=t^{-1/2}(1-St^2)/(1-St)$ the logarithmic derivative is $St^2/(1+St^2)+St/(1+St)$. For $V'=S^{-1}(1-S^3t)/(1-St)$ it is $1+S^3t/(1+S^3t)+St/(1+St)$. These are precisely the ordinary and alternate tests of the draft. The trace on $k$ enumerates the primitive $M$th roots once because $\Phi_M$ is separable modulo two. No inversion of $m$ or $c$ is needed.

## What Lean proves and what remains

[**FirstPrimes.LatticeRows.no_pairs**](LatticeEnd.lean) proves that the matrix data cannot exist for all pairs of allowed inputs at the four-family thresholds. It uses the [matrix comparison](LatticeLift.lean), [modulo-eight calculation](LatticeDigit.lean), [duality](LatticeTransfer.lean), [trace descent](LatticeBridge.lean), [coordinate maps](LatticeRows.lean) and [cyclic division](CyclicExtraction.lean). For $Q=4u^2,12u^2$ the thresholds in this argument are 13, for $Q=8u^2,24u^2$ they are 25, with $u$ odd. The auxiliary comparison in [LatticeRows](LatticeRows.lean) using a single product equal to the full-field input has a different hypothesis. The matrix route uses the relative trace as above.

**The arithmetic construction remains open in Lean.** One must obtain the even valuations and real signs of §2 for the actual factors, build the two ideal lattices, verify the coordinate and conjugation identities of §3, identify the reductions of $c$ and the test units, and supply the resulting data to the theorem. In the code the lift ring can be the integers modulo eight in $L$, the functional on it is $\Lambda(hv\cdot)$, and the argument multiplied into the norm is $\eta$. Simply tracing the real norm directly from $L$ would lose the bit. Neither a clean axiom report nor a proof of the abstract contradiction supplies these objects.

Run [verify_lattice.sh](verify_lattice.sh) for the Lean checks. The independent [Python calculation](audit_lattice.py) solves the dual equation by binary Gaussian elimination, then computes lifted norms in a ring modulo four with $t^2+t+1=0$. It checks all 2,304 triples of unit weights, unit twists and arbitrary digits at $e=2$, then 420 deterministic cases each at $e=4,8,16$ including both test units. This is a check of the identity, without an assumption of global vanishing. Ian Doxsee used Astra 6.3 extensively for the research, exposition and code.
