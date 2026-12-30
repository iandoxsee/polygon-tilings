# A largest-prime bound for both signs of the discriminant

**Proof draft for independent review.** Let $P,Q$ be fixed coprime nonzero integers whose characteristic roots have nontorsion ratio. For $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$ call $n$ a failure if no prime outside $P^2-4Q$ first divides $U$ there with odd valuation. Put $q=P^+(n)$, the largest prime dividing $n$, $m=\operatorname{rad}(n)$ and $t=n/m$.

**Claim.** At every failure with $n>1$,
$$
        \frac{t}{\varphi(m)}\ll_{P,Q}
                        \frac{q^2}{(\log q)^2}.                 \tag{1}
$$
Consequently every sufficiently large $n$ where each prime occurs at least twice and the largest at least **four** times has a witness. In particular this holds for all sufficiently large fourth-full numbers, including all fourth powers. There is no bound on the number of primes or their exponents. The threshold depends on the sequence.

![Comparing the obstruction with repetition at the largest prime](fourth-full.svg)

For example, if $n=Hq^a$, $(H,q)=1$, $a\ge4$, and $H$ is squareful, then
$$
 \frac{t}{\varphi(m)}
 =\frac{q^{a-1}}{q-1}\frac{H}{\operatorname{rad}(H)\varphi(\operatorname{rad}(H))}
 \ge q^2 .
$$
Thus (1) bounds $q$ at failures, leaving finitely many indices by [fixed-support finiteness](free-prime.md). More generally the same holds if the product of the primes appearing exactly once in $H$ is $o((\log q)^2)$ as $q$ grows.

## Why one component suffices

Real roots are already covered by [the squareful estimate](squareful-real.md). For nonreal roots the [previous estimate](squareful-complex.md) treats even $PQ$ or $3\mid t$. It remains to handle odd $P,Q$ with nonreal roots. Argue along a sequence of failures violating (1) by an unbounded factor, passing to a subsequence on which this factor tends to infinity. Necessarily $q\to\infty$. The [one odd prime result](mixed-binary.md) handles indices with exactly one odd prime. Powers of two are covered by fixed-support finiteness. At the others the [quartic reduction](quartic-return.md) forces $q\equiv-1\bmod24$ and $q^2\mid n$ because $t/\varphi(m)$ tends to infinity.

Use [the detected component proof, §§1–2](one-character.md#1-a-component-detected-by-a-single-unit). With $d=(q-1)/2$, it gives a nontrivial simple component $V$ of the binary group algebra of the cyclic group $G$ of order $d$. Every vector of $V$ indexes an even subset with a square product. The component is a field of size $N$ and the image of $G$ in its scalar group has odd order $b\mid d$.

If any prime $\ell\mid Q$ acts nontrivially on $V$, [§4](one-character.md#4-one-good-coefficient-prime-is-enough-at-a-larger-threshold) already bounds $t/\varphi(m)$. Otherwise each $\ell$ has order in $G$ dividing $d/b$, the kernel size. Fix one such prime. Then
$$
        q\mid\ell^{d/b}\pm1,\qquad
        b\le\frac{d\log\ell}{\log(q-1)}.                         \tag{2}
$$
This elementary size bound is where we gain the logarithmic factor.

For clarity the only other estimate needed is $t\ll_{P,Q} b^2\varphi(m)$. This follows from the sign average in [§5](one-character.md#5-a-necessary-mersenne-divisor-at-a-cube-full-failure), independently of the cube-full hypothesis there. Here are the details.

Use compatible equivariant roots as in that section. For each $S\in V$ write $M(S)$ for the mean of the signs on the small places, with the normalized height weights. The weights of the coefficient primes are $\rho_\ell=v_\ell(Q)\log\ell/\log Q$. Over each such prime the contribution divided by $\rho_\ell$ is an average of the characters in one orbit on $V^*$, of size one for the trivial character and $b$ otherwise. In particular $M(0)=1$. If a trivial character occurs, averaging over all $S$ gives at least $\min\rho_\ell>0$. For unbounded $N$ this yields a fixed positive bias on a nonzero input. For bounded $N$, every nonzero $S$ gives a nonzero bias bounded away from zero since each signed sum has an odd number of terms and different prime logarithms are rationally independent.

Otherwise group the weights by orbit, calling their totals $a_i$. Orthogonality gives
$$
 \sum_{S\ne0} M(S)^2=\frac{N}{b}\sum_i a_i^2-1.
$$
Write $R$ for the left side, $A=\sum_i a_i^2$, $w=\omega(Q)$ and $u=(N-1)/b$. There are $u$ available nonzero orbits, and at most $w$ used. Cauchy gives $uA\ge1$ and $wA\ge1$. Thus
$$
         wbR=wA+wb(uA-1)\ge1,\qquad
         wbR=(1+ub)wA-wb\ge1+(u-w)b.
$$
Multiply the first inequality by $wb-1$ and add the second to obtain $(wb)^2 R\ge ub$. Over the $ub$ nonzero inputs some $|M(S)|$ is therefore at least $1/(wb)$. [OrbitBias.lean](OrbitBias.lean) proves this implication with the orthogonality identity and Cauchy bounds as hypotheses.

Choose the global sign making the bias positive. The selected set is proper since $d$ is odd. The [uniform Padé estimate](odd-return.md#4-uniform-height-estimate) costs at most a constant times its degree divided by the bias squared, giving $t\ll_{P,Q} b^2\varphi(m)$. This and (2) contradict the choice of sequence.

**A refinement.** In this argument the exponent 2 on $\log q$ in (1) can be replaced by $2\omega(|Q|)$ when $|Q|>1$. Indeed all products of powers of coefficient primes up to $\sqrt{q-1}$ lie in the kernel. At least a constant times $(\log q)^{\omega(|Q|)}$ such products are distinct by taking each exponent between zero and $\lfloor\log(q-1)/(2\log|Q|)\rfloor$. They remain distinct modulo $q$ even up to sign. This strengthens (2) accordingly.

**Limits.** When the largest prime occurs three times the lower estimate in the example drops by a factor $q$. The [Mersenne divisor constraint](one-character.md#5-a-necessary-mersenne-divisor-at-a-cube-full-failure) narrows that case but does not close it. No explicit last failure or unrestricted squarefree result follows. The proof relies on the linked arithmetic and approximation drafts, and has no end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs and verification.


Run **lean -DwarningAsError=true OrbitBias.lean** in the project environment. See the [axiom log](orbit-bias.txt) and the [finite checks](audit_component.py).
