# Three copies of the largest prime suffice on squareful indices

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$ such that the roots of $X^2-PX+Q$ have nontorsion ratio. In
$$
 U_0=0,\qquad U_1=1,\qquad U_{j+2}=P U_{j+1}-Q U_j
$$
a witness is a prime outside $P^2-4Q$ first dividing $U$ at the given index to odd order.

**Claim.** Every sufficiently large squareful index with at least three copies of its largest prime has a witness. In particular this includes **every sufficiently large cube**. There is no restriction on the number of primes or on the signs of the coefficients or discriminant. The threshold can depend on the sequence.

The [earlier result](fourth-full.md) required four copies of the largest prime. We previously reduced this to three [when the index shares a prime with the coefficient $Q$](inverse-orbit.md). Here we address the remaining obstruction by retaining the two factors interchanged by a quadratic involution.

![Two parity arguments for the same threshold](third-power.svg)

## A more precise bound

Write $q=P^+(n)$, $m=\operatorname{rad}(n)$, $t=n/m$ and $w=\omega(|Q|)$. At a failure with at least two odd prime factors, assume $8\mid n$ or some odd $p<q$ satisfies $p^2\mid n$.

Then
$$
                  \frac{t}{\varphi(m)}\ll_{P,Q}\frac{q}{(\log q)^w}.       \tag{1}
$$
This suffices for the claim. Indeed for squareful indices with $q^3\mid n$ the left side is at least $q$. The only coefficients needing the new argument have nonreal roots, hence $Q>1$. The [real estimate](squareful-real.md) covers real roots directly. The [one odd prime result](mixed-binary.md) covers the complex case with a single odd prime, and [fixed-support finiteness](free-prime.md) handles bounded $q$.

## 1. A common reduction

Suppose the ratio of the left side of (1) to the right-hand scale tends to infinity along failures. We may take $q\to\infty$. By the [real](squareful-real.md) and [complex](squareful-complex.md) estimates we need only consider nonreal roots, odd $P,Q$ and $3\nmid t$. By [the return reduction](quartic-return.md), $q\equiv-1\bmod24$ and $q^2\mid n$. Write $G=\mathbb F_q^\times/\{\pm1\}$, $d=(q-1)/2$, $A=\mathbb F_2[G]$, $I$ its augmentation ideal. Star inverts group elements. Use the products $D_S$ at conductor $q$ of [the original-angle proof](original-angle.md). Call a nontrivial field component of $A$ a square component if all its subsets give square products in $\mathbb Q(\zeta_q)^+$.

The [single-character argument](one-character.md) supplies such a component $V$ on which $f_2^+R_3^*$ survives, with notation as in [the two-sign comparison](odd-phase.md). Write $\chi$ for projection onto $V$. Here are the exact growth checks needed to use the preceding drafts outside the cube-full setting.

* For any square component let $b$ be the order of the scalar image of $G$. By [the sign argument](one-character.md#4-one-good-coefficient-prime-is-enough-at-a-larger-threshold), bounded $b$ is impossible and all coefficient primes must act trivially. Thus every such $b$ divides the **same** index $d/|\langle h_\ell:\ell\mid Q\rangle|\ll_Q q/(\log q)^w$, by [counting small products](fourth-full.md). In particular $t/(b\varphi(m))\to\infty$.
* The [orbit average](inverse-orbit.md#1-why-a-second-component-is-enough) therefore forces size $b+1=2^r$ and $b^2\gg_{P,Q}t/\varphi(m)$. Distinct Mersenne orders $b_1<b_2$ have least common multiple greater than $b_1^2$ by [the gcd calculation](one-character.md#5-a-necessary-mersenne-divisor-at-a-cube-full-failure), larger than their common upper index. Two different components with the same order give $(b+1)^2$ subsets in a common field of degree $b$, contradicting the Gram estimate in the orbit argument. Hence $V$ is unique.
* The [inverse-component argument](inverse-orbit.md#2-a-prime-of-the-index-supplies-the-inverse-component) now shows $\chi(h_p)\ne1$ for each odd $p\mid m/q$, and for $p=2$ if $2\mid t$. Indeed trivial action would make the inverse component a second square component. For $p=3$ use instead $(1+h_g)R_3^*=(1+h_3)R_g^*$ for a generator $g$, since $R_3^*$ survives. Thus a single factor of three is allowed. We use only these nontriviality statements when $2\parallel n$.

## 2. Two ways to get a contradiction

**If $8\nmid n$**, choose an odd $p<q$ occurring at least twice. The [second conductor argument](second-conductor.md) gives
$$
            \chi(f_{pj}^+)=\chi(h_p)\chi(f_j^+)
              \qquad(j\mid 2t/(pq)).
$$
Its proof needs only $pq\mid t$, $3\nmid t$ (so $p>3$), the nonvanishing just proved and $t/(b\varphi(m))\to\infty$ for the final contradiction. The cofactor $m/(pq)$ may be even or divisible by three, since the comparison permits both $1$ and $-1$ and its linear coefficient uses only squarefreeness. Now [the two-sign comparison](odd-phase.md) forces the same signature to vanish and to be nonzero. The new step is to compare the individual factors over a quadratic extension **before** multiplying them together. The two choices of sign see different endpoints.

**If $8\mid n$**, the needed sampling angle may vary with $n$. The [conductor $4q$ argument](four-q.md) keeps the sample fixed instead. It supplies twice the binary dimension with at most twice the field degree. This lowers the height cost from quadratic to linear in $b$, contradicting §1.

This proves (1) in the stated range. It does not cover all squareful indices. For instance on $n=p^2q^2$ the height ratio stays bounded as the primes grow. It gives no effective last failure or general solution of [Granville's question, §7](https://arxiv.org/abs/1212.6306).

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and audits. The [finite sign estimates](MersenneBias.lean) are formalized in part. The arithmetic and analytic arguments still require independent review.

## Reproducing the checks

Run `python3 audit_oddphase.py` and `python3 audit_four_q.py` (with SymPy). They check dyadic scalars, reversed sine rows, the two lifts and the paired-polynomial identity on finite examples. The [projected contradiction](OddPhase.lean) is checked in Lean 4.24 with `lean -DwarningAsError=true OddPhase.lean` in the project environment. Neither these tests nor the Lean statement independently establish the global reciprocity, class-field and approximation inputs.
