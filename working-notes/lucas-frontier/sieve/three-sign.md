# A factor of three fixes the sign

**Proof draft for independent review.** Fix coprime nonzero integers $P,Q$ with $P^2>4Q$. Set $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$. Put $m=\operatorname{rad}(n)$ and $t=n/m$. We claim that **every sufficiently large** $n$ with
$$
                 3\mid n,\qquad 2t\ge\varphi(m)
$$
has a prime outside $P^2-4Q$ first dividing $U$ there and occurring to odd order. The cutoff can depend on $P,Q$. In particular this includes $3p^2$ and $6p^2$ for all sufficiently large primes $p$.

![How the squareful bound, sparse products and local sign tests work together](three-sign.svg)

The [sparse product bound, §5](sparse-products.md#5-the-test-at-half-the-previous-threshold) leaves only three possible coefficient pairs $(|P|,Q)$ for infinitely many failures at this height. Here we give one argument for all three. It turns a question about the **positive** square root of an integer into a question about the norm of an element of an imaginary quadratic field. The cube root of unity in the index supplies that field.

A consequence is that every sufficiently late real-root failure must contain a prime **at least five** occurring exactly once. Indeed if the primes occurring once have product $u$ dividing 6, write $m=uh$. Then $t\ge h\ge\varphi(h)$, so the [previous threshold](squareful-real.md) suffices for $u=1,2$, and the new one for $u=3,6$.

## 1. Which sign do we need?

Take $P>0$ by alternating signs. Let $a>b$ be the roots of $X^2-PX+Q$, with $a>|b|$. Suppose failures persist along an unbounded sequence for one of
$$
                         (8,3),\qquad(8,-3),\qquad(10,3).
$$
Write $n=2^e3^f s$ with $f\ge1$ and $(s,6)=1$. We may assume $s>1$ by [fixed-support finiteness](free-prime.md). The [return theorem](return-rank.md) forces
$$
                    \Phi_n(a,b)=y^2,\qquad y>0,
$$
with every prime dividing $y$ prime to $6s$ and of exact reduced order $n$ for $a/b$. Indeed there are at least two odd index primes and a return is excluded.

We will prove $y\equiv1\bmod3$. This selects the positive series at the only contributing finite prime in the [whole-polynomial comparison](reciprocal.md#1-align-the-signs). At the small and large ends for $(b/a)^t$ the roots of the normalized polynomial are $y/a^{\varphi(n)/2}$ and $y/b^{\varphi(n)/2}$. At three the relevant denominator is a unit raised to an even power, hence one modulo three. At infinity both signs are positive, again because $\varphi(n)/2$ is even. With total matching weight two, §§1–4 of that comparison give $\limsup t\log_2(a)/\varphi(m)\le1/4$. This contradicts $t/\varphi(m)\ge1/2$ since $a>\sqrt2$.

## 2. The norm identity

Let $l=2^{\max(e-1,0)}3^{f-1}$, $\sigma=1$ for odd $n$ and $-1$ for even $n$. Put $w=\sigma(b/a)^l$, $j=\varphi(s)/2$, $\zeta=\exp(2\pi i/3)$ and
$$
         T=w\zeta+(w\zeta)^{-1},\qquad
         D=3^{lj}\psi_s(T),\qquad
         \Phi_s(Z)=Z^j\psi_s(Z+Z^{-1}).
$$
The last identity defines a monic integer polynomial by reciprocity. The element $T$ belongs to $K=\mathbb Q(\sqrt{-3(P^2-4Q)})$ since interchanging $a,b$ and simultaneously inverting $\zeta$ fixes it. Also $3^l T$ is integral since $ab=Q=\pm3$, so $D$ is integral.

Complex conjugation inverts $\zeta$. As $\Phi_s(w\zeta)\Phi_s(w\zeta^{-1})=\Phi_{3s}(w)$, we have
$$
 D\bar D=3^{2lj} w^{-2j}\Phi_{3s}(w)
          =a^{4lj}\Phi_{3s}(w)=\Phi_n(a,b)=y^2 .
$$
Here $\Phi_n(X)=\Phi_{3s}(\sigma X^l)$ follows by comparing primitive roots, including when $s$ has repeated factors. No prime over a divisor of $y$ divides both $D$ and $\bar D$. Otherwise both $w\zeta$ and $w\zeta^{-1}$ reduce to $s$-th roots of unity. Their quotient has order three, whereas $3\nmid s$. Thus the ideal $(D)$ is a square.

Since $D/y$ has norm one, write $D/y=z/\bar z$ by Hilbert 90. One can simply take $z=1+D/y$ unless $D/y=-1$, when any nonzero purely imaginary element works. It follows that
$$
             D=Xz^2,\qquad X\in\mathbb Q^\times,\qquad
             y=|X|N_{K/\mathbb Q}(z).
$$
The absolute value is essential. The norm of $z$ is positive.

## 3. Which rational factors can occur?

Outside ramified primes, $X$ has even valuation since $(D)$ is a square ideal. Absorb rational squares in $z$. Multiplying $X$ by the negative squarefree radicand of $K$ if necessary, and absorbing squares again, removes 3 from $X$ because that radicand is itself square in $K$. The field discriminants give the following list.

| $(P,Q)$ | Radicand | Discriminant | Possible absolute values of $X$ | After local test |
|---|---:|---:|---|---|
| $(8,3)$ | $-39$ | $-39$ | $1,13$ | $1,13$ |
| $(8,-3)$ | $-57$ | $-228$ | $1,2,19,38$ | $1,19$ |
| $(10,3)$ | $-66$ | $-264$ | $1,2,11,22$ | $1,22$ |

The special values $\psi_s(1)$ and $\psi_s(-1)$ are each $\pm1$. Indeed evaluate $\Phi_s$ at a primitive sixth or third root $\xi$. In $\prod_{v\mid s}|\xi^v-1|^{\mu(s/v)}$ every modulus is the same since $(s,6)=1$, and the exponents sum to zero. We need no relation between the two signs.

**At two for $(8,-3)$.** The completion is $\mathbb Q_2(i)$ since $57\equiv1\bmod8$. As $P$ is even and $Q$ odd, $a,b$ are units and $a\equiv b\bmod2$ in the larger field. Thus $w\equiv1$, $T\equiv-1$ and $D\equiv1\bmod2$. These congruences descend by integrality. If $X=2u$ for an odd unit $u$, then $(1+i)z$ is a unit and
$$
             D=-iu((1+i)z)^2\equiv i\bmod2 .
$$
Every unit of $\mathbb Z_2[i]$ squares to 1 modulo two and $i\ne1$ in that quotient. This excludes even $X$.

**At thirteen for $(10,3)$.** The roots $5\pm\sqrt{22}$ reduce to 8 and 2 in $\mathbb F_{13}$. Their ratio has order six. Hence $w$ reduces to a sixth root. Of the two primitive cube roots, choose one making $w\zeta\ne\pm1$. This is possible because their ratio has order three. The two choices are available independently of $\sqrt{22}$ because the real and imaginary quadratic fields are disjoint and 13 splits in each. Now $T$ reduces to $1$ or $-1$. Thus $D$ reduces to a nonzero square since $3$ and both signs are squares modulo 13. The relation $D=Xz^2$ forces $X$ to be a square there. This rules out $|X|=2,11$, both nonsquares.

Every remaining $|X|$ is one modulo three. Since $3\nmid yX$, $z$ is a unit at the unique prime above three. Conjugation acts trivially on the residue field at this ramified prime, so its norm reduces to a nonzero square in $\mathbb F_3$, necessarily one. This proves $y\equiv1\bmod3$ and finishes the argument.

**Audit note.** A proposed identity relating the signs at $1$ and $-1$ failed at $s=121$, where both values are $-1$ despite $j$ being odd. The proof uses only their absolute values. The earlier four-conjugate approach has been replaced by this quadratic calculation. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, tests and writing. External review and a full formalization remain outstanding.

**Checks.** Run **python3 verify_three.py** with SymPy to compare 414 norms and local tests with independent recurrence evaluations, including repeated factors in $s$ and powers of two and three. [ModThirteen.lean](ModThirteen.lean) verifies the final finite step at 13 given the signed candidate list and the residue equation. Run **lean -DwarningAsError=true ModThirteen.lean**. The [axiom log](sparse-lean.txt) also includes the sign checks for the sparse product argument.
