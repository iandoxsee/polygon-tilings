# Transferring the three-step test to the smaller prime

**Proof draft.** Let $p>20000$ and $q=cp+e$ be primes, $c>0$ even, $e=\pm1$ and $3\nmid c$. Assume either
* $p\le104976$, or
* $(p-1)/t_p\ge4$ for the [signature period](sparse-steps.md#2-the-period-from-a-single-prime).

No test is needed at $q$. The first condition uses a finite calculation **only at the smaller prime**. For instance $p=20011$ is eligible no matter how large the multiplier $c$ is, subject to the stated arithmetic conditions.

Use the coefficient assumptions of [the two-prime problem](unbounded.md). Then at every $2^a p^b q^d$, $a\ge0$, $b,d\ge1$, **failure of a witness requires odd old valuation at $q$**. In particular this proves the witness conclusion if $8\nmid c$. For $c=2\bmod4$ an odd old valuation is excluded by the return congruences in [the twice-prime proof](twice-neighbors.md#1-projections), requiring $8p$ or $4p$ to divide $q\pm1$. For $c=4\bmod8$ use the [mod-eight exclusion](fourfold.md#1-two-lengths-at-the-larger-prime), since $q=3,5\bmod8$. As usual those arguments apply after the preliminary real and small-stride cases.

**Idea.** A sine multiplier $jq+3$ has many changes over the full prefix. Deleting the multiples of $q$ cancels most of them. The remaining sum is itself a middle-third test, now at $p$ instead of $pq$.

![A small example of two translated sine tests](aligned-neighbors.svg)

## 1. Which endpoint at $p$?

Suppose failure with even old valuation in a remaining case. Use [the two projections](cubic-collision.md#1-two-projections-and-a-common-cutoff) and the sine comparison in [§1](unbounded.md#1-what-a-failure-would-give). For an integer $0\le K\le(pq-1)/2$ put
$$
          J=\lfloor K/q\rfloor,\qquad t=K\bmod p,\qquad h=(p-1)/2.
$$
The reduced word at $p$ vanishes by [all directions](six-symmetries.md#5-removing-the-test-at-small-primes-for-every-direction) in the finite range and by [six symmetries](six-symmetries.md) with equal steps otherwise, so $t=J$ or $p-1-J$. For every odd unit $u$ modulo $pq$ we have
$$
               \sum_{1\le x\le K,\ (x,pq)=1}\lfloor ux/(pq)\rfloor=0\bmod2.       \tag{1}
$$

Take $u=jq+b$ with $b=3$, and positive even $j$ nonzero modulo $p$ with $ej+b\ne0\bmod p$. Set $v=-1/j\bmod p$. Thus $v$ runs over all residues except $0,e/b$. The total of the base floors $\lfloor jx/p\rfloor$ is independent of $j$ modulo two. Indeed every complete block of nonzero residues has parity $(p-1)/2$ by pairing. The partial block through $t$ contributes the sum through $J$ up to a constant, by reflection. Deleting $x=q,2q,\ldots,Jq$ gives the same sum up to a constant, cancelling it.

Put $n=\lfloor bK/q\rfloor$. The additional terms in (1) count, for $1\le a\le n$, the units $x$ with
$$
                 aq/b<x\le K,\qquad x=va\bmod p.           \tag{2}
$$
Indeed these are exactly the crossed integral levels. Equality at the lower end can occur only for $q\mid x$. If $p\mid a$, (2) contributes zero. Otherwise put $y=va\bmod p$ in $1,\ldots,p-1$. Counting before deleting multiples of $q$ gives, up to constants independent of $v$,
$$
             [y\le t]+[y\le\lfloor aq/b\rfloor\bmod p].
$$
The deletion toggles this by $[\lfloor a/b\rfloor< (ey\bmod p)\le J]$.

The upper term $[y\le t]$ may have the wrong orientation for cancellation with the deletion. Replace $t$ in that term by $T=J$ for $e=1$ and $T=p-1-J$ for $e=-1$. This adds the correction
$$
 H(v)=\sum_{1\le a\le n,\ p\nmid a} W(va),\qquad
 W(y)=[y\le t]+[y\le T]\pmod2
$$
on nonzero residues represented in $1,\ldots,p-1$. Either $W$ is zero or it selects $J<y<p-J$. Thus **$H$ is even under negation**. This is enough to separate it from the next term.

## 2. A middle-third sum

Take $b=3$. Since $3\nmid c$ and $q$ is prime, $q=-e\bmod3$. We claim that with $n=\lfloor3K/q\rfloor$ the function
$$
            \sum_{1\le a\le n,\ 3\nmid a} B_3(ua)
           \quad\text{is constant for }u\in\mathbb F_p^\times,        \tag{4}
$$
where $B_3(x)=[p<3(x\bmod p)<2p]$.

Write $a=3i+s$, $0\le s<3$. For nonzero $y$ the adjusted upper term and deletion in §1 combine to $[y\le i]$ for $e=1$, or $[y\le p-1-i]$ for $e=-1$. For $s=0$ this cancels the lower term, since $y=p-i$ in the negative case would require $v=-1/3$. For $s=1,2$ put
$$
        C_s=(\lfloor sq/3\rfloor\bmod p)+(1-e)/2 .
$$
The remaining bit up to an additive constant is
$$
        [1\le (y-ei+(1-e)/2\bmod p)\le C_s].
$$
Indeed it counts the difference between two prefix lengths separated by $C_s$ modulo $p$: the forward interval from just after $i$ for $e=1$, or from $-i$ inclusive for $e=-1$. Wrapping through zero adds only a constant.

We have $3C_1=-e\bmod p$, $C_2=p-C_1$, using $q=-e\bmod3$. Replace the length $C_2$ interval by its complement, which adds $C_1$ to its argument and changes the bit by one. For both values of $s$ the resulting argument modulo $p$ is
$$
               (v-e/3)a+(3-e)/6 .
$$
The interval through $C_1$, translated by $-(3-e)/6$, is symmetric since $C_1+1=(3-e)/3\bmod p$. It is the middle third or its complement. Indeed solving $3C_1\equiv-e\bmod p$ gives $C_1\in\{m,2m+1\}$ when $p=3m+1$ and $C_1\in\{m+1,2m+1\}$ when $p=3m+2$. In each case these are the lengths of the middle third and its complement. A proper nonempty cyclic interval of given length has exactly one translate symmetric about zero, since twice its midpoint is fixed modulo the odd prime. Thus the bit equals $B_3((v-e/3)a)$ up to a constant. The possible term $p\mid a$ causes no variation. Write $G(u)$ for the left side of (4) and put $d=e/3\bmod p$. We have shown
$$
               H(v)+G(v-d)=\text{constant}\qquad(v\ne0,d).
$$
Both $H$ and $G$ are even. Comparing $v$ and $-v$ gives $G(v-d)=G(v+d)$ for $v\ne0,\pm d$, and at $v=0$ by evenness. These are exactly the edges of the cycle of step $2d$ with zero removed. The remaining path visits every nonzero residue. This proves (4) without having to decide which orientation occurs.

## 3. A rotation forces the endpoints

Put $R=\min(n\bmod p,p-1-(n\bmod p))$. Folding the sum and removing the multiples of three in (4) gives the word
$$
                     F(x)=f_R(x)+f_J(x/3)
$$
orthogonal up to a constant to all translates of $B_3$. If $s_g$ is the sine signature of an odd primitive root, then $s_g(3x)+s_g(x)=B_3(gx)+B_3(x)$ by the floor identity. Hence $F(x/3)+F(x)$ is orthogonal to all translates of $s_g$. The [boundary argument](boundary-rotation.md) with $d=3$ now gives $n=0$ or $3h+1$. Here $F$ selects precisely the nonmultiples of three through $n$ up to sign, excluding multiples of $p$ and counting modulo two.

## 4. Closing the argument

If $n=0$ then $J=0$ and $3K<q$. Otherwise $n=3h+1$ gives $J=h$ and $3((pq-1)-2K)<q$. Unless the full prefix is already empty or complete, the [short list](two-prime-map.md#the-explicit-bound) has open bound $W=Lp$ for the ordinary list (at most $K+1$), or $W=pq-1-2K$ for the odd list. Consequently $H=\lfloor q/W\rfloor\ge2$.

Apply [§§2–5 of the unbounded argument](unbounded.md#2-the-sine-tests-locate-the-prime) to this list. The residue exclusion there was used only to assert $|\delta|>1$. Instead those paragraphs show $|\delta|=1$, since any larger absolute value gives the same impossible divisor of $q$, and $\delta=q\bmod p$ is nonzero. Hence $\delta=e$ and the corresponding quotient $A$ is $c$. In the small range $2\le H<666$, $A$ is divisible by every integer in $(H,2H]$, including a multiple of 3. In the large range $A$ is divisible by every 165-smooth integer up to $H/4$, including 3. Both contradict $3\nmid c$.

Only the two terminal cutoffs remain. The [endpoint arguments](comparable.md#2-three-multipliers) exclude these with even old valuation. The [direct audit](audit_aligned_neighbors.py) compares 25,282 one-step sums with the [overlap correction](divisors.md), and checks 16,918 three-step sums with matching orientation plus 15,848 with the opposite choice. The illustration only demonstrates the identity. Of 7,760 primes in the finite range, 6,734 have trivial gcd, 1,024 others have at least 128 symmetries and two require the row calculation. The last row used was at most 550.

[TwoCenters.lean](TwoCenters.lean) checks the reflection and path argument at the end of §2 in Lean 4.24.0 for any additive group of values, given evenness and the two missing inputs in the sum law. It reports only propext, Classical.choice and Quot.sound. Run with Python 3.10 or later, SymPy and the [Lean project](../../lean/) with mathlib built.

~~~sh
python3 -B audit_aligned_neighbors.py
cd ../../lean
lake env lean ../lucas-frontier/sieve/TwoCenters.lean
~~~

This proof depends on the linked drafts. No end-to-end Lean verification or priority claim is made. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof.
