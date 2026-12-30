# A rotation of a periodic coprimality mask

**Proof draft for independent review.** Let $P,Q$ be nonzero coprime integers with $Q\equiv2\bmod4$. Write $U_0=0$, $U_1=1$, $U_{i+2}=PU_{i+1}-QU_i$. Let $m=Mq$ be odd squarefree, $M>1$, $q$ prime. Use the [signature period](sparse-steps.md#2-the-period-from-a-single-prime) $t_q$. Assume
$$
                    q>12M^2,\qquad (q-1)/t_q\ge4.
$$
Then at **every** index $n=2^c N$, $c\ge0$, $N$ odd with $\operatorname{rad} N=m$, a prime outside $P^2-4Q$ first divides the sequence at $n$ and occurs there to odd valuation.

The number of distinct primes in $M$ is unrestricted. This trades a size hypothesis on $q$ for a single symmetry beyond negation. The [earlier period bound](sparse-steps.md#4-varying-the-number-of-differences) grows with the support. No claim is made that the new test holds for all large $q$.

## 1. Two arcs suffice

Write $u(x)=[\gcd(x,M)=1]$, $\phi=\varphi(M)$ and take $0\le K\le(m-1)/2$. Work in characteristic two. Form the projected prefix
$$
           F(x)=\sum_{|j|\le K,\ j\equiv x\bmod q} u(j).
$$
**Lemma.** If $F(wx)=F(x)$ for all $x\bmod q$ and some $w\not\equiv0,\pm1\bmod q$, then $K=0$ or $(m-1)/2$.

The proof uses two views of the same word. Shifting by $M$ changes at most $2\phi$ values since the two end windows of length $M$ each contain $\phi$ allowed positions. Hence for every symmetry $w$ and positive integer $b$,
$$
      \#\{x:F(x+bwM)\ne F(x)\}\le 2b\phi .                    \tag{1}
$$
In the ordinary order the word consists of just two periodic pieces. As $x$ runs over the integers, the lifts $x+iq$ in $[-K,K]$ have consecutive indices $i$. Their upper and lower bounds each drop by one every $q$ steps. The drop locations modulo $q$ divide the cycle into two arcs, one possibly empty. On each lifted arc the index set $I$ is fixed. The mask there is
$$
                  W_I(x)=\sum_{i\in I}u(x+iq).
$$
Adjacent nonempty arcs differ by adding or deleting one summand. After a full turn the index set is $I-1$. Take a longest arc of length $D\ge q/2$, with $a=|I|$.

For $0<a<M$, $W_I$ has **least period $M$**. Indeed take a primitive $M$th root $Z$ in the algebraic closure of the binary field. The sum of $Z^x$ over the units modulo $M$ is one by inclusion-exclusion. Only the divisor $M$ contributes since all shorter geometric sums vanish. Thus
$$
      \sum_{x\bmod M} W_I(x) Z^x = \sum_{i\in I} Z^{-iq}\ne0
$$
by the consecutive indices and $0<a<M$. Any period must preserve this sum and so must be divisible by $M$. Also every mask has even weight over a period, since $\phi$ is even. Thus unequal masks, including their translates, disagree at least twice per period.

## 2. A shift cannot move far

First let $0<a<M$. For each symmetry $w$ choose $b=1$ or $2$ so that $bwM$ has a signed representative $s$ with $|s|\le q/3$. Indeed double a representative of magnitude greater than $q/3$. We can negate the shift when counting differences in (1).

On at least $D-|s|\ge q/6$ consecutive positions the shift stays in the long arc. If $M\nmid s$, there are at least $2\lfloor q/(6M)\rfloor\ge4M>2b\phi$ differences, impossible. So $s=tM$ for an integer $t$.

Consider the last $|s|$ positions in the long arc, shifting forward by $|s|$. They map first into the other arc, then possibly into the next long arc. One of these pieces can be empty. On the first piece the masks differ by one summand because $M\mid s$. On the second the comparison is with $W_{I-1}(x)=W_I(x-q)$, different by least period. Thus at least $2(|t|-1)$ positions differ, by counting complete periods separately in the two pieces. By (1),
$$
            w\equiv t/b\pmod q,\qquad |t|\le b\phi+1<2M .
$$
Apply this also to $w^{-1}$, represented by $t'/b'$. Then $tt'=bb'$ as integers since the difference is smaller than $q$ in magnitude. The reduced rational representative of each symmetry therefore has numerator and denominator of magnitude at most two. A square of any such representative agrees over the rationals with the representative of the square, by cross multiplication since $16<q$. This rules out all representatives except $\pm1$.

## 3. A long empty or full arc

For $a=0$ or $M$, the long arc is zero. In the full case this uses the even weight of $u$. On the short arc of length $R=q-D$ the word is just one translate of $u$. For each symmetry let $s$ be the signed representative of $wM$ of magnitude at most $(q-1)/2$. Translation crosses the two boundaries in two pieces of length $\min(R,|s|)$ each. Comparing with zero there gives at least
$$
              2\phi\left\lfloor\frac{\min(R,|s|)}M\right\rfloor
$$
changes. Thus $R<2M$ or $|s|<2M$ by (1).

If $R\ge2M$, every symmetry has $|s|<2M$. Write $s'$ for the corresponding representative at $w^2$. We have $s^2=Ms'$ as integers since this holds modulo $q$ and the difference has magnitude below $6M^2$. Hence the representatives $s/M$ respect squaring over the rationals. Iteration in a finite set leaves only $\pm1$.

Finally suppose $R<2M$. If $a=0$ then $R=2K+1$ and the support is the signed list of positive integers through $K$ coprime to $M$. If $a=M$, the missing tail of the full prefix has length $R=m-2K-1$. The full prefix projects to zero. Doubling this tail modulo $m$ gives the signed **odd** integers through $R-1$ coprime to $M$, since the positive omitted positions are $K+1,\ldots,(m-1)/2$. In either case the signed list projects injectively modulo $q$, and unless at the claimed endpoint it contains 1. Let $J<2M$ be the largest positive entry. A symmetry other than $\pm1$ must send 1 up to sign to some $2\le z\le J$. Then $J<zJ<q-J$, contradicting invariance. This proves the lemma.

## 4. Lucas application

Use the reductions of [the conductor-four proof](full-quarter.md#1-what-is-visible-at-conductor-four) for $c\ge2$ and [the sign extension](sign-extension.md#4-completing-the-witness-argument) for $c\le1$, including the cited preliminary cases. In a remaining case, failure would give the projected prefix above up to rescaling, with $F+E$ orthogonal to all translates of the primitive-root signature. Here $E$ is the possible old valuation bit at $q$. These lower unit comparisons precede the period or Frobenius restrictions, as in [the variable difference argument](sparse-steps.md#4-varying-the-number-of-differences). By the period assumption there is a symmetry beyond negation, also after removing $E$. The lemma gives one of the two extreme cutoffs. Both give $F=0$, so $E=0$ since the signature has odd weight. The [endpoint conclusion](full-quarter.md#1-what-is-visible-at-conductor-four) now applies unchanged, using $q>M$.

## 5. An example with three index primes

Take $M=15$, $q=3067>2700$. For the odd primitive root $g=q+2$, the polynomial gcd in the period calculation has degree 12 and period 511, giving $(q-1)/t_q=6$. Thus **every** $2^c3^a5^b3067^d$ with $c\ge0$ and $a,b,d\ge1$ is covered. In contrast, even the smallest threshold from varying the differences in the earlier period test is 64. The full power-of-two inversion test fails too. Modulo the odd part $1533$ we have $2^{18}=1$ and $2^9=512$, so the cyclic subgroup generated by two has no element equal to $-1$.

To see the first step in the argument, try the hypothetical cutoff $K=3069$. The period would make $w=g^{511}=2094\bmod q$ a symmetry. The shift $s=wM=740\bmod q$ should then produce at most 16 differences by (1). But on $3\le x\le3064$, the two lifts have indices $-1,0$. Even staying within that arc the shift produces ten differences per fifteen positions.

![Two rows of fifteen bits have ten mismatches in a single period of the long arc.](rotating-mask.svg)

The [check](audit_rotating_mask.py) verifies these numerical values. It also tests all 1,170,610 interior cutoffs across 19 supports by tracking changes under generators of the prime-order subgroups modulo sign. Any nontrivial symmetry subgroup would contain such a subgroup. Run with Python 3.10 or later and SymPy, assertions enabled.

~~~sh
python3 -B audit_rotating_mask.py
~~~

This result depends on the linked proof drafts. The [finite checks](audit_rotating_mask.py) illustrate the lemma and do not verify the arithmetic inputs. There is no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
