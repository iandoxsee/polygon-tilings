# Comparing two residue classes by a translation

**Proof draft.** In the [inverse-slope problem](reflection-bound.md), let $H>1$ be the product of the repeated primes, $S=vB$ the product of the primes occurring once, with $v$ prime and $B>1$. The integers $m=HS$ and $s$ satisfy the hypotheses there. We keep the names (E) and (M) for the two symmetries and use $\delta=1$ and $2$ respectively. Define
$$
 I=\{1+\delta j:0\le j<B\}.
$$

**Test.** The indicated symmetry is impossible if
$$
 B+H-1<v\varphi(H) \tag{1}
$$
and some $i=1+\delta j$ with $0\le j<\min(H,B)$ satisfies
$$
 (i,B)=1,\qquad
 i\not\equiv 0,\delta B,\delta H,\delta(B+H)\pmod v. \tag{2}
$$
The old single-prime test looked for a residue class empty of candidates. This can fail when $v<B$. We instead compare two classes after translating one by a multiple of $H$, so both see the **same** repeated-prime filter. A mismatch near the boundary gives a nonzero polynomial.

![A boundary term survives a translation by the repeated prime.](translated-polynomial.svg)

## Proof

As in [the singleton argument, §3](reflection-bound.md#3-when-a-singleton-dominates-the-other-singletons), restrict to $2t\equiv0\bmod B$, and put $x=2t\bmod v$, $z=2t\bmod H$. Both $x,z$ are free. The symmetry makes the count constant at fixed $z$ for $x\ne0$. Indeed $g(t)=t/(1+st)$ preserves $0$ modulo $B$ and $z$ modulo $H$, and acts by translation by $s/2$ on $1/x$ with the pole excluded. Removing zero from the translation cycle gives a connected path. In (E) the extra term vanishes since $B>1$.

Advance $2t$ by $\delta B$ modulo $m$. In (E), if the advance needs an extra full period of $m$ to give even representatives, it changes the count by an even number of units. For either symmetry the change of parity is constant in $x$ outside $0,-\delta B$, with $z$ fixed. Ignoring the exclusion of multiples of $v$ gives a count independent of $x$. Thus the following correction is independent of $r$ outside $0,\delta B\bmod v$, for every $z$.
$$
 L_r(z)=\sum_{\substack{i\in I,\ (i,B)=1\\i\equiv r\bmod v}} u_H(z+i)\pmod2,\qquad u_H(y)=[(y,H)=1].
$$
Here $r=-x$. The candidate positions in (M) are odd since the starting integer is even.

Take $r$ to be the residue in (2). Compare $L_r$ with $L_{r-\delta H}$, allowed by (2). Translate the indices of the second sum by $\delta H$. This does not change its values of $u_H$. We get
$$
 \sum_{a} c_a u_H(z+a)=0
$$
for all $z$, where $c_a$ is the parity of membership in the two lists at position $a$. All positions have residue $r$ modulo $v$ and lie on the progression $1+\delta j$ with $0\le j<B+H$. The coefficient at $i$ in (2) is one because the translated list starts at $1+\delta H$.

Let $a_0$ be the first position with coefficient one. The nonzero polynomial
$$
 D(X)=\sum_{a\ge a_0,\ c_a=1} X^{(a-a_0)/(\delta v)}
$$
has degree at most $\lfloor(B+H-1)/v\rfloor$, because $\gcd(\delta,v)=1$. For every primitive $H$th root $\xi$ over the binary field multiply the identity by $\xi^{-z}$ and sum over $z\bmod H$. The transform of $u_H$ is one there by inclusion-exclusion, since the sum over multiples of each proper divisor vanishes and $H$ is squarefree. Thus $\xi^{a_0}D(\xi^{\delta v})=0$. As $\delta v$ is prime to $H$, the polynomial vanishes at all $\varphi(H)$ primitive roots. This contradicts (1).

## Four distinct primes

Suppose exactly three primes occur once, and only the largest prime $q$ repeats. Write $H=q$, $S=abv$ with primes $a<b<v<q$ and $B=ab$. Both symmetries are impossible. Indeed $B\le(v-2)(v-4)<(v-1)(q-1)$ gives (1). For $v\ge11$ the first eleven candidates in $I$ have distinct residues. At most $\lceil11/3\rceil+\lceil11/5\rceil=7$ are excluded by $a,b$, and in fact at most six. If $a=3,b=5$ the first eleven candidates include 15 for $\delta=2$, while for $\delta=1$ at most three multiples of 3 occur. If $b\ge7$ at most two multiples of $b$ occur. Thus five residues survive, sufficient for (2). When $v=7$ one has $B=15$, $q\ge11$. In (E) the positions $2,4$ avoid $0,1\bmod7$ and cannot both lie in $\{q,q+1\}$ modulo seven. In (M) the positions $11,13,17$ have distinct residues $4,6,3$ avoiding $0,2$, and at most two are excluded by the remaining test.

Here is an example where the [endpoint bound](overlap-groups.md) and the new test give a witness **for every exponent pattern**. Take
$$
 N=1229^a1997^b2477^c1000589^d,\qquad a,b,c,d\ge1.
$$
For any coprime nonzero $P,Q$ with $Q\equiv2\bmod4$ the witness conclusion holds at $N$ and $2N$. Real roots follow from [Granville, Theorem 3](https://arxiv.org/abs/1212.6306). For complex roots use the [squarefree](squarefree-complete.md) and [squareful](squareful.md) arguments and [return exclusion](sign-extension.md) as in the endpoint bound. All four primes are $4\ell+1$ for primes $\ell\equiv3\bmod8$, with $\ell=307,499,619,250147$. Thus the common power condition holds and $128D<45000<q$ in that bound even though $M=6079333301$.

In the mixed case the cutoff now forces one of the two symmetries by [the inverse comparison](reflection-bound.md#1-what-this-proves-for-lucas-sequences). For at most two singleton primes the larger singleton, or the only singleton, dominates the rest and §3 there applies. With three singleton primes let $v$ be the largest of them. The table supplies (1). At least one of $1,3,5,7,9$ works in (2) for each symmetry, since they are distinct modulo $v$ and all are prime to $B$.

| $H$ | $v$ | $B$ | Degree at most | Required roots |
|---:|---:|---:|---:|---:|
| 1229 | 1000589 | 4946569 | 4 | 1228 |
| 1997 | 1000589 | 3044233 | 3 | 1996 |
| 2477 | 1000589 | 2454313 | 2 | 2476 |
| 1000589 | 2477 | 2454313 | 1394 | 1000588 |

The [checks](audit_overlap_groups.py) reproduce the table and sample polynomial comparisons. This argument depends on the linked drafts, has no end-to-end Lean verification and makes no priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs and checks.
