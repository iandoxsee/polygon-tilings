# Five gaps from the character of a returning prime

**Proof draft for independent review.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. A witness first divides $U_n$ at that positive index, outside $P^2-4Q$ and to odd valuation, where $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$.

Write $m=Mq$ for the odd radical of $n$, with $M\ge5$ and $q$ the largest prime. Take $n$ outside $m,2m,4m$. Assume a witness is missing and $q$ occurs to **odd** valuation in the homogeneous cyclotomic factor. These assumptions are those of the returning case of [the overlap law](inertia-overlap.md). In particular $q\equiv\pm1\bmod M$. Let $K$ be its folded cutoff, an integer between $0$ and $(m-1)/2$.

For every $\varepsilon>0$, uniformly for sufficiently large $q$ depending only on $\varepsilon$,
$$
       |K-cm|>q^{3/4-\varepsilon}
       \qquad (c=0,1/6,1/4,1/3,1/2).                         \tag{1}
$$
There is no restriction on the number of primes, exponents, signature ranks or relative size beyond the return hypotheses. The scale here is a power of **$q$**, not of the index. These five gaps leave other cutoffs open. The [earlier interior gaps](third-cutoff.md) assumed even old valuation and a bound on the number of primes.

**Idea.** A returning prime requires a prescribed variation of overlaps along one subgroup. Near a rational cutoff we can pick many multipliers for which geometry makes that variation disappear. This would force a long interval on which a Legendre symbol never changes sign.

![A position close to a third moves inside the cutoff for two multipliers requiring opposite characters.](character-gaps.svg)

## 1. An exact test at a given prime

Let $F(x)=[|x|_m\le K]$ on the units modulo sign at $m$. Here $|x|_m$ is distance to the nearest multiple of $m$. Put $A(u)=\sum_x F(x) F(ux)\bmod2$. For $u\equiv1\bmod M$ the [overlap law](inertia-overlap.md#1-pair-one-difference-with-the-original-element) gives
$$
                  A(u)=A(1)+\chi(u),                        \tag{2}
$$
where $\chi$ is the bit of the Legendre symbol modulo $q$ (zero for squares). It also gives $A(u)=A(v)$ if $u,v$ agree modulo $M$ outside $\pm1$.

For each center $c$ use the following linear function of $j$.

| $c$ | $L_c(j)$ |
|---|---|
| $0$ | $2+(2j-1)M$ |
| $1/2$ | $1-(2j-1)M$ |
| $1/d$ with $d=3,4,6$ | $1-dMj$ |

**Finite version.** Suppose the nonzero values of $L_c(j)$ modulo $q$ for $1\le j\le H$ include both squares and nonsquares. Then
$$
                         |K-cm|>q/(36H).                     \tag{3}
$$
The hypothesis only concerns $M,q$. Its validity for some $H\le q$ follows from $q\ge7$ and $q\nmid M$. In each argument below omit the $j$ giving a zero modulo $q$, if any.

## 2. Near one third, one quarter or one sixth

Take $c=1/d$, $d=3,4,6$, and put $T(x)=[|x|_m<m/d]$. For $u\equiv1\bmod M$ the mixed overlap
$$
                   \sum_x T(x) F(ux)
$$
is independent of $u$ modulo two. To see this, the signs of $z+z^{-1}+a$ for $z=\zeta_m$ and $a=1,0,-1$ respectively give $T$ up to complement. As in [the unit ratio argument](third-cutoff.md#2-a-short-difference-without-dividing-by-three), any ratio of two conjugates is a unit, also for $3\mid m$. At the exceptional place the reduction of $z$ has order $M$, so the element itself is nonzero there since $M\ge5$ is odd. Inertia fixes the reduction. Thus the ratio for $u^{-1}$ versus the identity reduces to one. Pair that ratio with the normalized Lucas norm $Z$ of [the lower overlap proof](lower-overlap.md#2-the-two-levels-have-equal-total-sign-bits). The finite symbols are trivial, including at two since $Z\equiv1\bmod4$. The constant bit in the signs of $Z$ cancels since the ratio compares two permutations. This proves the asserted independence by changing variable in the real sum.

Suppose $|K-m/d|\le q/(36H)$ and let $W$ be the difference of the two prefixes. Set $u=1-dMj=-s$. For any positive representative $x$ in $W$,
$$
       ux\equiv m/d-s(x-m/d)\pmod m,\qquad
       s|x-m/d|\le dm/36\le m/d.
$$

If $K>m/d$, the resulting representative lies between zero and $m/d$, giving a hit. If $K<m/d$, it lies between $m/d$ and $2m/d\le m-m/d$, giving a miss. There is no unit at the center. Thus the overlap of $W$ with $F(ux)$ is independent of $j$. Adding the mixed overlap proves that $A(u)$ is constant, contradicting (2). For example at $M=5,q=241$, $d=3$, the first two multipliers $-14,-29$ have opposite characters. With the hypothetical $K=404$, both send every member of $W$ inside the cutoff.

## 3. Near the half and zero

At the half take $s=(2j-1)M-1$, which is even and positive. If $m/2-K\le q/(36H)$, then every omitted representative $x>K$ satisfies
$$
           |sx|_m\le s(m/2-x)\le m/18<K.
$$
Here $sm/2$ is a multiple of $m$. Thus $A(-s)$ is constant by subtracting these hits from the total weight. Again (2) gives a contradiction.

At zero take $s=2+(2j-1)M$, which is odd. Suppose $K\le q/(36H)$. Since $(s+2)K<m$, a hit for $s/2$ in modular notation has the form
$$
      sx\equiv\pm 2y\bmod m,\quad 1\le x,y\le K
      \quad\Longrightarrow\quad x=2z,\ y=sz
$$
for a positive integer $z$. Indeed the size bound gives $sx=2y$. Consequently both $A(s/2)$ and $A(s)$ count precisely the units $1\le z\le K/s$ modulo two. But $s\equiv2\bmod M$ is outside $\pm1$, so $A(s)$ is constant. On the other hand $s/2\equiv1\bmod M$ and the characters of $s/2$ differ as soon as those of $s$ do. This proves (3) in the last case.

## 4. Why both characters occur

We use the classical **Burgess bound**, in the prime-modulus form of the character-sum estimate (D. A. Burgess, *On character sums and L-series. II*, Proc. London Math. Soc. (3) 13 (1963), 524–536). For a nonprincipal character modulo the prime $q$, every fixed positive integer $r$ and every $\eta>0$, a sum over an interval of length $H\le q$ is
$$
                  O_{r,\eta}(H^{1-1/r} q^{(r+1)/(4r^2)+\eta}).
$$
The ordinary Legendre symbol is nonprincipal and the slope of each $L_c$ is invertible modulo $q$. Factoring it out leaves a translate of a consecutive interval. For $0<\varepsilon<1/4$ put $H=\lceil q^{1/4+\varepsilon/2}\rceil$. Taking $r>1/\varepsilon$ and then $\eta<\varepsilon/(4r)$ gives $o(H)$ uniformly in the translate. If only one sign occurred the absolute sum would be at least $H-1$. Hence (3) applies, and $q/(36H)>q^{3/4-\varepsilon}$ eventually. Larger $\varepsilon$ follow by weakening the conclusion.

## Scope and checks

The new ingredients here are the reductions to a character run, conditional on the linked arithmetic drafts. The character estimate is classical. No claim of priority is made. [CenterLock.lean](CenterLock.lean) checks the scaled interval inequalities and the reduction $sx=2y$. [OverlapDescent.lean](OverlapDescent.lean) checks the parity subtraction and the earlier projection and edge identities. These files do not formalize Hilbert reciprocity, Burgess's bound or the full theorem.

~~~sh
python3 audit_character_gaps.py
bash verify_overlap_descent.sh | diff - overlap-descent-lean.txt
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics and verification.
