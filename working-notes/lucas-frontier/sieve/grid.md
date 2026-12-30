# Lifting two sign tests through all exponents

**Computer-assisted proof draft.** Removing a repeated prime gives a free comparison at a smaller conductor. Two such comparisons determine the cutoff together. When only one prime repeats, the list of candidates has tests periodic in the exponent.

Write $N=Mq^e$ for an odd integer with at least two distinct prime factors, $q$ its largest prime, $q\nmid M$. Put $m=\operatorname{rad}(N)$. In the [sign sieve](spacing.md) we prove the following.

* For **every** such $N$, the arithmetic correction never equals the vector at either extreme cell.
* For **$m\le15001$**, the extreme cells have no other preimage. The arithmetic correction misses every cell unless $N=15$. The exponents are arbitrary.

Consequently at $n=N$ and $2N$ with $n>30$ in this radical range, all coprime nonzero integer Lucas coefficients $P,Q$ with $Q\equiv2\bmod4$ have a prime outside $P^2-4Q$ first dividing $U_n$ to odd order. For even $P$ or $4\mid Q$, assuming distinct roots with nontorsion ratio, any failure must lie in one of the two extreme sign cells. This second conclusion does not itself give a witness. See the [earlier radical theorem](odd-radical.md) for higher powers of two multiplying $N$ with $Q\equiv2\bmod4$ and $m\le10000$.

![Two projections at 225 and one at 45.](grid.svg)

## 1. The two targets

Write $W_h(x)$ for the parity of the least absolute residue magnitude of $x$ modulo $h$. Take $0\le K\le (N-1)/2$. All sums of bits are modulo two. Define
$$
 F_N(K,a)=\sum_{1\le j\le K,\ (j,N)=1} W_N(aj),\qquad
 D_N(a)=\sum_{v\mid m,\ (a,N/v)=1}W_{N/v}(a^{-1}).
$$
Each inverse uses the modulus of its summand, omitting the trivial modulus. For a function $f$ on nonzero residues write $B_N f$ for the list of $f(a)+f(a+M)$ with $1\le a<N-M$. Vanishing means that $f$ is constant on each residue class modulo $M$ with the argument zero omitted. Thus any two nonzero arguments congruent modulo $M$ may be compared.

The [arithmetic comparison](spacing.md#5-when-the-sieve-leaves-no-cells) gives the target $B_N D_N$ for twice-odd $Q$. The other target studied here is zero. Call $H(N)$ the assertion that $B_N F_N(K,\cdot)=0$ forces $K=0$ or $(N-1)/2$. These cutoffs do give zero by the full-set identity in the spacing proof. Separating every two cells would imply $H(N)$.

## 2. Why the correction always differs from zero

Write $N=mL$, $m=RS$, where $R$ is the product of primes that repeat and $S$ the product of those occurring once. Then $R\mid L$. The moduli in $D_N$ are exactly $Ld$ for $d\mid m$.

If $L=1$, take multiples of $M$ with inverses 1 and 2 modulo $q$. Only modulus $q$ matters and the bits differ since $q\ge5$.

Suppose $L>1$ and $q\mid S$. Choose $a$ divisible by $S/q$ with inverse $1+Lq$ modulo $LRq$. Choose $b\equiv a\bmod M$ divisible by $q$. Both arguments are prime to $L$ and hence nonzero modulo $N$. The terms without $q$ cancel. The remaining possible moduli are $Lqv$ for $v\mid R$, contributing only at $a$. For $v=1$ the bit is one. For $v\ge3$ the even number $1+Lq$ lies below $Lqv/2$, so every other bit is zero.

Finally suppose $q\mid R$. For $t\bmod R$ choose $a_t$ divisible by $S$ with inverse $1+Lt$ modulo $LR$. This is possible since $R\mid L$. Only moduli $Lv$ with $v\mid R$ contribute. If $u$ is the least signed representative of $t\bmod v$, then $1+Lu$ is still in the least signed interval modulo $Lv$ since $L\ge3$. The constant terms cancel, giving
$$
 D_N(a_t)=\sum_{v\mid R}W_v(t).
$$
Arguments $a_t$ with $t$ equal modulo $R/q$ agree modulo $M$. But the displayed function cannot have period $R/q$. At a primitive $R$th root $\xi$ in characteristic two every proper-divisor term has zero Fourier coefficient by geometric summation. The remaining coefficient is $\xi^{1/2}/(1+\xi)\ne0$ by [the first difference of $W$](spacing.md#2-why-short-cancellations-are-impossible), with modular halving in the exponent. This proves $B_ND_N\ne0$ in all cases.

## 3. Removing a repeated prime

Let $p^2\mid N$, $d=N/p$. Every modulus $N/v$ in the correction contains $p$, so $D_N(pa)=0$. Also
$$
 F_N(K,pa)=F_d(k,a),\qquad k=\min(K\bmod d,d-1-(K\bmod d)).
$$
Indeed $W_N(px)=W_d(x)$, the unit filters agree, and whole periods cancel by reflection. If $M_d$ denotes $d$ with the full $q$-part removed, then $M\mid p M_d$. Every comparison at $d$ thus lifts to one at $N$ by multiplying both arguments by $p$.

It follows that **either** target at $N$ forces the zero target at $d$. Assuming $H(d)$, this gives
$$
                  T=2K+1\equiv 0,1,-1\pmod d.
$$
Here both 1 and $(d-1)/2$ are units. If $p^2,r^2\mid N$ for distinct primes, apply this twice assuming $H(N/p)$ and $H(N/r)$. The representatives agree modulo $N/(pr)\ge pr>2$, hence as integers. Their common congruence holds modulo $N$ by the least common multiple. Thus $K=0,(N-1)/2$ (the odd $T$ cannot be $N-1$). This proves $H(N)$ and by §2 excludes the correction. The [CRT step is formalized](ResidueGlue.lean).

When just $p$ repeats, write $N=mp^b$ with $b\ge1$. All remaining interior candidates can be represented by
$$
          K_t=\left\lfloor\frac{tN}{2p}\right\rfloor,\qquad 1\le t<p .
$$
For even $t$ the last position is a multiple of $d$ and may be included or omitted. For example $N=45$, $p=3$ leaves just 7 and 15. This list has the same length for $N=5\cdot 3^{1000}$.

## 4. A finite test for every exponent

For $1\le a<N/q$, $1\le c<q$, compare $a$ and $a+cN/q$. These are congruent modulo $M$. For fixed $m,p,a,c,t$ the two differences, for $F_N(K_t,\cdot)$ and for $D_N$, depend only on
$$
                        p^b\bmod 2aq .
$$

**Cutoff.** Modulo two, $W_N(x)=x+\lfloor x/N+1/2\rfloor$. The base difference at $a=0$ sums to zero since it is $W_q(cj)$ summed over whole or half blocks of length $m$. In a half block each nonzero opposite pair modulo $q$ occurs $\varphi(m/q)$ times, an even number. Now increase $a$ from zero. The nearest integer for $cj/q+aj/N$ changes at odd labels $i$ with
$$
                    2cj\equiv-i\bmod q,\qquad 0<i<2aqj/N .
$$
For the unshifted term use the same condition with $c=0$. Half ties are impossible. Thus sum over positive odd $i<aqt/p$, counting units $j$ with
$$
 \frac{iN}{2aq}<j\le K_t,\qquad
 \begin{cases}
 j\equiv-i/(2c)\bmod q & q\nmid i,\\
 \text{no extra condition} & q\mid i.
 \end{cases}
$$
In the second line the shifted term has no unit solution. Each counting filter has even total on a period $m$. The upper endpoint reduces to 0 or $(m-1)/2$ modulo $m$ according to the parity of $t$, since $N/p$ is an odd multiple of $m$. The floor of the lower endpoint modulo $m$ depends only on the stated residue since $N/q=(m/q)p^b$.

**Correction.** Terms with $q\mid v$ cancel because the shift is zero modulo $N/v$. Otherwise write $N/v=qH$ with $H=(m/(qv))p^b\ge3$. The least signed inverse $x$ of $a+cN/q$ modulo $qH$, if it exists, is exactly the solution
$$
 ax=1+kH,\qquad -aq/2\le k<aq/2,\qquad k+cvx\equiv0\bmod q .
$$
Indeed the interval for integer $k$ is equivalent to $|x|<qH/2$ given the first equality and $1/H<1/2$. The last condition finishes the inverse equation. Existence, $x\bmod q$ and parity therefore depend only on $H\bmod 2aq$. Take $c=0$ for the other term. In particular one may use a positive surrogate $X\ge3$ congruent to $p^b$ modulo $2aq$ in the lower endpoints and in these retained inverse terms. Never replace the actual power in the upper-endpoint rule.

## 5. Reproducing the induction

The [base separation](cover.cpp) and [base correction](dyadic-target.cpp) checks cover the squarefree conductors up to 15001, including separation at 15. The correction at 15 really does match a prefix. Apply §3 inductively in the number of prime factors counted with multiplicity above the radical. Only the case with just one repeated prime needs the grid computation.

The [verifier](grid.cpp) starts with every $t$ and two bits indicating which targets survive. At each starting multiplier $a$ it splits the current progression of exponents $b$ by the exact cycle of $p^b\bmod 2aq$. It skips $p\mid a$. This cycle is periodic from the start since $p$ is invertible except possibly for a single factor $q=p$ on which the powers are already zero. Each subprogression keeps only the bits agreeing at every tested $c$. A nonempty remainder requires a further split or the verifier fails. In the successful run only $a=1,2,3$ and $c\le24$ were used. Thus the periods divide the order on the part of $12q$ prime to $p$.

~~~sh
g++ -std=c++17 -O3 cover.cpp -o cover && ./cover 15001
g++ -std=c++17 -O3 dyadic-target.cpp -o target && ./target 15001
g++ -std=c++17 -O3 -fsanitize=undefined grid.cpp -o grid && ./grid
python3 audit_grid.py
~~~

The grid run covers 4,328 radicals, 10,245 choices of a single repeated prime and 9,667,124 row comparisons across the progressions. The [independent check](audit_grid.py) sums the original masks directly and uses the short inverse equations, testing 35,976 mask differences, 7,780 inverse comparisons and 1,660 period checks. These small tests audit the implementation. The induction and complete progression checks handle unbounded exponents.

The radical bound enters at the base and the one-repeated-prime grid. A proof for unrestricted radicals would need to remove both checks. In particular the observed sufficiency of three starting multipliers is a question for larger radicals.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs, testing and exposition. The [Lean package](spacing-lean.md) covers parts of the arithmetic correction and the congruence argument. The grid proof and the Lucas implication remain outside it.
