# Short rational directions rule out the inverse target

**Computer-assisted proof draft.** Let $p<q$ be odd primes, $N=pq>15$. Suppose positive coprime integers $u,v$ satisfy
$$
       vp\equiv\pm u\pmod q,
       \qquad 2\le uv\le16\quad\text{or}\quad (u=1,\ 2\le v\le36),
$$
where the congruence is required in either case. Then the [inverse target](spacing.md#5-when-the-sieve-leaves-no-cells) cannot equal the paired vector of **any prefix** at $N$.

For example this covers every larger prime $q$ when $p\le13$ by taking $(u,v)=(p,1)$. It also covers twin primes via $(2,1)$, and $q=kp\pm1$ for $k\le36$ via $(1,k)$. There is no size restriction or signature hypothesis on either prime. The direction restriction is substantial.

For coprime nonzero Lucas coefficients $P,Q$ with nontorsion root ratio and $Q\equiv2\pmod4$ the [paired comparison](spacing.md#5-when-the-sieve-leaves-no-cells) therefore supplies a prime outside the discriminant first dividing $U_n$ to odd order at $n=pq$ and at $n=2pq$. The two-prime witness claim has [a separate argument](transport.md) for arbitrary $p,q$. The result here concerns the linear equations themselves. No return of an old prime or compatibility of a cutoff with a particular Lucas sequence is assumed.

![Two unrelated lengths survive projection. A change of multiplier makes both steps small.](short-directions.svg)

## 1. One projection and a change of scale

Write $W_m(x)=|x|_m\bmod2$ for the parity of the least absolute residue magnitude. The prefix consists of $1\le j\le T<N/2$ coprime to $N$. At a match,
$$
 F(a)+D(a)=\sum_{j\text{ in prefix}}W_N(aj)+
             \sum_{d\in\{p,q,N\},\ (d,a)=1}W_d(a^{-1})
$$
depends only on $a\bmod p$ at nonzero residues modulo $N$. Thus $F(pb)+D(pb)$ is constant for nonzero $b\bmod q$. Only the divisor $q$ survives in $D(pb)$. To compute $F(pb)$ use $W_N(pbj)=W_q(bj)$ and remove multiples of $p$. Multiples of $q$ have zero weight. A complete period cancels in opposite pairs and a long remainder folds by the same reflection. With $h=(q-1)/2$ put
$$
 X=\min(T\bmod q, q-1-(T\bmod q)),\qquad Y=\lfloor T/p\rfloor .
$$
Both lengths are in $[0,h]$. Substituting $b=vr$ gives the necessary condition
$$
    \sum_{j=1}^X W_q(vrj)+
    \sum_{j=1}^Y W_q(urj)+W_q(1/(ur))
           \quad\text{is constant in }r\ne0\pmod q.  \tag{1}
$$
Indeed $q$ does not divide $u$ or $v$ by coprimality and the congruence. The sign is immaterial.

For $q>312$ we rule out (1) even allowing $X,Y$ to vary independently. For smaller $q$ the verifier uses the original test directly.

## 2. How one calculation covers arbitrarily large primes

This adapts [the earlier transport](transport.md) to two fixed directions and the trace masks. Choose
$$
 L\in\{60,120,90,84,132,156\},\qquad R=4L.
$$
Test every $r=a/b$ for coprime positive divisors $a,b$ of $L$. Record each test after adding its value at $1/1$ to remove the constant.

For a single step $d=u$ or $v$, all the tested prefix sums at length $t$ can be reproduced at
$$
                   Q'=2LRd+(q\bmod Rd)
$$
using some length $t'\le Q'/2$. Here $Q'$ is an auxiliary modulus and need not be prime. For $d=u$ the inverse terms are reproduced too.

To see this write $k=-da/q\bmod 2b$. Then $(kq+da)/b$ is an even representative of $da/b$ modulo $q$, giving
$$
 W_q(daj/b)=\left\lfloor\frac{2kj+b+2daj/q}{2b}\right\rfloor\bmod2.
$$
The part with $2daj/q$ omitted has period $2b$ modulo two and even weight over $4b$ terms. Thus its prefix depends only on $t\bmod R$. The omitted part contributes one per crossing
$$
  1\le i\le 2daj/q,\qquad 2kj+b+i\equiv0\pmod{2b}.
$$
Fix $i$ and an eligible class $j\equiv y\pmod b$. Its contribution through $t$ is
$$
   \left\lfloor\frac{t-y}{b}\right\rfloor-
   \left\lfloor\frac{iq-2day}{2dab}\right\rfloor ,
   \qquad i\le\lfloor 2dat/q\rfloor .
$$
No boundary tie occurs since $q$ is coprime to $2da$ and $0<j<q$. The same holds at $Q'$. Replacing $q$ by $Q'$ preserves $k$ and changes the lower floor by a multiple of $2Li/(ab)$, an even integer since $ab\mid L$.

Consequently we need only preserve $t\bmod R$ and $s=\lfloor 2Ldt/q\rfloor$. The latter determines the final crossing height for every $a$. Each block $s=0,\ldots,Ld-1$ at $Q'$ contains at least $R$ positive integer positions since its width is $Q'/(2Ld)>R$. Every residue for $t'$ is therefore available, including zero.

Finally, let $w=-b/q\bmod ua$ be least nonnegative. The inverse argument $b/(ua)\bmod q$ is represented by $(b+wq)/(ua)$. Since $q>2b$, this is above $q/2$ precisely when $2w\ge ua$. Its folded parity depends only on $q\bmod 2ua$, unchanged at the auxiliary modulus with $d=u$.

## 3. Exact comparison

Run [the verifier](short-directions.cpp) with assertions enabled.

~~~sh
g++ -O3 -std=c++17 -fopenmp short-directions.cpp -o directions
OMP_NUM_THREADS=2 ./directions
~~~

The first stage checks all pairs with $q\le312$. For each prefix it tries every row at a multiple of $p$ up to sign. The 33 prefixes left across 1,953 conductors are checked against the original shifted rows. Only $N=15$ has a match.

In the unbounded stage store a task $(u,v,r_0)$ with $r_0=q\bmod240$. At each $L$ try all possible reduced residues $r=q\bmod R$ compatible with $r_0$ modulo $\gcd(R,240)$. For each step $d$ separately include every lift $r+Ri\bmod Rd$, $0\le i<d$, prime to $d$. Allowing the two lifts to be independent can only enlarge the search. Add the inverse term to the step-$u$ words. A match requires a common word in the two lists. If no compatible residue permits a match the task is eliminated.

For speed the program uses the first $R$ prefix values in each block at the auxiliary modulus. Within block $s$ replace $2daj/Q'$ by $sa/L$ in the floor, since its integer part is unchanged. The resulting bits repeat every $2b$ positions with even total over $R$. Thus those first $R$ updates represent all prefix values in that block. The running word for the next block advances by its length modulo $R$. Changes at a block boundary occur only when $sa/L+b$ is even integral and $kj+(sa/L+b)/2$ vanishes modulo $b$. The program packs at most 63 tests into each word. A bit filter is followed by exact equality on every possible hit.

The [direct audit](audit_short_directions.cpp) compares the compressed calculations against 44,112 prefix words and the inverse targets at primes 317, 509 and 1009. Compile it in this directory with `g++ -O3 -std=c++17 audit_short_directions.cpp -o audit-directions` and run `./audit-directions`.

See [the recorded output](short-directions.txt). The transfer is a paper argument, and the finite checks use C++, without end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proofs, tests and exposition.
