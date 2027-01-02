# A primitive prime that excludes an isolated square

[Bounded twists](margin33.md) · [Exact checks](degree34.py) · [Lean reductions](Degree34.lean)

For every index $n>30$ and every real sign cut there is a positive-density set of rational primes, depending on $n$ and the cut alone, such that **if any one of these primes occurs in the primitive part $T$, then $T$ cannot be square**. No multiplicity information on that prime is needed. The same set works for all real-root pairs. For all sufficiently large $n$ we can use one set simultaneously for **all** cuts, including nonreal pairs. A direct test verifies the latter property also for $31\le n\le250$.

Moreover for a fixed twist the permitted primitive primes, among primes splitting completely in the real cyclotomic field, have relative density at most
$$
 \min(1,d\,2^{-n^{1/4-o(1)}}),\qquad d=\varphi(n)/2.
$$
The twist is common to every prime of a single failure. We do not know that its primitive part must contain a forbidden prime.

## From the exact layer to a vector of signs

Use the folded unit group $G=(\mathbb Z/n)^\times/\{\pm1\}$, taking representatives in $(0,n/2)$ with the usual increasing order. Write $s_i=2+2\cos(2\pi i/n)$, so these traces are strictly decreasing. In the real cyclotomic field $K$ write $A_i=P^2-s_i Q$. The negative signs of $A_i$ form an initial segment of length $k\in[0,d]$ (empty for real roots). At failure the [bounded twist argument](margin33.md) gives
$$
 x_i^2=z_i A_i,\qquad z_i=\sigma_i z,
$$
with the nonzero algebraic integer $z$ in a fixed finite Galois-stable list $\mathcal Z$ of house at most $2n^2$. Each $z_i$ has the sign of $A_i$.

Let $E/K$ adjoin square roots of all elements of that list and all
$$
                  c_{ji}=s_j(s_j-s_i),\qquad i\ne j.
$$
It is Galois over $\mathbb Q$ with elementary abelian group $H$ over $K$. Discard primes dividing $2n$ or any radicand norm. At a primitive prime $p$ (first occurrence at $n$, off the discriminant), $p\equiv\pm1\bmod n$ and $p\nmid PQ$. At each chosen prime of $K$ over $p$ there is exactly one $j$ with $s_j=P^2/Q$ in the residue field, by the norm formula and separability. For every $i\ne j$,
$$
                   z_i c_{ji}=(x_i s_j/P)^2
$$
there. Thus Frobenius must fix all these square roots of products, for some common assigned root $j$. The argument also works if $p$ occurs to multiplicity two or higher.

Write $\gamma_a\in H$ for complex conjugation at the real embedding $\sigma_a$ of $K$, acting by the signs of radicands at that embedding. Products $\gamma_b=\prod_{a\in G}\gamma_a^{b_a}$ for $b\in\mathbb F_2^G$ produce a subgroup $H_\infty$. For a prime with Frobenius $\gamma_b$, the preceding constraint says the sum with weights $b_a$ of the following rows must vanish. Index columns by $y=i/j\ne1$ and set $u=aj$. The row is
$$
 E_{u,k}(y)=[uy\text{ is among the first }k]+[uy<u]\pmod2 .
$$
Indeed the first bit is the sign of $z_i$ at the embedding, and the second that of $c_{ji}$. The row depends on $j$ only by permutation of $a$. At primes with a rational Frobenius conjugacy class containing the specified element we may choose a place realizing that exact element. Chebotarev gives positive density for each such conjugacy class.

## Two real embeddings suffice once the cut is known

For $k=0$ or $d$ the rows have distinct weights, so any $h\ne1$ gives $E_{u,k}\ne E_{hu,k}$ for every $u$. In general index positions by $0,\ldots,d-1$. For a position $j<k$ the row weight is $k-1-j$ and for $j\ge k$ it is $j-k$, since the column $1$ is omitted. Equal weights at distinct positions require mirror positions $j+m+1=2k$ on opposite sides. Each of the $\min(k,d-k)$ mirror pairs gives at most two possible $h$, the ratio and its inverse.

If at least two mirror pairs exist, the second innermost pair contributes no new $h$. In fact if $h$ carries the left label in that pair to the right label and the two rows agree, the unique nonzero column forces $h$ also to carry the left innermost label to the right innermost label. The reverse case follows by inversion. Thus at most $2\max(1,\min(k,d-k)-1)<d-1$ nonidentity elements can have an equal pair for $d\ge6$. Choose any remaining $h$. A prime with Frobenius $\gamma_1\gamma_h$ cannot occur at failure, regardless of assigned root.

These are nonvacuous exclusions. For example choose one such prime and one simple trace modulo it. Set $P=1$, prescribe $Q$ congruent to its inverse modulo the prime and lift to the unique root modulo its square, avoiding the unique lift modulo the cube. Taking $Q$ arbitrarily negative gives real-root examples with the prescribed primitive prime appearing exactly twice. The obstruction forces **another** primitive prime of odd valuation. For an interior cut, fix one positive solution $Q_0$ and use pairs $(P,Q)=(1+Dv,Q_0+Dw)$ for $D=p^3$. Take $P$ an arbitrarily large prime in that progression by Dirichlet, and choose $w$ so $Q/P^2$ is inside the desired open interval, avoiding multiples of $P$. The condition at $p$ persists.

## Short routes independent of the cut

For **odd $d$**, take the product of all real conjugations. In column $y$ the first sign sums to $k$ modulo two and the second to the number of labels $u$ with $uy<u$. For any $y\ne1$ this last count and the corresponding count for $y^{-1}$ sum to $d$ by bijection and the absence of fixed labels. Thus the two columns have opposite parity, independently of $k$ and $j$. More generally any two such counts of differing parity suffice even for even $d$.

For **$4\mid n$**, the unit $h=n/2-1$ acts on representatives by $u\mapsto n/2-u$ because every representative is odd. It reverses their order. Consequently $\gamma_1\gamma_h$ forbids all cuts except $k=d/2$ by the mirror calculation. Choose a second element using the preceding proof at that one cut. Having a primitive prime in each of those two Frobenius sets gives a witness independently of the cut and of all assigned roots.

## A uniform rank bound

Put $G_0=4^{\omega(n)}+1$, where $\omega$ counts distinct primes. Every $G_0$ consecutive integers contain a unit modulo $n$ by inclusion-exclusion. Among $G_0$ consecutive odd numbers the same holds by sieving odd prime factors. For any positive integer $r$, let $Y=16rG_0$. We prove rank at least $r$ simultaneously at every cut provided
$$
                           n\ge 10^8 G_0 Y^4 .
$$
Choose a real threshold $t\in[0,n/2]$ with precisely the first $k$ representatives below it and none equal to it. Write $|v|_n$ for the folded residue. A column $y\ne1$ is nonzero exactly when $|uy|_n$ is strictly between $u$ and $t$. Put $w=n/(64Y)$.

**Endpoints.** If $t\le w$ or $n/2-t\le w$, choose $r$ odd unit labels $y_i$ between $Y$ and $5Y/4$ spaced at least four apart, using disjoint blocks of length $4G_0$ and their first $G_0$ odd choices. Choose row labels $u_i$ so
$$
             \frac{n}{8Y}\le n-v_i y_i\le\frac{n}{4Y},
$$
where $v_i=u_i$ at the lower endpoint and $v_i=n/2-u_i$ at the upper endpoint. The available interval has length $n/(8Y y_i)>2G_0$ so unit labels exist. Here $n/(2Y)<v_i\le n/Y$. For $j=i$, $|v_i y_j|_n$ lies strictly between $w$ and $v_i$. For $j\ne i$ the distance to $n$ exceeds $v_i$ by spacing and the bounds on $n-v_i y_i$, and $v_i y_j$ lies between $n/2$ and $3n/2$. Thus $|v_i y_j|_n>v_i$. At the upper endpoint use $|u_i y_j|_n=n/2-|v_i y_j|_n$ since $y_j$ is odd (the folded distance extends to real arguments). These rows and columns give an identity matrix.

**Middle.** For $w<t\le n/4$ use $A=Y$. For $n/4<t<n/2-w$ use $A=128Y^2$. Choose $r+1$ increasing unit representatives $u_0,\ldots,u_r$ in $[A,A+Y/2]$ by the sieve. Each interval
$$
                 t/u_i<y_i<t/u_{i-1},\qquad 1\le i\le r
$$
has length at least $t/(A+Y/2)^2>2G_0$, and lies above 1. Choose unit columns there. All products $u_j y_i$ lie below $n/2$ since $t(1+Y/(2A))<n/2$, and they exceed $u_j$. Thus rows $u_0,\ldots,u_{r-1}$ give a triangular matrix with diagonal ones.

## Consequences for the primitive support

Let $r_k$ be the actual binary rank at cut $k$. For a given assigned root and cut, a uniform $b$ sums to zero with probability $2^{-r_k}$. If
$$
                          d\sum_{k=0}^d 2^{-r_k}<1,
$$
some product of real conjugations rules out every root and cut, and therefore **every twist simultaneously**. The rank bound supplies this for all sufficiently large $n$ since $G_0=n^{o(1)}$. The common positive-density set here is obtained from $H_\infty$, which may be smaller than $H$.

For a fixed twist $z$ with cut $k$, a uniform element of any coset of $H_\infty$ in $H$ adds a fixed vector to those equations for each $j$. Each probability is at most $2^{-r_k}$. The condition of admitting some $j$ is invariant under conjugation since all conjugates of the twist and all traces are included and permuted together. Chebotarev therefore bounds the relative density among split primes by $d2^{-r_k}$. The same argument with $m$ independent uniform elements of $H$ shows that at most
$$
            (4n^2+1)^d\big(d 2^{-\min_k r_k}\big)^m
$$
of the tuples, as a proportion, admit a common twist with a valid cut. This is a density on independently sampled split primes, **not** a probability model for the prime divisors of a Lucas term.

## Audit boundary

[Degree34.lean](Degree34.lean) checks the residue-field identity, mirror arithmetic and finite union bound. The Chebotarev, rank and twist arguments are on paper. [degree34.py](degree34.py) computes all binary ranks and independently searches for one sign vector excluding all roots and cuts using the original two sign tables. It found such a vector at all 220 indices from 31 through 250. The union estimate alone succeeded for 208 of them. A common forbidden set by itself cannot finish the proof. For instance primes splitting completely in $E$ pass every product test for every twist, and Chebotarev supplies infinitely many of them.
