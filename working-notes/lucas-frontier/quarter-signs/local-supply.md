# Why almost every sequence has a finite collection of tests

[Statement, local test and examples](local-words.md) · [Computational checks](check_local_words.py)

This completes the paper argument of [Local words](local-words.md). The inputs here are elementary character theory, elementary equidistribution on a torus, and the unconditional Chebotarev density theorem for **fixed** number fields. The fields can be very large. The proof gives no practical rate of convergence. It requires independent mathematical review.

## 1. A sign that retains the last digit

Fix any odd prime $L$, put $M=L^b$, $N=L^{b-1}$, and use
$$
  G=(\mathbb Z/M)^\times/\{\pm1\},\qquad
  H=\{a\in G:a^{L-1}=1\bmod M\},\qquad G/H\simeq C_N.
$$
Here $|H|=(L-1)/2$ by cyclicity. Put $c(a)=[\cos(2\pi a/M)<0]$ and on the quotient define $C(x)=\sum_{a\in x} c(a)$ in bits, summing over the coset.

**Lemma.** For each fixed $L$ and all sufficiently large $b$, $C$ is not invariant under the unique subgroup of order $L$ in $G/H$.

*Proof.* Take compatible $L$-adic roots of unity $h_1=1,h_2,\ldots,h_d$ representing the $(L-1)$st roots modulo signs. Here $d=(L-1)/2$. Their reductions represent $H$. We need an integer $a\equiv1\bmod L$ for which the two sums at $a$ and $a+M/L$ differ. The second argument equals $a(1+M/L)$ modulo $M$, and $1+M/L$ generates the subgroup in question for $b\ge2$.

For $a$ uniform on these residues modulo $M$ consider the points
$$
                x_i=a(h_i\bmod M)/M\pmod1.
$$
They converge in distribution, as $b$ grows, to Haar measure on the subtorus of $(\mathbb R/\mathbb Z)^d$ with relation lattice
$$
       \Lambda=\{u\in\mathbb Z^d:\sum_i u_i h_i=0\text{ in }\mathbb Z_L\}.
$$
Indeed each integral Fourier mode in $\Lambda$ averages to 1. Every other mode averages to zero once $b-1$ exceeds the $L$-adic valuation of its nonzero sum, by summing over $a=1+Lj$. The lattice is saturated since $\mathbb Z_L$ is torsion-free. Fourier approximation proves the assertion.

Translation of $a$ by $M/L$ adds $t_i=(h_i\bmod L)/L$ in each coordinate. Write $c_0(x)=[\cos(2\pi x)<0]$. On the limiting torus the function
$$
                \sum_i \big(c_0(x_i)+c_0(x_i+t_i)\big)\pmod2
$$
is one on a nonempty relatively open set away from the discontinuities. To see this, each coordinate projects onto the circle and any two project jointly onto the two-torus. A relation between two would make their ratio a rational root of unity, impossible for the chosen representatives. On the fiber $x_1=1/4$, each other coordinate is therefore individually uniform under translated Haar measure on the kernel of the first projection. Choose a point there avoiding all other discontinuities. The shifted first coordinate also avoids them since $t_1=1/L$. The first coordinate varies transversely to the fiber because the projection of the subtorus is onto. Across it the first bit alone changes. This also works for $d=1$. Convergence now gives the required $a$ for all large $b$.

For $L=3$ the simpler choice $a=1$ works at every $b\ge2$. [The checker](check_local_words.py) tests the general finite difference in a small range.

## 2. Turning this sign into square-class information

Let $\zeta$ be a primitive $M$th root of unity. Work in a finite Galois field $K=F(i)$ where $F$ is totally real and $K$ contains $\mathbb Q(\zeta,i)$. For the basic assertion take $F$ to contain the maximal real subfield of $\mathbb Q(\zeta,i)$ and square roots of the positive primes of $T\cup\{2\}$. Take the compositum of just these fields. Further allowed enlargements are specified below. An element of $F$ that is a square in $K$ has constant real sign at all embeddings if nonzero. Indeed a square root $x+iy$ with $x,y\in F$ has $xy=0$.

Given a bit vector $v$ on $G$ put
$$
                   B_v=\prod_{a:v(a)=1}(1-\zeta^a).
$$
Modulo squares the representatives do not matter, since $-1$ and $\zeta$ are squares in $K$. Suppose that the projection $V$ of $v$ in the group algebra of $G/H$ is nonzero at every primitive $N$th root in characteristic two. **Then $B_v$ is not a square in $K$.**

Otherwise the automorphism $\zeta\mapsto\zeta^2$, extended to $K$ by normality, shows that $\prod_{a:v(a)=1}(1+\zeta^a)$ is a square, by taking the quotient. Multiply each factor by the square $\zeta^{-a/2}$, where division by two is modulo $M$. The resulting product of real traces belongs to $F$. Its sign bit under the embedding indexed by $u\in G$ is
$$
                    \sum_a v(a)c(ua/2).
$$
It would be constant. Summing over $H$ in the variable $u$ shows that $\sum_x V(x) C(yx/2)$ is constant on the quotient. On the other hand the lemma in §1 says $C$ has a nonzero Fourier coefficient at some primitive $N$th root: all the imprimitive characters are trivial on the order-$L$ subgroup, and the transform is invertible since $N$ is odd. The correlation has a nonzero coefficient there too, since inversion of that root preserves primitivity and the shift by 2 contributes a unit. This contradiction proves the assertion.

## 3. Obtaining actual rational primes

Fix $\epsilon>0$ and the prescribed finite set $T$. Choose an odd prime $L\notin T$, then $b$ sufficiently large for §1, for $1/N<\epsilon/2$, and so that $p^{L-1}\not\equiv1\bmod M$ at every $p\in T\cup\{2\}$. This last condition holds eventually since none of the positive integers $p^{L-1}-1$ vanishes.

For each even vector $v$ in §2 satisfying the primitive-frequency condition, choose the nontrivial element over $K$ in $K(\sqrt{B_v})$. Lift it to an automorphism of the finite Galois extension
$$
         E=K\big(\sqrt{1-\zeta^a}: a\in (\mathbb Z/M)^\times\big).
$$
This is normal over the rationals because the full list of conjugates is present. Chebotarev gives a positive-density set of rational primes $l$ with the chosen conjugacy class. For each such prime choose a place of $E$ whose Frobenius equals the chosen lift. Outside finitely many primes, $l$ splits completely in $K$, and $g=\zeta\bmod l$ has order exactly $M$ in $\mathbb F_l^\times$. We have $l\equiv1\bmod4M$. Each prescribed prime is a nonzero square there. The word $f_l(a)$ of [Local words §2](local-words.md) is fixed throughout this set of primes because the chosen lift acts on each selected square root by the same sign throughout. In particular $\langle f_l,v\rangle=1$.

There are finitely many vectors. We may use one prime per vector and $k$ extra copies of a single word, always at distinct primes, where $2^{-k}<\epsilon/2$. There is at least one vector to use, for example the sum of the identity basis vector and a generator of the quotient lifted to $G$. This gives the required separation and redundancy as soon as the sequence realizes the corresponding ratios. Different vectors may use overlapping prime sets. No disjointness assumption on the Chebotarev sets is needed.

## 4. Realizing the collection for typical coefficients

For a chosen $l,g$, the required condition is $P^2g=Q(1+g)^2\bmod l$, with $l\nmid Q$. Exactly $l-1$ pairs of residues work, one for every nonzero $P$. Their probability is $(l-1)/l^2$. If $P$ is fixed nonzero, delete its prime divisors and the probability over $Q$ is $1/l$. If $Q$ is fixed nonzero, include $\sqrt{|Q|}$ in $F$ before applying §3, and delete the primes dividing $Q$. There are then two choices of $P$ since $g$ has odd order and $-1$ is a square, giving probability $2/l$.

Each required word therefore has a divergent sum of realization probabilities, by positive prime density and partial summation. For any **finite** selection of primes, CRT gives independence in the limit over an expanding signed box or on a fixed line. For each required word and each required copy, allocate a disjoint finite batch of primes with sum of probabilities as large as desired. The limiting probability of missing a whole batch is at most the exponential of minus that sum. A finite union bound makes the total loss arbitrarily small. Then take the box size to infinity. This proves density one of realization. Restricting to eligible pairs preserves density one since eligibility has positive density in the box and on each fixed nonzero line. Taking just one successful residue condition per batch also gives explicit congruence classes once the primes have been selected. The prime set construction in [Local words §3](local-words.md) finishes the proof.

## 5. The family designed to erase a quarter difference

Take $P=4(s+1)$, $Q=s$ with $s$ prime. The same conclusion holds for a relative density one set of such primes. In the construction of $F$ adjoin, for all units $a$ modulo $M$, the square roots of
$$
                      64-(2+\zeta^a+\zeta^{-a}).
$$
These elements are totally positive. Adjoining all the indicated roots keeps the field totally real and makes $K$ normal. Thus §2 still applies. Put $\lambda=2+g+g^{-1}$. The congruence for $s$ becomes
$$
                       16(s+1)^2=\lambda s.
$$
It has two distinct nonzero solutions for all but finitely many of the selected auxiliary primes. Its discriminant $\lambda(\lambda-64)$ is a square by splitting, since $\lambda=(g^{1/2}+g^{-1/2})^2$, and the negative sign is a square. The leading and constant coefficients are 16. This time the probability is $2/(l-1)$ among prime inputs by the prime number theorem in fixed progressions. The same finite-batch proof works.

Moreover, for almost every such $s$, some prime $q>30$ in the resulting allowed set divides $s-1$. To see this, first fix the finite batches giving arbitrarily small loss. There are only finitely many resulting choices of test collections. For **each** of their positive-density prime sets $\mathcal A$, the reciprocal sum diverges. The fraction of prime $s$ avoiding $s\equiv1\bmod q$ for all $q$ in any fixed finite part above 30 tends to $\prod_q(1-1/(q-1))$. Let that part grow after taking the limit, and take a finite union over collections. This proves the claim without assuming independence between the tests and the resulting prime set.

At such a $q$ the quarter test vanishes because the missing multiplier $s$ is 1 modulo $q$. The local tests still certify all indices above 30 generated by $\mathcal A$, including $q$ itself and every power of $q$. This gives an unbounded counterpart to the [finite-interval argument](box-sieve.md).
