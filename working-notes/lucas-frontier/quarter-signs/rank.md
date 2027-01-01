# An odd character in the sign pairing

Research draft for review. The input about Lucas sequences is the [common quarter criterion and coefficient domains](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/peeling.md). This note proves a sufficient condition on its binary signs. It develops the [quotient rank and tree argument](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/tree_extension.md) with a nontrivial odd-order character. It does not give a uniform lower bound for the full signature rank.

## Concrete consequence

Take $Q=3$, $P$ even, $3\nmid P$, $P^2>12$. Begin with any nonempty prefix of
$$
 73,\ 521,\ 1049,\ 1433,\ 6569,\ 19273,\ 43481,\ 129529,\ 1042121,\ 1543513,\ 3216233,\ldots
$$
The construction below continues forever. One can also adjoin **any** finite set of odd primes $s$ with $s^8\not\equiv1\pmod{73}$. Give every selected prime an arbitrary positive exponent, and multiply by any power of two. The common quarter test passes for every such index. Subject to the project's arithmetic drafts this gives a primitive divisor of odd multiplicity outside the discriminant. More generally this works in any applicable row of the coefficient table when every missing coefficient prime passes the same eighth-power test.

All primes of the displayed chain are $9\bmod16$. In particular none can supply the required $c_i=1$ in the earlier tree criterion. The test projected onto 73 alone also ceases to suffice along the chain. This comparison is with those specific sufficient conditions. No claim is made that every other earlier argument fails.

## The sign calculation

Take odd squarefree $M$, with distinguished prime $p_0\mid M$. Put $G_M=(\mathbb Z/M)^\times/\{\pm1\}$ and in its binary group algebra write
$$
 C_M=\sum_{j\in G_M}[M/4<|j|_M]\,[j],
$$
where $|j|_M$ is the least absolute residue magnitude. Write $*$ for inversion. On the unit inputs $T_M(2x,M+2)$ equals the autocorrelation of $C_M$, since the two floors at each position differ modulo two by $[M/4<|xj|_M]$. Thus failure of the common test implies
$$
 (1+[2])\prod_{\ell\in S}(1+[\ell])\ C_M^* C_M=0.             \tag{1}
$$
Here $S$ is the set of missing coefficient primes, or any specified list of external odd prime multipliers. Reversing a difference only multiplies by a unit. This uses $\delta_2$ directly on the quarter word. Alternatively $\delta_4$ from [All levels](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/all-levels.md) suffices for the family above.

For a prime $s\mid M$ with $N=M/s>1$, reduction gives
$$
 C_M\longmapsto (1+[s]) C_N.
$$
Indeed the sum over all $s$ lifts of a label $j$ is $[N/4<|j|_N]$ modulo two by summing $\lfloor4(j+iN)/M\rfloor-\lfloor2(j+iN)/M\rfloor$ for $0\le i<s$. The correction is $s-1$, even. Delete the multiple of $s$, which has the value of the quarter word at $j/s$ modulo $N$. Folding changes none of this because $j$ and $-j$ have disjoint lifts.

Let $F$ be a finite field of characteristic two containing the values of an odd-order character $\chi$ of $G_{p_0}$. Assume $C_{p_0}(\chi)$ and $C_{p_0}(\chi^{-1})$ are both nonzero. For each $p_i\mid M$ let $h_i$ be the two-part of $(p_i-1)/2$ and $a_i(j)$ the exponent of $j$ with respect to a chosen generator modulo $p_i$. Project to
$$
 R=F[x_i:p_i\mid M]/(x_i^{h_i}),\qquad [j]\mapsto\chi(j)\prod_i(1+x_i)^{a_i(j)}.
$$
All local minus signs map to one. Use $\chi^{-1}$ for the companion projection. These algebra maps are onto by CRT, or by separating powers of odd and even order. Inversion swaps the projections and substitutes $x_i\mapsto x_i/(1+x_i)$, which preserves the lowest homogeneous part.

### Full rank with no restriction on the number of primes

If $\chi(p_i)\ne1$ at every additional prime, setting every $x_i=0$ gives the constant term
$$
 C_{p_0}(\chi)\prod_{i>0}(1+\chi(p_i))\ne0.
$$
Hence $C_M$ is a unit in both projections. In particular the image of the scalar-extended full sign span $B_M$ has dimension **exactly** $\prod_i h_i$ over $F$ in each, since it contains $C_M$ and its translates. Even retaining the full Sylow 2-subgroup of $G_M$ instead of this quotient works by the same argument, since its group algebra over $F$ is local.

Thus in either quotient a single nonzero image of the difference operator in (1) suffices. For example, discard multipliers on which $\chi$ is nontrivial. If the remaining nonsquare vectors on coordinates with $h_i\ge2$ are independent over $\mathbb F_2$, the product of the remaining differences has a nonzero squarefree lowest coefficient given by a nonsingular minor. This suffices even if some external primes act trivially at the distinguished prime itself. This is a quotient obstruction to orthogonality irrespective of the global rank.

For example take $M=73\cdot5$ with the character below, and $S=\{293\}$. The multiplier 293 is 1 modulo 73 and a nonsquare modulo 5. The coefficient of $x_5$ in its difference is nonzero, so the combined test passes. The separate projection to 73 loses the 293 difference. The separate projection to 5 also fails because the differences by 2 and 73 have zero product on the group of order two.

### A chain in the kernel

Now let $M=p_0\cdots p_k$ and assume $\chi(p_i)=1$ for $1\le i\le k$. Assume $h_i\ge4$ for $0\le i<k$, and for each $1\le i\le k$ require $p_i$ nonsquare modulo $p_{i-1}$ and square modulo every $p_j$ with $j<i-1$. No requirement on the last length $h_k$ is needed. Assume $\chi(2)\ne1$ and $\chi(\ell)\ne1$ for $\ell\in S$.

In either projection, $C_M$ has degree at least $k$, and its degree-$k$ coefficient at $Z=x_0\cdots x_{k-1}$ is the corresponding nonzero seed value. For the degree assertion allow an arbitrary set of $k$ primes in the kernel with no edge conditions. Induct on $k$. Every monomial of degree less than $k$ misses at least one of the $k$ added variables. Setting such a variable to zero deletes that prime by the norm formula and inserts a difference of positive degree. This proves the degree assertion. For the specified coefficient set $x_k=0$. The inserted factor has degree-one part exactly $x_{k-1}$ by the square assumptions. The coefficient is therefore the preceding prefix coefficient, proving the claim.

To justify squaring this coefficient when the two character values differ, the following detail is essential. In the projection to $x_k=0$, the degree-$k$ terms of the two words need not be proportional. To obtain $Z^2$ in their product, both factors already supply $x_{k-1}$ from the last norm. Neither remaining factor can supply any further $x_{k-1}$. Set $x_{k-1}=0$ in both prefix words and repeat down the chain. This forces coefficient $C_{p_0}(\chi)C_{p_0}(\chi^{-1})\ne0$. Truncation preserves $Z^2$ by the length hypotheses. Multipliers in (1) have nonzero constant terms and no lower-degree terms of the product can interfere. This contradicts (1).

Arbitrarily many other prime factors with $\chi(s)\ne1$ can now be reintroduced. Setting their variables to zero inserts only units. To lift to arbitrary positive exponents in the odd part $m$ with radical $M$, take $x=(m/M)y$ in the original $T_m$ and lift the multiplier $u$. The summand is periodic modulo $M$, invariant under reflection, and the quarter interval reduces to the same quarter by folding since $m/M$ is odd. Thus a passing test at $M$ suffices.

### An exact recursion beyond chains

Even with extra edges the same coefficient admits a recursion. Assume $h_i\ge4$ everywhere, and use only added primes in the character kernel. For any subset $V$ containing 0 let $M_V$ denote the product on that subset. Define $A(V,t)$ as the coefficient of $\prod_{i\in V\setminus\{t\}}x_i^2$ in the projected $C_{M_V}^*C_{M_V}$. For $t\ne0$,
$$
 A(V,t)=\sum_{j\in V\setminus\{t\}} b_j(p_t) A(V\setminus\{t\},j),
$$
where $b_j(p_t)$ denotes the nonsquare bit of $p_t$ modulo $p_j$. Indeed projecting away the terminal variable multiplies the smaller product by a difference and its inverse. Their leading part is the square of $\sum b_j(p_t)x_j$ and hence the sum of $b_j(p_t)x_j^2$. Higher degrees cannot contribute by the degree bound. Thus each term deletes the terminal and specifies the next terminal. A nonzero answer suffices under the multiplier conditions above.

Stop when the terminal is 0. The residual $A(V,0)$ for $|V|>1$ is a separate input since one cannot project the character away. Therefore it would be incorrect to replace the answer unconditionally by a Hamiltonian path count. This recurrence is useful when every path to 0 leaves only a small residual set. In particular any finite initial configuration with one nonzero terminal coefficient can grow indefinitely by appending a chain of primes in the kernel joined only to the latest terminal among preceding vertices. Repeated applications give exactly the initial coefficient, regardless of length.

### The example

For $p_0=73$ take generator 5 and send it to a primitive ninth root $w$ in characteristic two. The quarter word collapses to $w^2+w^4+w^6+w^8$, nonzero since it is $w^2(1+w^2)^3$. The same works for the inverse. Here $2=5^8$ and $3=5^6$ modulo 73, so both act by nontrivial scalars. The kernel is exactly $s^8=1\bmod73$. Choose each new prime $9\bmod16$ and prescribe the required residue types at earlier primes. At 73 choose the generator power $5^9$ at the first step and $1$ thereafter. CRT and Dirichlet give infinitely many choices at each step. The displayed sequence uses the least larger prime satisfying the residue types, allowing any compatible kernel element at 73.

For comparison, projecting to 73 alone brings every chain prime into the list of differences. The first has order dividing four in $G_{73}$, and the next two have order at most two there (their exponents are even multiples of 9). The product of these three differences already vanishes in the binary group algebra of $G_{73}$, since in a cyclic group of order four they cost at least $1+2+2$ powers of the augmentation generator. The chain calculation therefore retains information that projection to its seed loses.

### A disconnected example

The finite residual can be useful even when there is no path between two initial primes. For $V=\{73,1753\}$, character as above, $1753\equiv1\pmod{73}$ so there is no edge. Set $x_0=0$ in each projected word. Its constant term is zero, while the linear coefficient in $x_{1753}$ is
$$
 \sum_{M/4<j<M/2,\ (j,M)=1,\ (j/1753)=-1} w^{\pm a_0(j)}
 = w+w^2+w^4, \qquad M=73\cdot1753.
$$
Here $(j/1753)$ is a Legendre symbol. Both signs give this value by the finite check using $w^6=w^3+1$. Therefore $A(V,0)=(w+w^2+w^4)^2\ne0$. Start at these two primes, then append any prefix of
$$
 4297,\ 4937,\ 22073,\ 33289,\ 60617,\ldots
$$
requiring each prime to be a square at 1753 and joined only to the previous terminal (initially 73) among the other preceding primes. Impose the same character kernel and $9\bmod16$ conditions as before. This continues indefinitely by CRT and Dirichlet. The vertex 1753 remains isolated by reciprocity. The recursion still gives a nonzero coefficient, so the same conclusions, including arbitrary extra primes outside the kernel, hold for this family too.

### Scope

The proof certifies selected character components. It does not establish that any arbitrary set of primes admits a suitable seed and ordering, or that a fixed sequence has a complete tail. The main next target is to understand the residual coefficients $A(V,0)$ at the seed. The [finite checker](check_rank.py) evaluates the disconnected residual, tests the first edge by summing the actual quarter word at $73\cdot521$, verifies the seed and chain conditions, and checks an independent full-rank example.
