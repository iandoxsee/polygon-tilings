# Reading a folded interval with both prime coordinates

**Proof draft.** Fix coprime nonzero integers $P,Q$ with $Q\equiv2\bmod4$ and write
$$
 U_0=0,\qquad U_1=1,\qquad U_{i+2}=PU_{i+1}-QU_i .
$$
A witness at $n$ means a prime outside $P^2-4Q$ dividing $U_n$ to odd order and dividing no earlier positive-index term.

Take odd primes $p<q$ with $p\equiv3\bmod4$. Let $h$ be an odd divisor of $q-1$. Suppose
$$
 p-1>3(4h-1),\qquad
 2^j\equiv-1\pmod{(p-1)/2},\qquad
 2^j\equiv-1\pmod{\operatorname{oddpart}(q-1)/h}
 \tag{1}
$$
for the **same** $j\ge0$, allowing modulus one.

**Claim.** Subject to the cited arithmetic inputs, there is a witness at
$$
                  n=2^c p^a q^b
      \qquad(a,b\ge1,\ c\ge0).
$$
There is no exclusion on the residue of $q$ modulo $p$ or the order of $p$ modulo $q$. For example,
$$
           p=18899,\quad q=357191101=p^2+p+1,\quad h=175
$$
works with $j=5527665$. The moduli are $9449$ and $510273$. The odd part of $q-1$ contains $7$, where no power of two is $-1$. Thus the ordinary inversion condition at $q$ alone does not apply. These inputs still have restrictions, notably the common exponent in (1).

The idea is to retain one row for each smaller-prime coordinate. Across consecutive rows the two ends of an interval can change their integer quotients only twice. In a block with fixed quotients the Fourier coefficients are sums of a few exponentials in the row number. The same row observed at two frequencies removes an unknown bit. A Vandermonde matrix then forces an entire interval to be empty or full.

![Over a block of consecutive rows the identical range of t produces a Vandermonde system.](vandermonde-rows.svg)

## 1. A combinatorial statement

This step does not require $p\equiv3\bmod4$ or the two congruences. Let $m=pq$, $0\le K\le(m-1)/2$, and let $B\subset\mathbb F_q^\times$ be a multiplicative subgroup containing $-1$. Put $b_0=|B|$. Assume $b_0<q-1$ and
$$
                         p-1>3(2b_0-1).
$$
For $1\le s<p$ put
$$
 I_s=\{t\in\mathbb Z:|s+pt|\le K\},\qquad
 W_s(a)=\sum_{t\in I_s}[\,s+pt\equiv a\bmod q\,]\pmod2 .
$$
Suppose for each $s$ we have a bit $\lambda_s$ with
$$
              \sum_{w\in B}W_s(a/w)=\lambda_s
              \quad(a\ne0\bmod q).                                  \tag{2}
$$
Then $K=0$ or $(m-1)/2$.

Indeed both endpoints of $I_s$,
$$
             \left\lceil\frac{-K-s}{p}\right\rceil,\qquad
             \left\lfloor\frac{K-s}{p}\right\rfloor ,
$$
change at most once as $s$ runs from $1$ to $p-1$. Some block of at least $2b_0$ consecutive values has a fixed interval $I$. In characteristic two the left side of (2) vanishes at $a=0$ by evenness of $b_0$. Choose a primitive $q$th root $\omega$ in $\overline{\mathbb F}_2$ and write $A(X)=\sum_{t\in I}X^t$. Summing against $\omega^a$ over the whole grid gives
$$
               \sum_{w\in B}(\omega^w)^s A(\omega^{pw})=\lambda_s
$$
on this block, since $\sum_{a\ne0}\omega^a=1$. Repeat with $\omega^v$ for $v\notin B$, $v\ne0$, and add. The unknown bits disappear, leaving
$$
              \sum_{w\in B\cup vB}(\omega^w)^s A(\omega^{pw})=0 .
$$
The $2b_0$ frequencies are distinct and nonzero. Taking $2b_0$ consecutive rows gives an invertible Vandermonde matrix times an invertible diagonal matrix. Hence every coefficient vanishes. A consecutive interval of at most $q$ terms sums to zero at a primitive $q$th root only for length zero or $q$, by the geometric series formula.

If a row has length zero, $2K+1<p$. If $K>0$, row $s=1$ contains just $j=1$ among the integers $j=s+pt$ in $[-K,K]$. Its orbit sum is supported on $B$, contradicting constancy. If a row has length $q$, $2K+1>(q-1)p$. In the full centered period $[-(m-1)/2,(m-1)/2]$ fewer than $p$ consecutive positions cyclically have been omitted. If any are omitted, the row of $j=(m-1)/2$ loses precisely that one position. Its $q$-coordinate is nonzero and the full row met every $q$-coordinate once, so its orbit sum changes on just one coset of $B$. This also contradicts (2).

## 2. Why reciprocity retains the rows

Use [Granville, Theorem 3](https://arxiv.org/abs/1212.6306) for real roots. For complex roots the [squarefree result](squarefree-complete.md) handles $a=b=1,c\le1$ and [the stride-two result](four-complex.md) handles $a=b=1,c=2$. Put $N=p^a q^b$, so $n=2^c N$. Use $K_d=\mathbb Q(\zeta_d+\zeta_d^{-1})$. For a primitive $n$th root $z$ take
$$
    A_n=P^2-2Q-Q(z+z^{-1}),\qquad Z=\operatorname{Norm}_{K_n/K_m}A_n.
$$
Its norm to the rationals is the homogeneous cyclotomic factor. Suppose no witness exists.

Here are the arithmetic facts needed from [the order comparison](compression.md#arithmetic-inputs) and [the even comparison](mixed-reflection.md#2-where-the-prefix-ends). The odd valuations of $A_n$ are even except possibly at a single degree-one place above $q$. Indeed vanishing at a prime $\ell$ specifies the residue of the integral trace generator, and the order of the reduced root ratio is $n/\ell^{v_\ell(n)}$. Only $q$ among the odd index primes can occur, since $q>p+1$. Outside the index an odd valuation would give a witness. Also $Z\equiv1\bmod4$ at two. For $c\le1$ remove a repeated odd prime at the first norm step, and for $c\ge2$ remove a factor two first. The trace of the root sum vanishes because all lifts at that step are primitive. The constant term $P^2-2Q$ is one modulo four and all terms with two factors $Q$ vanish modulo four. Further norms preserve this.

The Galois group at $m$ is
$$
       G=(\mathbb F_p^\times\times\mathbb F_q^\times)/\{\pm(1,1)\}.
$$
For an automorphism $\sigma$ acting at the $q$ coordinate only, $D=\sigma Z/Z$ has even valuations at every odd place. Indeed $\sigma$ lifts to inertia at $q$ by acting only on the $q$-power roots, so it preserves the exceptional place if present. At two $D\equiv1\bmod4$. By Hilbert reciprocity applied to $D$ and each conjugate, its vector $v$ of negative signs satisfies $vv^*=0$ in the binary group algebra of $G$, where star acts by inversion. Odd finite symbols are trivial by valuation parity. At two adjoining the square root of a unit congruent to one modulo four gives a split or unramified algebra, so units pair trivially. The infinite symbols give exactly the autocorrelations.

Let $H\subset\mathbb F_q^\times$ have order $h$, and put $B=\{\pm1\}H$. Since $p\equiv3\bmod4$, each element of $G$ has exactly one representative with a square at $p$. Thus $G$ identifies with $A_p\times\mathbb F_q^\times$, where $A_p$ is the odd-order subgroup of squares modulo $p$. Project $v$ to $A_p\times(\mathbb F_q^\times/H)$, summing over fibers. Its product with its inverse is still zero. We claim its further projection identifying opposite signs at $q$ is zero.

Write $(q-1)/h=2^d e$ with $e$ odd and $d\ge1$. Evaluate the $A_p$ coordinate at any character $\chi$ over $\overline{\mathbb F}_2$, writing $w_\chi(T)$ in a cyclic coordinate on the other factor. Then
$$
          w_\chi(T)w_{\chi^{-1}}(T^{-1})=0
          \pmod{(T^e-1)^{2^d}} .
$$
At each $e$th root $\xi$ the two factors have the same multiplicity. Indeed the same Frobenius power in (1) sends $\chi$ to $\chi^{-1}$ and $\xi$ to $\xi^{-1}$. Hence $w_\chi$ is divisible by $(T^e-1)^{2^{d-1}}$, precisely the vanishing after the further projection. This holds for all $\chi$, and the order of $A_p$ is odd, proving the claim by Fourier inversion.

The vector $v$ is a difference of the signs of $Z$ under an arbitrary change of $q$ coordinate. Thus summing those signs over $B$ gives a constant in the $q$ coordinate **for each fixed row at $p$**. Although we used square representatives, the statement holds for every nonzero $s\bmod p$ since simultaneous negation leaves the sign unchanged and $-1\in B$.

## 3. The common interval and the last step

The individual signs at $m$ used above are computed before summing over the rows. For $c=0$ take $z=\zeta_N$, and for $c=1$ take $z=-\zeta_N$. At the embeddings $1\le j<N/2$ prime to $N$, the negatives form a prefix or a suffix, respectively, by monotonicity of the cosine. A suffix differs from a prefix by a constant. Projecting to $m$ sums signs of positions in each opposite pair modulo $m$. Complete periods contribute zero, and reflection in $m$ folds the residual prefix through $k$ to
$$
            K=\min(k\bmod m,m-1-(k\bmod m)).
$$
Up to a constant the sign at residue $r\bmod m$ is $[|r|_m\le K]$, where $|r|_m$ is the least absolute residue in magnitude.

For $c\ge2$ take $z=\zeta_n$. The negative signs form a prefix ending at $k$ on the odd positions prime to $m$. Fold as above but modulo $2m$ to length $K_0=\min(k\bmod 2m,2m-1-(k\bmod 2m))$. Each residue $r$ modulo $m$ has exactly one odd lift modulo $2m$. To count the positive positions in the pair $\pm r$, it is equivalent to count odd positions in $[-K_0,K_0]$ congruent to $r$ alone. Put
$$
            K=\left\lfloor\frac{m-K_0-1}{2}\right\rfloor .
$$
The substitution $j=m-2y$ gives $K<y<m-K$. Thus the sign at $r$ is the complement of $[|-r/2|_m\le K]$, with division taken modulo $m$. In particular the rescaling is the same in both prime coordinates.

By CRT, the centered indicator at the residue with coordinates $(s,a)$ is precisely $W_s(a)$ from §1 for $s,a$ nonzero. Constants cancel on summing over $B$, and simultaneous rescaling merely permutes rows and columns. This proves (2). Since $b_0=2h$ and $q>p$, (1) gives the size hypotheses there. Therefore $K=0$ or $(m-1)/2$.

In either case the signs of $Z$ are constant on $G$. Their projection to $K_q$ vanishes, by the even relative degree $p-1$. The possible exceptional valuation has to be even. To see this, pair the norm down to $K_q$ with the sine unit $E_r(\zeta_q)$ for an odd positive $r$ nonsquare modulo $q$, as in [the lower unit test](windows.md#1-what-a-missing-witness-would-imply). At $q$ the unit reduces to $r$ and the possible exceptional place upstairs has residue degree one. All other finite symbols are trivial and the projected signs vanish, so an odd valuation would contradict reciprocity.

For $c\le1$ the cutoff now has one of the three residues $0,-1,(m-1)/2\bmod m$, with no odd exceptional valuation. The [two-prime exclusion, §§4–5](mixed_rigidity.md#4-testing-a-repeated-prime) finishes. For $c\ge2$ the original cutoff can be moved to a multiple of $m$ without crossing any unit. Indeed $K=0$ means $K_0=m-1$ or $m-2$, and $K=(m-1)/2$ means $K_0=0$. Apply [the transposed quarter and inverse-slope argument](sampled-quarter.md#4-returning-to-the-sampled-sequence). That argument only needs these endpoint and valuation conclusions for the two odd primes here, both larger than seven.

The [finite checks](audit_vandermonde_rows.py) illustrate the row calculation and verify the example. This is a paper argument relying on the linked drafts, with no end-to-end Lean verification or priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
