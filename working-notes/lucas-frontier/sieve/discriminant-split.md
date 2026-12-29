# One discriminant test for every odd squarefree index

**Proof draft for independent review.** Fix a nonzero integer $Q$ and let $b=v_2(Q)\ge3$. Take $P>0$ coprime to $Q$ with $\Delta=P^2-4Q>0$. Put
$$
 U_0=0,\quad U_1=1,\quad U_{i+2}=P U_{i+1}-Q U_i .
$$
A witness at $n$ is a prime outside $\Delta$ dividing $U_n$ to odd valuation and dividing no earlier positive term.

**Claim.** Suppose either

* $b=3$, or
* $b=4$ and $Q/16\not\equiv 5\pmod8$.

For a set of $P$ of natural density one among the allowed coefficients, **all odd squarefree indices greater than one have witnesses simultaneously**. The same set can be taken to cover all $p^k$ with $p\equiv3\pmod4$ prime and $k\ge1$. There is no threshold on the index. The density statement concerns the coefficient $P$ for a fixed $Q$. It gives no conclusion for specific coefficients without a further check.

**Prime-power extension.** For every fixed $Q$ with $8\mid Q$ except $Q=-4t^4$ for integral $t$, a density-one set of allowed $P$ covers all $p^k$ with $p\equiv3\bmod4$ prime and $k\ge1$. This second claim has no upper bound on $b$.

Here is the check. For example it certifies $(P,Q)=(17,56)$ and $(7,-24)$ at every odd squarefree index. The positive and negative examples both survive the [earlier test modulo eight](squarefree-signs.md). What changes is that we can now test each factor of the discriminant separately.

![At P=17 and Q=56 the only candidate modulo eight is seven, a nonsquare modulo five.](discriminant-split.svg)

## 1. A finite criterion

Use any $b\ge3$. Form a list $L$ of signed squarefree odd integers $d$ whose prime factors occur to odd exponent in $Q$. Include the empty product. Use only positive signs if $Q>0$. Let $j=0$ for an odd composite squarefree index or a prime $p\equiv1\pmod4$, and $j=1$ for a prime $p\equiv3\pmod4$.

**A failure at such an index requires a single $d\in L$ satisfying**
$$
 d(1+Q/4)\equiv P^j\pmod8,\qquad
 \left(\frac{d(2P)^j}{\ell}\right)=1
 \quad\text{for every prime }\ell\mid\Delta. \tag{1}
$$
For a power $p^k$ with $k\ge2$, take $j$ as for $p$ and replace $1+Q/4$ by 1.

The test scales by linear algebra. Given the factorizations of $Q,\Delta$, take one binary variable for each eligible odd prime in $d$, and a sign variable when $Q<0$. The second test gives one linear equation per prime of $\Delta$ with $-1$ encoded by 1. The first test gives two more, applying the characters $(-1/d)$ and $(2/d)$ on residues modulo eight, which together distinguish all four units. Thus there is no need to enumerate $L$ or try individual index primes.

For $(17,56)$ we have $L=\{1,7\}$ and $1+Q/4\equiv7\bmod8$. Both values of $j$ require $d=7$. But $5\mid\Delta=65$, and $2P$ is a square modulo five whereas seven is not. For $(7,-24)$ we have $L=\{1,-1,3,-3\}$ and $1+Q/4\equiv3\bmod8$. We need $3$ or $-3$, respectively. Both fail at five since $5\mid145$ and $2P\equiv4\bmod5$.

## 2. Keeping a square class after splitting the factor

Let $\alpha,\beta$ be the characteristic roots. Suppose there is no witness. For an odd squarefree index $m>1$, write $C=\Phi_m(\alpha,\beta)$ using the homogeneous cyclotomic polynomial. Then $C=y^2$ for $y>0$ by the [return argument](return-rank.md) if $m$ is composite and the [prime-index Jacobi argument](squarefree-signs.md#prime-mp) otherwise. These arguments use $4\mid Q$ without needing an upper bound on $b$.

Use [the factorization](squarefree-signs.md#2-what-failure-would-imply) at an odd index. It provides odd integers $u,v$ with
$$
 u^2-Qv^2=y^2,\qquad \gcd(u,y)=1,\qquad u\equiv P^j\pmod8.
$$
Here $v$ incorporates the factor $P$ in the composite case. More explicitly, in that case put $4r=\varphi(m)$ and take
$$
 u+\sqrt Q v=\Phi_m(\sqrt\alpha,\sqrt\beta)
$$
with compatible roots and the other factor given by negating $\sqrt\beta$. The constant and linear terms in $\sqrt Q$ give $u\equiv P^{2r}$ and $v\equiv-\mu(m)P^{2r-1}\bmod Q$. In the prime case write $h=(p-1)/2$ and take $u=U_{h+1}$ and $v=U_h$.

Let $R,S$ be $(u+y)/2,(u-y)/2$ in odd-first order. These are coprime with $RS=Q(v/2)^2$ and $R+S=u$. If $Q>0$ both are positive since $u>0$. Write $R=d a^2$ with $a$ odd and $d\in L$, by coprimality. Then $S\equiv (Q/4)d\bmod8$, giving the first test.

The useful extra identity is
$$
 R(u\pm\sqrt Q v)=(R\pm\sqrt Q v/2)^2, \tag{2}
$$
also valid with $S$ in place of $R$. At a prime $\ell\mid\Delta$ the roots reduce to $A=P/2\ne0$ and $Q=A^2$ in $\mathbb F_\ell$. The prime is odd. If $R$ is a unit it has square class $d$. If $R$ vanishes, $S$ is a unit with the same class because $S=(Q/d)(v/(2a))^2$ and $Q$ is a nonzero square there. Consequently each **nonzero** reduction of $u\pm\sqrt Q v$ has class $d$.

* For composite squarefree $m$, the two reductions are $A^{2r}\Phi_m(1)$ and $A^{2r}\Phi_m(-1)$, since the square roots of the equal reduced roots agree up to sign. Both cyclotomic values are 1, so the class is trivial.
* For $m=p$ one reduction is $U_{h+1}-A U_h=A^h$, by $U_i=iA^{i-1}$ in the residue field. This works even if $\ell=p$.

Since $A$ has the same square class as $2P$, this proves (1). For $p^k$ apply the same prime argument to $\alpha^s,\beta^s$, $s=p^{k-1}$. Indeed $\Phi_{p^k}(\alpha,\beta)=\Phi_p(\alpha^s,\beta^s)$, so a prime other than $p$ in this last factor has original order $p^k$, and its valuation is unchanged. The prime-index Jacobi argument still excludes $p$ times a square. The new trace reduces to $P^s\equiv P\bmod8$ and the product is $Q^s$, with the same odd square classes. At each original discriminant prime the common root is now $A^s$, with unchanged square class. This proves the power version.

## 3. Why the criterion usually succeeds

Fix $Q$ and a candidate $d$. We can discard it for density one of the allowed $P$ if, for primes $\ell\nmid2Q$ with divergent reciprocal sum, there is a root $A$ of $A^2=Q\bmod\ell$ such that $dA^j$ is a nonsquare. Indeed $P\equiv2A\bmod\ell$ forces the second test to fail. For any finite subset of such primes the relative density avoiding these classes is at most $\prod(1-1/\ell)$ by the Chinese remainder theorem, tending to zero. Coprimality with $Q$ does not change this estimate and the real-root requirement omits at most finitely many positive $P$. There are only finitely many candidates.

Use the standard divergence of reciprocal primes in reduced residue classes (Dirichlet's theorem in its reciprocal-sum form). In particular independent rational square classes permit arbitrary prescribed Legendre signs away from their supports, on primes with divergent reciprocal sum. To see this, the characters for $-1,2$ and finitely many distinct odd primes have independent signs by choosing the residue modulo eight, then choosing the residues at the odd primes by quadratic reciprocity and the Chinese remainder theorem. Restrict this choice of signs to a basis of the classes being tested.

**Case $j=0$.** Unless $d$ has rational square class $1$ or $Q$, we can prescribe $(Q/\ell)=1$ and $(d/\ell)=-1$, discarding $d$. Here and below a trivial character is assigned the sign $+1$. For $b=3$ the class $Q$ cannot be represented by an odd $d$ and $d=1$ fails the first test in (1). For $b=4$ the first test requires $d\equiv5\bmod8$. The classes $1,Q$ have odd representatives congruent to $1,Q/16$ respectively, excluding both under our hypothesis.

**Case $j=1$.** Unless $Q$ is a negative square, we may prescribe $(Q/\ell)=1$ and $(-1/\ell)=-1$. The two choices of $A$ then have opposite characters, so one always discards $d$. This argument works even for $b>4$ and the prime-power test, without the first congruence of (1).

If $Q=-a^2$, $a>0$, we have $L=\{1,-1\}$. Take $\ell\equiv1\bmod4$. Write $A=ia$ with $i^2=-1$ modulo $\ell$. Then $(i/\ell)=(-1)^{(\ell-1)/4}=(2/\ell)$, so $(dA/\ell)=(2ad/\ell)$. The class $2ad$ is independent of $-1$ unless $2a$ is a square, equivalently $a=2t^2$. The latter exception would give $Q=-4t^4$ and $b\equiv2\bmod4$, impossible under the first claim's hypotheses. We can therefore force this last sign to be negative while keeping $\ell\equiv1\bmod4$. This completes the proof.

## Verification and scope

Run [audit_discriminant_split.py](audit_discriminant_split.py) with Python 3. It checks nonsquareness by recurrence and cyclotomic division in 8,355 squarefree cases and 4,300 higher prime-power cases where the tests rule out failure. It also compares the linear test to direct enumeration on 1,404 coefficient pairs. The proof uses the earlier real-root return and prime arguments, and has no Lean verification. It gives no complex-root theorem. For $b=4$, $Q/16\equiv5\bmod8$, the class of $Q$ survives both tests at $j=0$. For $b\ge5$, the class $1$ survives there. These are limitations of the test. We make no priority claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and checks.
