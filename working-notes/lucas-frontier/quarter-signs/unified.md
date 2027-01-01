# Two moving primes with an arbitrary multiplier on small support

[Prime pairs](combined-lines.md) · [One moving prime](../sieve/moving-prime.md) · [Height and sign](support-box.md) · [Independent finite checks](check_unified.py)

**Proof draft for review.** Fix any eligible Lucas sequence, real or nonreal. For all but $O_{P,Q}(X^{0.983})$ primes $p\le X$, choose **afterwards** any distinct prime $q\le X$ satisfying
$$
 0<|Bq-Ap|\le X^{0.27},\qquad 1\le |A|,B\le X^{0.03},\qquad (A,B)=1.
$$
Choose any positive integer $m$ with $r=\operatorname{rad}(m)\le X^{0.03}$. Then the following indices above 30 have witnesses, simultaneously.

* If $|A|\ne B$, **every $mpq$**, even when $m$ is even.
* For odd $m$, **all $mp^i,mq^j$** with $i,j\ge1$, and **$mpq$** also for $|A|=B$ provided $4\mid Bq-Ap$.

* For **all** $m$ in the budget and **any** distinct $p,q\in(Y,X]$ with $Y=X^{100/161}$, even off the lines, every $mp^i q^j$ with $i,j\ge2$ and $i+j\ge5$ works for sufficiently large $X$.

For instance with $q=2p+1$ one may insert any fixed multiplier, with every combination of positive exponents on its prime support, for all sufficiently large scales outside the exceptional centers. There is no bound on the number of primes of $m$ independent of $X$. The theorem counts centers regardless of the number of choices tested. It does not bound the largest exceptional center or assert the mixed result for arbitrary powers of both large primes.

## 1. Counting candidate multipliers and returns

Fix one line $Bq-Ap=h$. Put $Y=X^{100/161}$ and discard the $O(Y)$ centers with either prime at most $Y$, by injectivity. Now $(m,pq)=1$. There are at most $X^{0.33+o(1)}$ lines.

At $mpq$ only the larger index prime can return by [the elementary order test](local-words.md). For instance if $q$ returns then $mp\mid q\pm1$, so $p\mid h\pm B$, whence $h=\mp B$. Moreover $B(q\pm1)=Ap$ implies $m\mid A$. Similarly a return at $p$ requires $h=\pm A$ and $m\mid B$. There are only $O(X^{0.06})$ lines allowing returns. At either type of return $m\le X^{0.03}$.

At a failure with no index prime in $C_{mpq}$, [the sign and height argument](support-box.md) gives
$$
                 C_{mpq}=y^2,\qquad mpq\ll_{P,Q}(rpq)^2.
$$
Consequently $\log m=O_{P,Q}(\log X)$. Across the whole box of prime pairs, at most $X^{0.03+o(1)}$ candidate multipliers suffice, including returns. Indeed for each $r$, $\omega(r)=O(\log X/\log\log X)$ and the sum of all exponents is $O(\log X)$, giving $X^{o(1)}$ possibilities by the binomial bound. This is the step that permits unbounded input exponents.

## 2. Reflection after reducing the multiplier to its radical

Use [Prime pairs §§1–3](combined-lines.md) with exactly the same auxiliary primes $\ell-1=sR$ and $g=\gamma\zeta$. Put $w=m/r$, $G=g^w$, $\Gamma=\gamma^w$, $\xi=\zeta^w$. Since $R>Y^{0.61}$ exceeds every prime of $m$, $\xi$ still has order $R$. At an actual pair the replacement for the four-factor score is
$$
 T_\ell=\chi\left(\prod_{d\in\{1,p,q,pq\}}\Phi_r(G^d)\right).
$$
Indeed $\Phi_{mpq}(T)=\Phi_m(T^{pq})\Phi_m(T)/(\Phi_m(T^p)\Phi_m(T^q))$ and $\Phi_m(T)=\Phi_r(T^w)$. This includes $m=1$ with $\Phi_1(T)=T-1$. All four factors are nonzero because $R\nmid pq$ and $R\nmid r$. The homogeneous prefactor is square.

Fix the line parameter modulo $s$ as there and reflect $x\mapsto u+v-x$ modulo $R$. The constant and product corners cancel in the product of scores, outside $x=u,v$. The four remaining factors are
$$
 \Phi_r(U z^B),\quad
 \Phi_r(V z^A\xi^{A(u-v)}),\quad
 \Phi_r(U z^{-B}\xi^{B(v-u)}),\quad
 \Phi_r(V z^{-A}),
$$
with $U=\Gamma^p,V=\Gamma^q,z=\xi^{x-u}$. Replace $z$ by $y^s$. All primitive $r$th roots have trivial $R$-component. Thus the first and last root sets have $y^s$ of trivial $R$-component and the middle two require component $\xi^{v-u}\ne1$. This applies over the algebraic closure as in Prime pairs. All nonzero roots of each individual factor are simple since $\ell\nmid srAB$. For unequal slopes the first and last have respectively $sB\varphi(r)$ and $s|A|\varphi(r)$ roots, so some root is simple in the product.

For equal absolute slopes and odd $m$, $4\mid\operatorname{ord}(\Gamma)$ since $w$ is odd. A common root of the first and last would force $\Gamma^{p+q}$ for $A=1$ or $\Gamma^{p-q}$ for $A=-1$ to be an $r$th root of unity. But the indicated exponent is 2 modulo 4 by the restriction on $h$. Its power has even order, impossible.

After clearing poles by a square, degree is $O(sr(|A|+B))=o(\sqrt\ell)$ since $0.06<11/161$. The same Weil estimate, reflection and common-$s$ large sieve therefore bound the exceptional centers by $O_{P,Q}(X^{100/161}\log^2 X)$ per line and multiplier for a square, including failures at returns if the returning valuation is even.

For a prime times a square use [Prime pairs §4](combined-lines.md) with $Z=X^{1/4}$, replacing its score by the one above times the Legendre symbol of the returning prime. Here discard primes $\ell$ dividing $U_m$, costing $O_{P,Q}(m)=O_{P,Q}(X^{0.03})$ since a return forces $m$ small. The order of $g$ is smaller than both $p,q$ and does not divide $m$, so $g^{mpq}\ne1$ and none of the four factors vanish. Periodicity modulo $\ell-1$ and the independent affine factor modulo $\ell$ are unchanged. Thus the cost is $O_{P,Q}(X^{3/4}\log X)$ per such line and multiplier.

## 3. The two single-prime families

For clarity we give the count needed when summing over partners, as a qualitative power saving would be insufficient. Consider $mp^i$ with $m$ odd. For $m=1$ use the [single-prime estimate](../sieve/few-supports.md), costing $O_{P,Q,\epsilon}(X^{100/161+\epsilon})$ for any fixed $\epsilon>0$. For $m>1$ a return forces $p\mid U_m$ and $m\mid p\pm1$. Thus $m\le X+1$ and for each $m$ at most $O_{P,Q}(\min(m,1+X/m))=O_{P,Q}(\sqrt X)$ primes occur. Without returns the same height estimate gives $mp^i\ll_{P,Q}(rp)^2$, so $i\le2$ for large $X$ and again at most $X^{0.03+o(1)}$ multipliers need consideration.

For $i=1$ the two factors are $\Phi_r(G^p),\Phi_r(G)$. The second is nonzero and the first, on each fixed unit residue class modulo $s$, gives a simple-root polynomial $\Phi_r(U y^s)$ of degree at most $rs$ in the auxiliary field. For $i=2$ the two factors are $\Phi_r(G^{p^2}),\Phi_r(G^p)$. Reflect $p\bmod R$ to its negative keeping $p\bmod s$ fixed. The first factor cancels and the remaining two $\Phi_r(U y^{\pm s})$ have disjoint root sets since $U^2$ has even order. These are exactly the fixed-sequence tests of [One moving prime §3](../sieve/moving-prime.md). The common-$s$ count costs $O_{P,Q}(X^{100/161}\log^2 X)$ per multiplier in each case. The estimate for $mq^j$ transfers to centers by injectivity on the line.

## 4. High exponents and the final count

If $i,j\ge2$, there is no return. Removing any one prime power leaves at least $Y^2>X+1$, contradicting the order test. The height bound at failure gives
$$
                   mp^{i-2}q^{j-2}\ll_{P,Q} r^2 .
$$
Since $m\ge r$ and $Y>X^{0.03}$ by a fixed power this proves the off-line assertion. For $i=j=2$ it gives only $m\ll_{P,Q} r^2$. The same argument works for $i+j\ge5$ with one exponent 1 whenever returns are impossible, since even $Y^2/X$ exceeds $X^{0.03}$ by a fixed power.

Summing §§1–3 over all the lines and candidate multipliers costs at most
$$
       X^{0.33+0.03+100/161+o(1)}
           +X^{0.06+0.03+3/4+o(1)}
           =O_{P,Q}(X^{0.983}).
$$
The restriction $0.03+0.03<11/161$ was for degree. The distinct inequality $0.33+0.03<61/161$ pays for the union. Neither requires a bound on the input exponents.
