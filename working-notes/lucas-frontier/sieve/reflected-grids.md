# A reflected grid forces a long binary word or a collision of endpoints

**Proof draft for adversarial review.** Let $N$ be odd with at least one prime occurring just once and at least one prime occurring more than once. Write $W=\operatorname{rad} N=ph$ where $p$ is the least prime occurring more than once, and put $M=N/W$. Call a prime of $N$ a singleton if it occurs just once. Fix $C>0$. We prove the following statement for **all sufficiently large $p$ with $h\le p^C$**. There is no cutoff $k$ in $[0,N/2)$ satisfying both

* $k\equiv0,-1$ or $(W-1)/2\pmod W$,
* the [single-level equations](compression.md#1-the-sign-equations) with no old bit, for every positive odd unit $r$ modulo $N$,
$$
 \sum_{1\le j\le k,\ (j,W)=1}\left\lfloor rj/N\right\rfloor
 =\sum_{d\mid W} H_{Md}(1/r)\pmod2.
$$

Here $H_v(z)=[2(z\bmod v)>v]$ with least nonnegative residues, and division modulo odd moduli means modular division. There is no bound on the number of singleton primes in the statement. The polynomial growth condition on $h$ will follow from a fixed Lucas sequence at a putative failure with the moving-cutoff conclusion.

**Idea.** The inverse-slope reflection from [the two-prime argument, §5](mixed_rigidity.md) turns these tests into identities between columns of a binary array. The columns contain long identical strings followed by opposite bits. A short cyclic word cannot do this at many positions, by elementary entropy. At a midpoint this only rules out small prime divisors of $h$. If all primes are large, there are few of them. The columns then consist of a bounded number of translated intervals. Taking finite differences reduces the intervals to their endpoints, where one of them can be isolated.

![All two-bit histories have two continuations in a cyclic word of length eight](reflected-grids.svg)

## 1. Reflect also at nonunit parameters

If $k\equiv-1\pmod W$ increase $k$ by one nonunit. Call $W\mid k$ an end and the other case a midpoint. For $t$ modulo $W$ such that $1+Mt$ is a unit, set
$$
 g(t)=t/(1+Mt),\qquad t'=-g(t)\pmod W .
$$
Use positive even lifts for $t,t'$ and put $r=1+Mt$, $r'=1+Mt'$. These are inverses modulo $N$. Their real bits agree at an end. At a midpoint their bits agree after adding the test at $2r+N$ and $2r'+N$ respectively.

Here are the details. Expand
$$
 \lfloor rj/N\rfloor=\lfloor tj/W\rfloor+
 \sum_{1\le i\le j/M}[tj\equiv-i\pmod W].
$$
At an end each height $i$ counts solutions in $iM\le j\le k$. Reflection $j\mapsto iM+k-j$ takes the congruence to the one for $t'$ since $t+t'+Mtt'=0$ modulo $W$. For a midpoint the added test contributes the integer $j$, independent of $t$, and the analogous expansion with $2t$ and heights through $2j/M$. Its even heights exactly cancel the first list. The odd heights $i$ count solutions of $2tj\equiv-i\pmod W$ in $(iM+1)/2\le j\le k$. The endpoints sum to $iM/2$ modulo $W$, so the same reflection works. In either case the reflected position is a unit at any prime of $W$ not dividing $t$, by the congruence and the original unit condition. At primes dividing $t$ the height $i$ vanishes, so reflection sends $j$ to $-j$ there. This proves the comparison **also for nonunit $t$**.

The base floors have parity periodic modulo $W$ because the lifts are even. Their complete-block sums coincide since $t'$ differs from $t$ by a unit factor modulo $W$, and parity of the floor equals parity of the least residue of its numerator modulo $W$. At a midpoint the paired base bit is invariant under changing $j$ to $-j$, since $tj$ and $2tj$ vanish together modulo $W$. Thus the corresponding half-block sums coincide by permutation of unit pairs as well.

Define $F_W(t)=\sum_{d\mid W} H_d(t)$, with binary coefficients throughout. For $r$ the reference bits are $H_d(t')$ since the least inverse is $1+M(t'\bmod d)$, and the offset does not cross a half boundary since $M>2$. The second slope adds $1+H_d(t'/2)$, by the parity of that same inverse. Negating the argument changes $F_W$ by $[(t,W)=1]$ because exactly the divisors not dividing $t$ change bit. The comparison is therefore
$$
 \begin{array}{ll}
 F_W(t)+F_W(g(t))=[(t,W)=1] & \text{at an end},\\
 F_W^*(t)=F_W^*(g(t)),\quad F_W^*(t)=F_W(t)+F_W(t/2)
 & \text{at a midpoint}.
 \end{array} \tag{1}
$$

## 2. Strings with opposite continuations

Use $A(z)$ for the parity of the count of positive units through $z$ modulo $h$, extended periodically since $\varphi(h)$ is even. Write $u(z)=[(z,h)=1]$, so $A(z)+A(z-1)=u(z)$. Put $D(z)=A(z/p)$ on $\mathbb Z/h$. If $t\equiv y\pmod h$ and $x=2t\bmod p$, then
$$
 F_W(t)= A(2y)+D(2y-x). \tag{2}
$$
Indeed $H_d(t)$ equals $\lfloor2t/d\rfloor$ modulo two. Inclusion-exclusion among the squarefree divisors counts the units modulo $W$ through $2t$. Removing the multiples of $p$ gives (2). In (1) the argument $g(t)$ retains the same residue modulo $p$, and replaces $y$ by $g(y)$ modulo $h$. This is a partial bijection defined for all $y$ with $(1+My,h)=1$.

We use the following elementary observation on a binary word of period $h$. Suppose a set of $R$ distinct positions is mapped injectively to other positions, with the preceding $L$ bits identical but the present bits opposite at each pair. Then
$$
 \log_2 h\ \ge\ (L+1) R/h. \tag{3}
$$
Choose a uniform cyclic starting position. For each length-$L$ history with $n_0,n_1$ occurrences followed by the respective bits, at most $2\min(n_0,n_1)$ source positions are paired, by injectivity. The conditional entropy of the next bit given this history is at least $2\min(n_0,n_1)/(n_0+n_1)$, by concavity of binary entropy. Averaging gives at least $R/h$. Conditioning on shorter histories can only increase entropy. The chain rule therefore gives entropy at least $(L+1)R/h$ for a block of length $L+1$, and the starting position bounds it above by $\log_2 h$.

At an end take all $y$ with $y,1+My$ units modulo $h$. Add the comparisons (1) for $x$ and $x+1$ using (2), for $0\le x\le p-2$. For the word $B(z)=D(z)+D(z-1)$ the bits $B(2y-x)$ and $B(2g(y)-x)$ agree for $1\le x\le p-2$ and differ at zero. Thus (3) gives
$$
 \log_2 h\ge(p-1)\prod_{\ell\mid h,\ \ell\ \mathrm{prime}} (1-2/\ell).
$$
This contradicts $h\le p^C$ for large $p$. Indeed the product is at least $3^{-\omega(h)}=p^{-o(1)}$ since $h\ge\omega(h)!$.

## 3. A small singleton at a midpoint

This time take $x=t\bmod p$, $b=(p-1)/2$. Put $B(z)=D(2z)+D(z)$ and $C(y)=A(2y)+A(y)$. By (2),
$$
 F_W^*(t)=C(y)+B(y-x)+[x>b]u(2(y-x)+p). \tag{4}
$$
The last term comes from $D(z+p)+D(z)=u(z+p)$.

For $0\le x\le b$, the comparison at $y,g(y)$ says that the paired strings of $B$ agree up to the same complement bit $C(y)+C(g(y))$. At $x=b+1$ this complement changes exactly if $u(2y-1)\ne u(2g(y)-1)$. Thus in the word $B(z)+B(z-1)$ there are $b$ agreeing positions $x=0,\ldots,b-1$ followed by a disagreement at $x=b$. Read in the direction of decreasing $z$. We can also reverse the argument starting from $x=p-1$ and using the word $B'(z)=B(z)+u(2z+p)$. It agrees up to a fixed complement for $b+1\le x\le p-1$. Continuing to $x=b$ changes that complement precisely when $u(2y+1)\ne u(2g(y)+1)$. Adjacent differences then give $b-1$ agreeing positions before a disagreement.

Let $\ell\mid h$ be a singleton prime. Pick $s=1$ or $-1$ with $2+sM\ne0\pmod\ell$. Impose $2y=s\pmod\ell$. Then $g(y)$ is defined there and $2g(y)\ne s\pmod\ell$ since $M$ is a unit. At each other prime $v\mid h$ require only that $g(y)$ be defined and $2g(y)\ne s\pmod v$. This removes at most two residues, so the appropriate disagreement occurs at a proportion at least
$$
 \ell^{-1}\prod_{v\mid h,\ v\ne\ell,\ v\ \mathrm{prime}}(1-2/v).
$$
The paired positions are distinct on both sides because $g$ is injective on its domain. If $\ell\le\sqrt p$, (3) contradicts $h\le p^C$ for large $p$.

## 4. Isolating an endpoint at a midpoint

All primes of $h$ now exceed $\sqrt p$ by the choice of $p$, hence $\omega(h)\le2C$ and the number of divisors is bounded in terms of $C$. Return to the CRT coordinates $x=t\bmod p$, $y=t\bmod h$. For each $d\mid h$ put
$$
 L_d(x,y)=H_{pd}(t)+H_{pd}(t/2).
$$
The other terms in $F_W^*$ are independent of $x$. Apply the product
$$
 \mathcal D=\prod_{d\mid h}(1+T_{2d}),\qquad T_i f(x)=f(x+i)
$$
of binary differences to (1). It kills constants and gives
$$
 \sum_{d\mid h} \mathcal D L_d(x,y)=
 \sum_{d\mid h} \mathcal D L_d(x,g(y)) . \tag{5}
$$

Each $\mathcal D L_d(\cdot,y)$ is nonzero for large $p$. Indeed $H_{pd}(t)+H_{pd}(t/2)$ selects the middle half of the residues of $t/2$ divided by $pd$. As $x$ varies these fractions form $p$ equally spaced points, so the bit varies. Each difference preserves nonconstancy since its step generates the cyclic group of odd order $p$ and the sum of its output bits is zero.

There is a set $E_d\subset\mathbb Z/p$ of bounded size in terms of $C$, independent of $y$, such that the support of this function lies in
$$
 (y\bmod d)+E_d\pmod p. \tag{6}
$$
For $H_{pd}(t)$ write its least argument $y_d+d j$, where $y_d=y\bmod d$ and $j=(x-y_d)/d\bmod p$. The jump is at the midpoint up to one position, and at the cyclic wrap. Applying $1+T_{2d}$ shifts $j$ by two, leaving at most a bounded list of possible positions relative to $y_d$. For $H_{pd}(t/2)$ the same step shifts its block index by one. Its starting residue after doubling is $2(y/2\bmod d)$, either $y_d$ or $y_d+d$. The other differences take unions of boundedly many translates, proving (6).

Choose $0\le y<h$ in the domain of $g$. This domain has size at least $h(2/3)^{\omega(h)}$. We can ensure that the possible support of the $d=h$ term on the left of (5) misses every other possible support.

* For a proper divisor $d\mid h$, fix $y\bmod d$. Then both $y\bmod d$ and $g(y)\bmod d$ are fixed, so a collision requires $y$ to be in a bounded number of residue classes modulo $p$. Among $0\le y<h$ this discards $O_C(h/p+d)$ choices, by the Chinese remainder theorem. Here $d/h\le1/\sqrt p$.
* A collision with the $d=h$ term on the right requires the integer $y-(g(y)\bmod h)$ to lie in a bounded number of residue classes modulo $p$. Write $h=RS$ where $R=(M,h)$ and $S$ is the product of the singleton primes. Then $g(y)=y\pmod R$. Thus there are $O_C(1+S/p)$ possible differences in $(-h,h)$, all multiples of $R$. For each such integer $v$ the equation $My^2=v(1+My)\pmod h$ has at most $R\cdot2^{\omega(S)}$ roots by squarefreeness and $(M,S)=1$. Since $S>\sqrt p$, only $o_C(h)$ positions can collide here.

In total only $o_C(h)$ positions are discarded. A remaining $y$ leaves a nonzero summand in (5) with disjoint support, impossible. This proves the grid assertion.

## 5. Returning to a fixed Lucas sequence

Use the setting of [moving cutoffs](moving-cutoffs.md) with $Q\equiv2\pmod4$ and $P^2<4Q$. Let $n=N$ or $2N$ and $x=\arccos(|P|/(2\sqrt Q))/\pi$. Set $\rho=x$ for $n=N$ and $\rho=1/2-x$ otherwise. Take $m=N/p$. At a putative failure with $d(m)$ bounded and $p$ tending to infinity, the sampled interval has threshold $\|p\rho\|$, since $p$ is odd. This interval is empty or full on unit positions. Since $1$ and $(m-1)/2$ are units, the alternatives are
$$
 \|p\rho\|<1/m,\qquad
 1/2-\|p\rho\|<1/(2m).
$$
There are no ties since $x$ is irrational. Hence $k=\lfloor N\rho\rfloor$ is $0,-1$ or $(m-1)/2$ modulo $m$, respectively the two possible end values or the unique midpoint. As $W\mid m$ with odd quotient, the required grid follows.

For a fixed nontorsion ratio $\gamma=\exp(2\pi i x)$ of complex Lucas roots, a grid conclusion from an empty or full sampled prefix gives $\|2px\|\ll p/N$ as in [moving cutoffs](moving-cutoffs.md). The Baker–Wüstholz lower bound for a nonzero linear form in logarithms of fixed algebraic numbers gives $\|2px\|\gg_\gamma p^{-C_0}$ for some fixed $C_0$. Indeed use $2p\log\gamma-2j\log(-1)$ with the nearest integer $j$ to $2px$ and compatible logarithms. This is nonzero by nontorsion. Thus $N\le p^C$ for a fixed $C$ and all sufficiently large $p$. The grid argument applies to the resulting $k$, since $W\mid N/p$ with odd quotient. The old bit has been excluded by the lower prime-level test in the moving-cutoff proof.

If there are no singleton primes and at least two different odd primes, [the four-slope proof](crossings.md) handles the same situation once the old bit has been excluded. If $p$ stays bounded, [fixed sampling](sparse-signatures.md) applies directly after passing to a fixed repeated prime. The [prime-power proof](digits.md) covers the remaining one-prime case.

## Checks

Run `python3 -B audit_reflected.py` and compare [the saved output](audit_reflected.txt). The script sums the unfactored floors at an end and a midpoint, evaluates the inverse reference directly, and checks both changes of the history bit. It also constructs the endpoint supports and checks nonvanishing after all differences. It checks 51,922 reflections including 20,702 with nonunit parameters. These are finite checks of the identities. The growth argument uses A. Baker and G. Wüstholz, *Logarithmic forms and group varieties*, J. reine angew. Math. **442** (1993), 19–62, in the fixed-numbers case. These arguments are on paper and require independent review. Ian Doxsee used Astra 6.3 extensively.
