# Excluding a singleton prime that can return after a prime power

**Computer-assisted proof draft.** Let $P,Q$ be coprime nonzero integers with $Q\equiv2\bmod4$ and $P^2<4Q$. In the sequence $U_0=0$, $U_1=1$, $U_{j+2}=P U_{j+1}-QU_j$, call a prime outside $P^2-4Q$ first appearing at $n$ with odd valuation a witness.

**Claim.** Let $p\ge5$ and $q$ be odd primes, $a\ge2$ and $q\equiv\pm1\bmod p^a$. There is a witness at both $p^a q$ and $2p^a q$.

The congruence allows $q$ to have already appeared at $p^a$ or $2p^a$. The same congruence aligns the two sign equations which remove its contribution. This is the [paired argument at 27](paired-27.md) with a variable block length $p$. Fourteen rational slopes suffice, even as $p$ grows. The point is that each slope gives finitely many straight lines where a counting rule changes. They partition a fixed rectangle independent of $p$.

![Three of the lines at which an endpoint changes its counting rule.](return-grid.svg)

## 1. The two lists

Put $m=p^a$, $N=mq$, $W=m/p$, $D=qW$, $e=\pm1$ such that $q\equiv e\bmod m$. Suppose there is no witness at one of our two indices. Use [the paired comparison](compression.md#why-the-paired-equation-holds) with the top conductor $N$ and lower $m$. For some $k<N/2$ and $y=k\bmod m$, every odd positive unit $r$ modulo $N$ satisfies
$$
 \sum_{\substack{1\le j\le k\\p\nmid j}}\lfloor rj/N\rfloor+
 \sum_{\substack{1\le j\le y\\p\nmid j}}\lfloor rj/m\rfloor
 \equiv H_N(r)+H_{N/p}(r)\pmod2,\quad
 H_v(r)=[2(r^{-1}\bmod v)>v].
$$
Take $r=T(1+tD)+[T=2]N$, $T=1,2$, with $t$ an even lift of any unit modulo $p$. Write
$$
 b=k\bmod p=y\bmod p,\quad h=(p-1)/2,
 \quad \alpha=k/N,\quad \beta=y/m.
$$
For $\theta\in[0,1)$ put
$$
 L_T(u,t,\theta)=\sum_{j=1}^{u}\lfloor Ttj/p+T\theta\rfloor,\qquad
 F_1=L_1(b,t,\theta),\quad
 F_2=L_2(b,t,\theta)+L_2(h,t,\theta)+L_1(h,t,\theta).
$$

Work modulo two and ignore additive constants independent of $t$ in each slope. The necessary equations are
$$
 F_T(t,\alpha)+F_T(t,\beta')=J_T(t),\qquad
 J_1(t)=[2(t\bmod p)>p],\quad J_2(t)=(t\bmod p)\bmod2, \tag{1}
$$
where $\beta'=\beta$ for $e=1$ and $\beta'=1-\beta$ for $e=-1$. We may perturb $\alpha,\beta$ slightly upwards to irrational numbers before setting $\beta'$. This preserves the floors at the original arguments after freezing the shift, and avoids all boundary conventions when reflecting.

Indeed the inverse of $1+tD$ modulo $N$ is $1-tD$, with residue 1 at $N/p$. This gives the first target up to a constant. Modular halving reads the parity of its least positive residue, giving the second target up to a constant. For the left side apply the [crossing calculation](paired-27.md#2-two-slopes-and-three-digits) with $S=p$, $C=0$, and $3\nmid j$ replaced by $p\nmid j$. The upper and lower frozen sums are $L_T(b,t,\alpha)$ and $L_T(b,et,\beta)$ since both $D,W$ are odd multiples of $p$. The correction vanishes up to constants for $T=1$. For $T=2$ only odd crossing heights start in the middle of a block. At the upper level the correction counts the odd integers crossed as $2tj/p$ increases by $2\alpha$, over $1\le j\le h$. This equals
$$
 L_2(h,t,\alpha)+L_1(h,t,\alpha)+L_2(h,t,0)+L_1(h,t,0)
$$
since subtracting the single slope leaves the odd heights. The same expression with $(et,\beta)$ applies below. The two baseline terms cancel with those below, as replacing $t$ by $-t$ toggles both floors at each $j$. For irrational shifts $L_T(u,-t,\beta)=L_T(u,t,1-\beta)$ up to constants by negating each floor. This proves (1).

We can assume $0\le b\le h$. Otherwise reflect $j$ to $p-j$ in the complementary range of each sum. Complete sums are independent of $t$ by permutation of remainders and evenness of $t$. Reflection replaces $b$ by $p-1-b$, preserves $h$ and negates $t$. Both targets change by constants only. The slopes used below are closed under negation.

## 2. A finite proof for unbounded primes

For $p\ge7$ take all 14 reduced fractions $u/v$ with $1\le |u|,v\le3$, and let $t=(u+cp)/v$ where $0\le c<2v$ makes $t$ an even integer. Negative lifts are allowed since adding $2p$ preserves all bits. The targets and $c$ depend only on $R=p\bmod24$. To see this, first reduce $c$ modulo $v$. The representative $(u+(c\bmod v)p)/v$ can only wrap at zero and the half comparison is decided by comparing $2(c\bmod v)$ with $v$, breaking equality by the sign of $u$. Indeed $p>2|u|$. Parity of the representative also depends only on $p\bmod 2v$. Thus $R+24$ can stand in for $p$ in the targets.

Each sum $L_T$ has upper endpoint $A=b$ or $h$, corresponding to a real endpoint $X=x=b/p$ or $1/2$ in the variable $j/p$. Discard terms independent of $\theta$, since they cancel between the two shifts in (1). To compute
$$
 \left\lfloor\frac{Tcj+Tuj/p+Tv\theta}{v}\right\rfloor
$$
count the thresholds
$$
 -|u|\le i\le 2v+|u|,\quad i+Tcj\equiv0\bmod v,\qquad i<Tu j/p+Tv\theta.
$$
The displayed range includes all possible crossings because $j/p\le1/2$. For each $i$ let $C_i(s)$ be the parity of the number of integers $1\le j\le s$ satisfying the congruence. This count is periodic modulo $2v$, and we extend it by periodicity.

At the smaller of the two thresholds
$$
 \theta=\frac{i}{Tv},\qquad \theta=\frac{i}{Tv}-\frac{u}{v}X
$$
the range becomes partially selected. At the larger threshold it becomes completely selected. Within the partial range put
$$
 s=\left\lfloor\frac{ip-Tv p\theta}{Tu}\right\rfloor .
$$
The count is $C_i(s)$ for $u<0$ and $C_i(A)+C_i(s)$ for $u>0$. Thus in scanning $\theta$ from below, one adds $C_i(A)$ on passing the second displayed line, and toggles $C_i(s)$ on passing either line. These toggles describe whether to include the current value of $C_i(s)$, which itself varies with $\theta$.

To compute all these parities it suffices to know
$$
 p\bmod24,\qquad b\bmod12,\qquad z=\lfloor12p\theta\rfloor\bmod144 .
$$
Indeed $2T|u|v$ divides 24. Shifting $p\theta$ by 12 changes the unfloored expression for $s$ by a multiple of $2v$ since $2|u|$ divides 12. A floor boundary requires $Tv p\theta$ integral, so one can substitute $(2z+1)/24$ for $p\theta$ since $Tv$ divides 12. We allow the two shifts to choose these residues independently of each other and their geometric cells.

At fixed $p,b$ residues and $x$ the program compares vectors indexed by $T,u,v$. Remove the per-slope constants by adding the first coordinate of each slope to every coordinate in it. Call the two resulting lists of vectors $F$ and $F+J$, allowing every $\theta$ cell and every $z$ in each. Equation (1) requires an intersection.

The [certificate](return_grid.cpp) uses exact integer arithmetic. Multiply the vertical coordinate by 12 so all lines have integer coefficients. Include the horizontal boundaries 0 and 12. Sort all intersection abscissae strictly between 0 and $1/2$, also including the two endpoints of this range. Test one interior abscissa in each successive interval, using the mediant. This suffices since the order of all lines is constant between intersections. Equality at an abscissa is harmless because both shifts avoid the lines and a small change of $x$ preserves their cells, including at $x=0$. No relation is imposed between that geometric perturbation and the fixed residue data.

There are 54 intervals for $x$, eight choices of $R$, and twelve of $b\bmod12$, hence 5,184 comparisons. Every intersection is empty. At $p=5$ one can directly use every unit $t$ and every $b\le2$, taking $\lfloor 10\theta\rfloor$ from 0 through 9. Again no intersection occurs.

## Scope

Run the certificate with a C++17 compiler. It checks the finite comparison and a separate sample of equations from (1). The number-theoretic argument depends on the linked comparison proofs. This is a research draft without end-to-end Lean verification or priority claim. The other congruence classes of $q$ are outside the claim. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments and checks.
