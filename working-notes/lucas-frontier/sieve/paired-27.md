# Powers of three with one other odd prime

**Computer-assisted proof draft for review.** Take coprime nonzero integers $P,Q$ with $P^2<4Q$, $Q\equiv2\bmod4$, and define $U_0=0,\ U_1=1,\ U_{j+2}=P U_{j+1}-Q U_j$. A witness at $n$ is a prime away from $P^2-4Q$ first dividing $U$ there and occurring to odd order.

**Claim.** For every prime $q>3$ and integers $a,b\ge1$ there is a witness at
$$
 n=3^a q^b\quad\text{or}\quad 2\cdot3^a q^b
$$
whenever the indicated index exceeds 30. Both choices are covered.

**The new part** is $b=1$, $a\ge3$, $q\equiv\pm1\bmod 3^{a-1}$. This includes primes that can return from a lower index. The [cubic trace argument](cube-trace.md) covers the other classes for $a\ge3$. For $a=2,b=1$ use [fixed multiples](multiples.md) at $q\ge29$ and [the small-index check](deep-digits.md) below that. The [squarefree theorem](squarefree-complete.md) covers $a=b=1$. At $b\ge2$ use [mixed digits](mixed-digits.md) for $q\ge11$ and [the small-prime argument](deep-digits.md) at 5 and 7.

Why is 27 useful? The upper test has a long period $N$ and the lower test a shorter period $m=N/q$. Pairing them removes the old prime. Translating one test by an inverse of $q$ also removes the excluded positions divisible by $q$. Both periods are multiples of 27, so we can read both remaining sums from the same final block of 27 positions. The starting points of the crossings can differ, but they depend on just four possible residues of $m/27$.

![Two different leading digits, with the same trailing position in a block of 27.](paired-27.svg)

## 1. Aligning the two tests

Write
$$
 S=27,\quad m=3^a=SW,\quad N=mq=SD,\quad D=Wq,\quad
 q\equiv e+h m/3\pmod{2m},\quad e=\pm1,\quad h=0,\pm2 .
$$
Put $C=-eh$ and $c=1+C m/3$. Then $cq\equiv e\bmod 2m$.

At failure there is a cutoff $0\le k<N/2$. Put $y=k\bmod m$. For every positive odd unit $r$ modulo $N$ we claim
$$
 \sum_{\substack{1\le j\le k\\3\nmid j}}\lfloor rj/N\rfloor
 +\sum_{\substack{1\le j\le y\\3\nmid j}}
 \big(\lfloor rcj/m\rfloor+\lfloor cj/m\rfloor\big)
 \equiv H_N(r)+H_{N/3}(r)\pmod2, \tag{1}
$$
where $H_v(r)=[2(r^{-1}\bmod v)>v]$.

Indeed in [the paired comparison](compression.md#why-the-paired-equation-holds) take
$$
 E_r(\zeta_N)E_r(\zeta_m^c),\qquad E_r(z)=z^{(1-r)/2}(1-z^r)/(1-z).
$$
Here $\zeta_m=\zeta_N^q$. The two unit reductions agree above $q$ because $\zeta_N$ reduces to order $m$ there and $E_r(z)=E_r(z^{-1})$. No place above 3 can intervene since $q$ divides neither neighbor of 3. This removes every possible old contribution. The reference norm to conductor $m$ is congruent modulo four to the conjugate of the lower reference by $q^{-1}$, hence by $c$. Indeed the trace of $\zeta_N+\zeta_N^{-1}$ sums the lifts of 1 modulo $m$ except the unique multiple of $q$. Thus the lower reference cancels the terms $H_m,H_{m/3}$ in the upper reference by simultaneous conjugation. The inverse formula and replacement of a suffix by a prefix apply as in the linked proof. Finally, restoring the multiples $j=qi$ in both sign sums costs zero since the two signs agree and $i<m/2$. The second summand is periodic modulo $m$ and even under reflection, so complete periods have even weight. This proves (1).

## 2. Two slopes and three digits

Use even $0<t<2S$ with $3\nmid t(1+tD)$, taking
$$
 r=T(1+tD)+[T=2]N,\qquad T=1,2.
$$
At fixed $T$ we only compare different $t$, so terms independent of $t$ disappear. The upper and lower sums reduce to the following common form, respectively with $(Z,u,L)=(D,k,Tt)$ and $(W,y,T(et+CS/3))$:
$$
 \sum_{\substack{j\le u\\3\nmid j}}\left\lfloor \frac{Lj}S+\frac{Tj}{SZ}\right\rfloor.
$$
Here and below $j$ starts at 1. For the lower sum expand $rc/m$ and use $cq\equiv e\bmod 2m$. Both $L$ are even and prime to 3.

Write $b_0=u\bmod S$, $g=\lfloor Tu/Z\rfloor$. Up to a constant independent of $t$ this sum is
$$
 B(Z,T,L,b_0,g)=
 \sum_{\substack{j\le b_0\\3\nmid j}}\left\lfloor(Lj+g)/S\right\rfloor
 +\sum_{\substack{i\le g\\3\nmid i}}
 [(-i/L\bmod S)\le(\lfloor iZ/T\rfloor\bmod S)]. \tag{2}
$$
The first sum freezes the shift $\lfloor Tj/Z\rfloor$ at its final value $g$. On complete blocks the parity of the frozen sum is independent of $L$. Indeed multiplication by $L$ permutes the units modulo $S$ so the sum of remainders is fixed. The numerator difference is even and division by $S$ preserves parity.

For each $1\le i\le g$ we must undo a crossing at positions $j<iZ/T$ satisfying $Lj\equiv-i\bmod S$. Multiples of 3 among the heights cannot contribute. Equality at the boundary would make the original floor argument integral, impossible because $r$ and $rc$ are units at their respective conductors and $0<j<SZ$. Each complete block contributes one hit. The partial block gives the second sum in (2).

Both final positions equal $b_0=k\bmod S$. Put
$$
 d=\lfloor2k/D\rfloor,\qquad w=\lfloor2y/W\rfloor.
$$
Then $0\le d<S$, $0\le w<2S$, and the two values of $g$ are $\lfloor Td/2\rfloor,\lfloor Tw/2\rfloor$ respectively.

For the right side of (1) take
$$
 v=-t(1+tD)^{-1}\bmod S,\qquad v_l=v\bmod l,\qquad l=S,S/3 .
$$
The inverse of $1+tD$ at $lD$ is $1+v_l D$ since the product is 1 modulo $SD$ before reduction. This is already the least positive representative since $D>2$. At $T=1$ its upper bit is $[2v_l>l]$. At $T=2$ the inverse of $r$ is obtained by modular halving, so the upper bit is $1+v_l\bmod2$ by oddness of $D$. Sum the two bits at the two choices of $l$ to get $J_T(t)$.

## 3. The finite comparison

Subtract the first allowed $t$ coordinate throughout each $T$ table. Form the two lists of normalized vectors, concatenating the two slopes,
$$
 \begin{aligned}
 &B(D,T,Tt,b_0,\lfloor Td/2\rfloor),\\
 &B(W,T,T(et+CS/3),b_0,\lfloor Tw/2\rfloor)+J_T(t).
 \end{aligned}
$$
Equation (1) requires a shared vector. Only $W\bmod54$ enters, because (2) uses $Z$ only modulo $2S$. Thus the possible $W$ are represented by $1,3,9,27$. Since $m=SW$, these data and $e,h$ determine $D\bmod54$ as well. The [finite certificate](audit_paired_27.py) checks all 24 combinations and all 27 trailing positions, allowing every $d,w$ independently. In every case the lists are disjoint. This proves the new part.

The combined claim depends on the linked proofs and finite certificates. It does not settle two arbitrary odd primes or carry an end-to-end Lean verification. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the arguments, arithmetic checks and exposition. No claim of priority is made.
