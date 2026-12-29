# Closing the terminal sector at one third

Draft for independent review. Ian Doxsee used Astra 6.3 extensively. We use the notation and the constant-translate hypothesis of [sectors](sectors.md), with $q\ge5$ prime. We prove that $k>4q/9$ is impossible for the reference $s=\lfloor q/3\rfloor$. Together with the earlier sectors this forces $k=s$.

The difficulty is that $\lfloor mj/q\rfloor$ near $q/2$ has exactly the wrong parity for the period test. Doubling the positions and reflecting instead yields the odd list
$$
2L+1,2L+3,\ldots,2T-1,\qquad L=h-k,\quad T=h-s,\quad q=6T+\epsilon,\quad\epsilon=\pm1.
$$
Every position $x$ is below $q/3$, and the list contains **every odd integer between $q/9$ and $q/3$**, since $2L+1=q-2k<q/9$. Its $F_3$ sum is zero at multiplier one, hence at every multiplier. By $F_9(r,x)=F_3(r,x)+F_3(3r,x)$ its $F_9$ sum also vanishes everywhere.

For a power of two $d\ge2$ write $r=(1+cq)/d$ with $c$ odd. Put $f_{m,d}(y)=\lfloor my/d\rfloor-\lfloor y/d\rfloor\bmod2$. The $F_3$ bit is exactly $f_{3,d}(cx)$ since $3x<q$. At $d=2$ this forces $N=T-L$ even. At $d\ge8$ the $f_{3,d}$ bit has odd weight on each block of $d/4$ odd positions beginning at $1+i d/2$. Indeed these are all odd classes up to sign modulo $d$, still so after multiplying by $c$, and the bit is even under sign reversal. The number of odd integers in $(d/3,d/2)$ is $(d-(-1)^{\log_2 d}4)/12$, odd for $d\ge8$. Thus $\nu_2(L)=\nu_2(T)=v$ with the convention $\nu_2(0)=\infty$. Otherwise, if the lesser valuation is zero we contradict even length, and if it is $a\ge1$ take $d=4\cdot2^a$ to obtain an odd number of whole blocks.

Write $T=2^v w$ with $w$ odd. Consider $d=2^{v+2-j}$, for $j=0,1,2$ with $d\ge2$. The baseline $f_{9,d}(cx)$ sums to zero since $N$ is divisible by $d/2$, and on a full period of odd positions the two terms $f_{3,d}(cx)$ and $f_{3,d}(3cx)$ have equal weights. The correction to that baseline comes from adding $9x/q<3$ to the odd numerator $9cx$ before division by $d$. It is one exactly if $9x>q$ and $9cx\equiv-1\pmod d$, equivalently $9x\equiv q\pmod d$. This applies also at $d=2$. Since the list covers the entire correction range, each count
$$
C_j=\#\{i:0<i<2q/d,\quad 9\mid q+di\}
$$
must be even. Indeed $x=(q+di)/9$ is automatically odd.

Put $M=3\cdot2^jw$. The upper cutoff $2q/d=M+2\epsilon/d$ can be replaced by $i\le M$. The endpoint $i=M$ gives $q+dM=18T+\epsilon$, never divisible by nine. When $d=2$ and $\epsilon=-1$ the additional endpoint $M-1=q$ gives $3q$, also impossible. Substituting $z=M-i$ therefore gives
$$
 C_j=\#\{0\le z<3\cdot2^j w:z\equiv2^j\beta\pmod9\},\qquad
 \beta\equiv\epsilon/2^{v+2}\pmod9 .
$$
Increasing $w$ by six adds an even number of complete periods. Here are the parities in order $j=0,1,2$.

| $w\bmod6$ / $\beta$ | 1 | 2 | 4 | 5 | 7 | 8 |
|---|---|---|---|---|---|---|
| 1 | 111 | 111 | 001 | 010 | 010 | 001 |
| 3 | 100 | 100 | 100 | 100 | 100 | 100 |
| 5 | 001 | 010 | 010 | 001 | 111 | 111 |

No entry vanishes. When $v=0$ only the first two bits are available, but $\beta=2,7$ and these two columns already suffice. This proves the claim. The argument uses only the translates of $F_3$.
