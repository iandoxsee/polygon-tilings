# A parity condition from two slopes with denominator two

**Proof draft.** Use the hypotheses of [the returning-blocks argument](returning-blocks.md) at $n=Hq$, $H=8M$, where $M>1$ is odd and squarefree and $q$ is a prime larger than all its prime factors. Take coprime nonzero $P,Q$ with $Q\equiv2\pmod4$ and negative discriminant. At a failure the [signed-square exclusion and order argument](aligned-slopes.md) give $q=2HL+e$, $e\in\{1,-1\}$. Write $K$ for the original prefix cutoff, $0\le K<Hq/2$. Put
$$
 i=\lfloor K/q\rfloor,\qquad Y=eK-[e=-1],\qquad C(t)=\sum_{1\le x\le t}[(x,H)=1]\pmod2.
$$
For **every** such cofactor there is a necessary parity equation using only counts of units in ordinary intervals. In particular, whenever $3\nmid M$ or $C(i)=0$, failure requires
$$
 Y\bmod 2H\notin [\lfloor i/3\rfloor,\lfloor(2H+i)/3\rfloor].
$$
Reflection below strengthens this to more than half the remainders without a size bound. The other cutoffs remain open.

![Two intervals of contribution and one short initial interval](half-slopes.svg)

## The two signs

For $h=H,H/2$ define
$$
 F_{h,j}(x)= [(x,H)=1]\left(1+\left\lfloor\frac{x+j}{2h}\right\rfloor+
                       \left\lfloor\frac{-3x+j}{2h}\right\rfloor\right)\pmod2.
$$
This is periodic modulo $2h$. Let $P_{h,j}(0)=0$ and $P_{h,j}(x)-P_{h,j}(x-1)=F_{h,j}(x)$ for every integer $x$, including negative integers. The promised equation is
$$
 P_{h,i}(Y)=[h=H]+C(i/3)+[3\mid M]\frac{HL}{h}C(i). \tag{1}
$$

At the paired levels $hq,h$ use the two odd slopes
$$
 r=(1+eq)/2,\qquad r'=(1-3eq)/2 .
$$
Both are units at these levels since $r,r'$ reduce to $1,-1$ modulo $H$ and to the inverse of two modulo $q$. Negative slopes can be translated by multiples of $2Hq$. The lower two sign bits sum to one at each unit $x$, since $r+r'=1-eq$ is divisible by $2H$. In block $j=\lfloor x/q\rfloor$, replacing $x/q$ by $j$ inside the two top floors is exact. The combined bit, including the coprimality filter, is $F_{h,j}(ex)$.

At $h=H$ the paired reference bit is one. Indeed the two inverses modulo $mq$ for $m\mid H$, $4\mid m$, are $2-eq,2-3eq$ modulo $mq$. Their upper-half bits disagree at $m=4$ and agree at all $m\ge8$. At $h=H/2$ the reference is zero because both projected conductors lose a repeated factor two. The same old-prime cancellation and restoration of positions divisible by $q$ work here as in [the paired equation](compression.md#why-the-paired-equation-holds), using $q\equiv e\pmod H$. In detail, the relative reference traces are zero since the lifts differing by half the full conductor cancel in pairs. The lower unit reduces to the $q$th power of the upper one at the old prime, and at $x=qt$ both signs agree by periodicity and evenness of a sine ratio. Consequently
$$
 \sum_{x=0}^K F_{h,\lfloor x/q\rfloor}(ex)=[h=H].
$$

## Counting complete periods

Write $B_j=P_{h,j}(2h)$. Then $B_j=[3\mid M]C(j)$ for $0\le j<H/2$. To see this, $B_0=0$ by pairing $x$ with $2h-x$ in the two floors. As $j$ increases by one the bit changes once for each unit satisfying $x\equiv-j$ or $3x\equiv j\pmod{2h}$. If $3\nmid M$ the two counts agree. Otherwise the second count is even, since each unit modulo $2h/3$ has two unit lifts and the congruence factors through this reduction.

Put $D=HL/h$, so $q=2hD+e$. Each complete block contributes $DB_j$. For $e=1$ it contains $D$ complete periods and one extra residue $j$. For $e=-1$ it lacks the residue $j+1$ after multiplication by $e$. Both $F_{h,j}(j)$ and $F_{h,j}(j+1)$ vanish. This follows directly from $j<h$, including $j=h-1$ when $j+1$ is excluded by coprimality.

The final block contributes $P_{h,i}(Y)+P_{h,i}(i)+iDB_i$. Indeed its signed arguments run forward from $iq$ or backward from $-iq$, and $eiq=i+2heiD$. Since all counted units are odd,
$$
 \sum_{j=0}^{i-1} C(j)+i C(i)= C(i)
$$
by counting each $x\le i$ with multiplicity $2i-x$. Finally $P_{h,i}(i)=C(i/3)$ by inspection of the floors. This proves (1).

For $h=H$, $F_{H,i}$ vanishes from $\lfloor i/3\rfloor+1$ through $\lfloor(2H+i)/3\rfloor$. When $B_i=0$ equation (1) rules out all the indicated residues. To use (1) even when $B_i=1$, reduce $Y$ modulo $2h$ and add $\lfloor Y/(2h)\rfloor B_i$ to the resulting prefix bit.

Run `python3 audit_half_slopes.py`. It compares the compressed expression to the defining floors at every cutoff for sample cofactors with and without a factor three, both signs and both parities of $L$. These arithmetic checks do not require the representative $q$ to be prime. Draft developed with substantial assistance from Astra 6.3.

## Reflection excludes more than half

Under the same condition $3\nmid M$ or $C(i)=0$, put $B=\lfloor(2H+i)/3\rfloor$. In fact
$$
                 Y\notin [B-H,B]\pmod{2H}.
$$
This excludes $H+1$ out of $2H$ residues.

To justify reflection, use the paired equation at $Hq,H$ before restoring multiples of $q$. Each full sign bit is zero on the units in the first half, by the [product calculation](aligned-slopes.md#1-put-the-cutoff-at-the-nearer-end) for the top and by even relative degree $q-1$ for the lower one. Multiplication by $A=Hq/2-1$ acts up to negation as reflection on odd positions. On both levels the sine cocycle expresses a reflected test at $r$ by the tests at $Ar$ and $A$. Its paired target is unchanged. Indeed $A$ is its own inverse modulo $Hq$. For $8\mid m$ multiplication by $A$ sends an odd inverse fraction $u$ modulo $mq$ to $1/2-u$ modulo one, preserving the upper-half bit. For $4\parallel m$ it sends $u$ to $-u$, complementing that bit. Adding the target at $A$ cancels just those complements.

Thus the upper test holds also at $K'=Hq/2-1-K$. Its parameters are $i'=H/2-1-i$ and $Y'\equiv H/2-1-Y\pmod{2H}$, using $4\mid H$ and $q\equiv e\pmod{2H}$. Pairing units by $x\mapsto H/2-x$ gives $C(i')=C(i)$ since $\varphi(H)/2$ is even. The reflected excluded interval runs from $H/2-1-\lfloor(2H+i')/3\rfloor=B-H$ to $H/2-1-\lfloor i'/3\rfloor$. It overlaps the original interval and their union is the claimed range.
