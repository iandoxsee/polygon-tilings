# Even sets of positions and a quadratic bound in the signature deficiency

**Proof draft for independent review.** Use the [returning-prime hypotheses](period-switch.md). Thus $P,Q$ are nonzero coprime integers, $P^2<4Q$, the root ratio is nontorsion, and
$$
 U_0=0,\quad U_1=1,\quad U_{j+2}=PU_{j+1}-QU_j.
$$
An odd prime $q$ outside $Q(P^2-4Q)$ first divides $U$ at $H=2^c h$, $h$ odd, $h\ge5$. Set $a=\operatorname{rad}(h)$. Put $G=\mathbb F_q^\times/\{\pm1\}$ and let $\mathcal S$ be the binary span on $G$ of
$$
 S_r(y)=\lfloor ry/q\rfloor+\lfloor y/q\rfloor\pmod2
$$
for odd positive $r$ prime to $q$. Let $\delta$ be its codimension.

**Proposed theorem.** Let $N\ge3$ be an integer and $q>30aN^2$. Assume there is **any nonempty set**
$$
 I\subseteq\{i\in\mathbb Z:N/2\le i\le N,\ (i,a)=1\}
$$
whose indicator belongs to $\mathcal S$. Then every $Hq^b$, $b\ge1$, has a prime outside the discriminant first dividing the sequence there to odd order. The set can have even or odd size. There is no angle test or bound on the number of prime factors.

It suffices that the displayed pool have more than $\delta$ elements, by dependence of their images in the quotient by $\mathcal S$. In particular either of the following size bounds suffices, with suitably large implied constants.

* For fixed $a$, take $q\gg_a (\delta+1)^2$. The pool contains $\varphi(a)N/(2a)+O_a(1)$ integers.
* Uniformly, take $q\gg a( (\delta+1)\log(2+\delta)+\log a)^2$. Indeed there are $\gg N/\log N$ primes in the half interval by the prime number theorem. At most $\log a/\log(N/2)$ divide $a$. Choosing $N$ a sufficiently large absolute multiple of $(\delta+1)\log(2+\delta)+\log a$ works since $\delta\log N\ll (\delta+1)\log(2+\delta)+\log a$ before multiplication by that fixed constant.

The [previous small-deficiency condition](period-switch.md#3-one-complete-period) is cubic in $\delta+1$. Keep the previous test for small parameters where it is stronger. Neither bound guarantees success for every prime.

**Idea.** The old short-set argument asks for odd size to force a constant one. Instead force a constant of either parity, and then place a single change in the pattern. Multipliers of comparable size make the first change of the fastest copy appear before all its competitors. If two changes are too close to tell apart, temporarily move one cutoff onto a grid. The only serious cancellation leaves a support so short that a single extreme position does the job.

![The slopes 5 and 4 encounter the same jump at one fifteenth and one twelfth, leaving a window between them.](short-jump.svg)

## 1. The equation to contradict

Suppose a witness is absent. The only arithmetic input is the [prime-level projection](period-switch.md#2-the-projected-word), including its separate treatment of twice-odd $Q$. For a cutoff $k\ge0$ and $l=0,\lfloor hq/6\rfloor$ or $\lfloor hq/3\rfloor$, put
$$
 u(j)=[(j,a)=1],\qquad B_k(y)=\sum_{|j|\le k,\ j\equiv y\bmod q}u(j),\qquad Y=B_k+B_l
$$
over the binary field. Then $Y\ne0$ on $G$ and $Y+\mathbf1\in\mathcal S^\perp$. Since $\mathcal S$ is stable under multiplicative translations, the indicator hypothesis gives
$$
 \sum_{i\in I}Y(iy)=|I|\pmod2\qquad(y\in\mathbb F_q^\times).\tag{1}
$$
All that follows is a statement about these masks.

## 2. Keep separate track of location and residue

Set $s=k/q$ and choose $t\in\{0,h/6,h/3\}$ giving $l=\lfloor qt\rfloor$. For real $x$ consider the word on $r\bmod a$
$$
 W_s(x,r)=\sum_{|x+v|\le s}u(r+vq)+\sum_{|x+v|\le t}u(r+vq),
 \qquad v\in\mathbb Z .
$$
We have $Y(iy)=W_s(iy/q,iy)$ for integer $y$. As $x$ increases the word changes only at the translates by integers of $\pm s,\pm t$. A genuine jump means the words just to either side differ somewhere. We have
$$
 W_s(x+1,r)=W_s(x,r-q).
$$
Thus jump locations repeat with period one. In the proof we compare on open intervals. Isolated values at endpoints on the sixth grid cannot be sampled by $iy/q$ when $q\nmid iy$.

If $s$ is within $1/(30N)$ of a multiple of $1/6$, round it to that multiple $s'$. Otherwise put $s'=s$ and call the case unrounded. In the rounded case $W_s$ agrees with $W_{s'}$ away from the $1/(30N)$ neighborhoods of the sixth grid.

## 3. Isolate a change

First suppose there is a genuine jump of $W_{s'}$.

**Rounded case.** Let $\tau$ be its first strictly positive genuine jump, so $1/6\le\tau\le1$. Set $J=\max I$ and $x_*=\tau/J$. For the copies with arguments $ix$ the first genuine jump after zero belongs only to $J$. Every other positive jump lies at least $1/(6N^2)$ further along. Indeed $\tau/i-\tau/J\ge1/(6N^2)$ for $i<J$, and successive genuine jumps for one copy are separated by at least $1/(6N)$.

We must also avoid neighborhoods of **cancelled** grid events. At $x_*$, for any $i\in I$ and any integer $m$, the distance to $m/(6i)$ is zero or at least $1/(6iJ)\ge1/(6N^2)$. Hence throughout each of the windows
$$
 \frac{1}{15N^2}<|x-x_*|<\frac{1}{10N^2}
$$
every copy is farther than $1/(30N)$ in its own argument from the sixth grid, since $i\ge N/2$. Each window has length $1/(30N^2)$.

**Unrounded case.** Put $\gamma=\|s\|$, the distance to the nearest integer. All moving events are genuine since they are single changes and avoid the reference events. If $\gamma\ge1/18$ take the first strictly positive genuine jump $\tau$. Otherwise skip the jump at $\gamma$ and take the next genuine jump $\tau$, which is at least $1/6$ and at most $1-\gamma$. In the latter case all skipped events occur at $x\le2\gamma/N<1/(9N)$, while $x_*=\tau/J\ge1/(6N)$. In either case $\tau\ge1/18$. Distinct event locations are separated by more than $1/(30N)$ since $s$ missed the rounding test, including near integers and half integers. As before $\tau/i-\tau/J\ge1/(18N^2)$ when $i<J$. Thus the two windows
$$
 0<|x-x_*|<\frac{1}{30N^2}
$$
straddle just one genuine jump across all copies. Other isolated endpoint values can occur only at the reference grid and cannot be sampled.

In both cases the windows lie in $(0,1)$ since $J\ge2$. Each has more than $a$ grid steps of size $1/q$. Take $a$ consecutive integers $y$ with $y/q$ in each window. This tests (1) on every residue $r=y\bmod a$ on both sides. Subtract the two word equations. Only the jump at $\tau$ remains, evaluated on $Jr\bmod a$. Since $(J,a)=1$, this would make the jump zero everywhere, a contradiction.

## 4. When no jump survives

This requires rounding. The word $W_{s'}$ away from endpoints is independent of $x$, hence invariant under $r\mapsto r-q$. It is therefore constant. It sums to zero over $r$ since every translate of $u$ has even weight $\varphi(a)$. As $a$ is odd, the word is zero.

The actual $Y$ can now be nonzero only within $1/(30N)$ of the sixth grid in the coordinate $y/q$. Set $V(z)=Y(z/6)$ with division in the prime field. Every nonzero position of $V$ has least absolute residue of size at most $q/(5N)$. Equation (1) equally holds with $V$. Its constant must be zero since the sum of the support sizes of all copies on $\mathbb F_q^\times$ is at most $2q|I|/(5N)<q-1$.

Take a position $z$ of largest absolute residue with $V(z)=1$, and put $i_0=\min I$. Evaluate at $z/i_0$. Another hit at $w=iz/i_0$, $i>i_0$, would give $i_0w\equiv iz\bmod q$. With signed representatives both sides have magnitude at most $q/5$, so equality holds in the integers. This contradicts maximality of $|z|$. There is exactly one hit, contrary to the zero constant.

## 5. If three divides the cofactor, use the period it removes

The pair $I=\{2,3\}$ allows a different argument when $3\mid a$, so one multiplier fails the coprimality condition of the theorem. **If the pair belongs to $\mathcal S$, $3\mid a$ and $q>40a$, all the same witness conclusions hold.**

In fact (1) now gives $Y(2y)=Y(3y)$. On $1\le z\le(q-1)/2$ the moving part of $Y(z)$ has at most one switch of formula. The reference part has none because $t$ is an integer or half integer. On each of the resulting one or two intervals the formula defines a word in $z\bmod a$.

We need one consequence of [the word lemma](angle-lock.md#3-reading-the-angle-from-a-periodic-word). If one of these words has period $a/3$, it is zero. Here are details. Fold each real cutoff $s,t$ into $[0,a/2]$ by periodicity modulo $a$ and reflection, on the open cells away from endpoints. Indeed increasing the cutoff by $a$ adds two complete periods, and complementary cutoffs $s,a-s$ together give two periods on generic points. At an exact moving boundary take the adjacent cell which includes that lift. This convention works also after folding since each sample can be evaluated as a one-sided limit.

For a point $0<x<1/2$, the list of allowable $v$ in $|x+v|\le s$ after folding consists of the first $L$ terms of $0,-1,1,-2,2,\ldots$, with $0\le L\le a$. Change the word variable by $z=qr\bmod a$. Evaluating its polynomial at a primitive $a$th root $\zeta$ over $\overline{\mathbb F}_2$ now gives the sum $A_L$ of $\zeta^{-v}$ along that list, since $\sum_{(r,a)=1}\zeta^r=\mu(a)=1$ in the field (sum over residues). A word of period $a/3$ evaluates to zero by translation. Thus its two lists have equal values at both $\zeta$ and $\zeta^{-1}$.

The only zero lists have length $0$ or $a$ by geometric summation. An odd list is symmetric about zero in $-v$, an even list about $1/2$, so lists of opposite parity cannot agree at both roots unless zero. For same-parity interior lengths $2r+e<2s+e$, $e=0,1$, multiply the difference at $\zeta$ by $1+\zeta$. Up to a monomial the result is
$$
 (1+\zeta^{s-r})(1+\zeta^{s+r+e}),
$$
nonzero because both exponents are between $1$ and $a-1$. Hence the two list words agree identically, proving the consequence.

For $1\le y<q/4$, within each interval of fixed formula for $Y(2y)$ the expression $Y(3y)$ has at most four pieces. Indeed $0<3y/q<3/4$ covers at most two changes of moving lifts and one reference change. Simultaneous changes at integer or half-integer points do not hit samples. On each piece the right side has period $a/3$ in $y$. If the piece contains $a$ consecutive samples, equality transfers this period to the entire left word since two is invertible modulo $a$. So that left word vanishes.

Consequently an interval of nonzero word in $z$ contains at most $4(a-1)$ even positions, hence at most $8a-7$ positions altogether. At least one word vanishes because the half interval has length at least $20a$. If only the lower word is nonzero, the signed support of $Y$ has radius less than $8a$.

For an upper word, write $M=(q-1)/2$, $b=\min(k\bmod q,q-(k\bmod q))$. The last position $L$ of the lower formula is $b$ or $b-1$, allowing an empty lower interval. When $2y>L$ we have $3y>b$. This leaves at most two possible changes of formula for $Y(3y)$, at $q/2$ and $q-b$ in the variable $3y$. Thus the upper interval has length at most $6a-5$, so $b\ge L\ge M-6a+5>q/3$. Now $3y>q/2$ as well, leaving at most two pieces. Hence the length is at most $4a-3$, so $V(z)=Y(z/2)$ has signed support of radius less than $8a$.

Use $V=Y$ in the lower case. In either case $V(2x)=V(3x)$ is impossible at $x=z/2$ for an outermost hit $z$. Another hit $w=3z/2$ would have $2w=3z$ in the integers since $2|w|+3|z|<40a<q$, contradicting maximality.

## 6. Why searching for triples can fail

For $q=8831$, the [cyclic polynomial calculation](windows.md#3-two-short-intervals-at-the-prime) with generator 7 gives the gcd $1+X+X^2+X^3+X^4$. Reducing the positions' discrete logarithms modulo five, an indicator is therefore in $\mathcal S$ precisely when the five class counts have the same parity. Indeed the gcd divides $X^5-1$, so the reduced polynomial of degree at most four is either zero or that gcd.

Every odd certificate needs at least five positions. The least positive representatives of its five classes are $1,5,25,11,13$, so the minimum possible sum is $55$. For $H=69$ and odd $PQ$ the previous short-set test would require
$$
 4415>68(1+2\cdot55)=7548,
$$
which is impossible. Yet 2 and 3 have the same class, giving the even certificate in §5 since $8831>40\cdot69$. For instance $P=1,Q=171$ gives first occurrence at 69. The root ratio has nonintegral rational trace $1/171-2$, so it is nontorsion. This example compares the two short-set tests only.

[The audit](audit_short_jump.py) checks the polynomial, minima and first occurrence. It sweeps every moving cutoff through $aq/2$ against three references at $(q,a)=(5501,5),(1151,3),(8831,69)$, testing binary independence of the translated masks plus one whenever the mask is nonzero. The respective counts with multiplicities are 41,254, 5,174 and 914,003. These are finite checks. There is no Lean verification of this draft.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
