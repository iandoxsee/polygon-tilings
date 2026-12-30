# A valuation constraint on pairs of candidate cutoffs

**Paper draft.** Use the [first-strip hypotheses](firststrip.md), with $5\le p<q$ odd primes and $P$ even or $4\mid Q$. Let $T$ be the sign cutoff for $N=pq$, $0\le T\le (N-1)/2$. We can test the entire angular range, without any conditions on ranks or on the relative sizes of the primes. The test gives a list of candidates. It need not show that the list is empty.

For each fixed return bit $E$ the number of candidate integers $T$ is at most
$$
 \lfloor q/2\rfloor + 2(\lfloor p/2\rfloor+1)\lceil\log_3 q\rceil . \tag{1}
$$
Thus the possible fraction is $O(1/p+(\log q)/q)$. Take the union over the two bits if necessary. This is a count of cutoffs at a fixed conductor. It gives no density theorem for a fixed Lucas sequence.

![A test distinguishes two cutoffs in the second strip at 505.](ternary.svg)

## The test

Put $I(T)=\{1\le j\le T:(j,N)=1\}$. For $m=3^k$ and $u$ any inverse power of two modulo $q$ (including 1), define
$$
 F_{m,u}(j)=\lfloor muj/q\rfloor-\lfloor uj/q\rfloor\pmod 2 .
$$
This expression is unchanged by lifting $u$ or reversing $j$ modulo $q$. Test
$$
 |I(T)|=E\chi_q(-1),\qquad
 \sum_{j\in I(T)}F_{m,u}(j)=E\chi_q(m)\pmod2 . \tag{2}
$$
Here $\chi_q$ denotes the Legendre bit. These are necessary by [the sign comparison](firststrip.md#1-why-the-local-equations-hold). The translated sine unit at level $q$ reduces to $m$ at a returning prime. Its norm after lifting has positive sign by the even relative degree.

Write $T=Jq+r$, $0\le r<q$, and $d=\min(r,q-1-r)$. Split each strip of fixed $J$ by the two directions $r\le(q-1)/2$ and $r>(q-1)/2$. In either direction form sectors
$$
 (1-3^{1-k})q/2\le d < (1-3^{-k})q/2,\qquad
 1\le k\le\lceil\log_3 q\rceil .
$$
For this sector use just $m=3^k$ and $u=1/D$ for powers of two $D$ through $q$. This choice extends the [sector calculation](sectors.md) to arbitrary distances from the midpoint.

**Separation.** If $T_1<T_2$ survive in one directed sector of one strip, with the same $E$, then
$$
 v_2(T_2-T_1)=v_2(\lfloor T_2/p\rfloor-\lfloor T_1/p\rfloor),\qquad v_2(0)=\infty . \tag{3}
$$
In particular, $\lfloor T/p\rfloor$ determines at most one candidate in each such sector. Sweeping the endpoint $T$ from zero gives at most $2(\lfloor p/2\rfloor+1)\lceil\log_3 q\rceil$ initial sectors, cut at most $\lfloor q/2\rfloor$ further times by multiples of $p$. This proves (1).

## Why equal valuations are forced

In the gap $T_1<j\le T_2$ no multiple of $q$ occurs. On every position,
$$
 \lfloor j/q\rfloor=J,\qquad \lfloor mj/q\rfloor=mJ+A,
$$
where $A=(m-3)/2$ in the ascending direction and $A=(m+1)/2$ in the descending direction. For the second assertion reflect $j-Jq$ into $q-(j-Jq)$. In either direction $(m-1)/2+A$ is odd.

Subtract the two tests. Modulo two we count the entire gap and add back its multiples of $p$. These are consecutive lists with steps $h=1,p$ and lengths the two arguments of (3). Suppose the valuations differ. If one length is odd the cardinality test already fails. Otherwise let $D$ be the smaller of the exact powers of two dividing the nonzero lengths, taking the nonzero length alone if necessary. Choose $u=(1+cq)/D$ integral so $c$ is odd. Throughout both lists
$$
 F_{m,u}(hi)=
 \left\lfloor\frac{mchi+mJ+A}{D}\right\rfloor-
 \left\lfloor\frac{chi+J}{D}\right\rfloor\pmod2 .
$$
The omitted fractional numerators are less than one. Each word has period $D$ and odd weight per period. Indeed, summing the two floors over $0\le i<D$ and subtracting, the residues permute and leave
$$
 (m-1)ch(D-1)/2+(m-1)J+A.
$$
The two lists contain opposite parities of complete periods. This contradicts equality of the tests and proves (3).

The same proof is constructive. In a sector cell of fixed $\lfloor T/p\rfloor$ the cardinality determines $T\bmod2$. Given $T\bmod D$, the two lifts modulo $2D$ have opposite test bits for $u=1/D$ whenever both occur in the cell. Test one representative to determine the lift. A logarithmic number of tests in $q$ recovers the only possible endpoint, if present.

## More than two primes

Still take $n=N,2N>30$ and odd squarefree $N=qR$ with $q\ge5$ its largest prime and $R>1$. In the same coefficient classes the sign comparison at $q$ still holds, by [projection to lower levels](firststrip.md#more-than-two-primes). The even relative degree is now $\varphi(R)$. With the same directed sectors, any two survivors at the same $E$ must have the minimum among
$$
 v_2(\lfloor T_2/h\rfloor-\lfloor T_1/h\rfloor),\qquad h\mid R,
$$
attained an even number of times. Indeed inclusion-exclusion now gives one list of odd step $h$ per divisor, and the proof counts minimum-valuation lists modulo two. Thus there is at most one candidate between successive cuts at multiples of primes dividing $R$, within each sector. In (1) replace $p$ inside the parentheses by $R$ and the first term by $\sum_{\ell\mid R,\ \ell\text{ prime}}\lfloor N/(2\ell)\rfloor$.

The [finite check](audit_ternary.py) compares pairs of cutoffs with identical test values, even if those values could not come from either choice of $E$. It checks 81,782 collisions in 541 conductors with two, three or four distinct odd prime factors. No Lean verification is asserted. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof, exposition and checks.

## A comparison that removes all coefficient restrictions

For any odd $N$ with $n=N$ or $2N$ above 30, allow arbitrary prime multiplicities. Suppose its largest prime $q$ is at least five. Use $R$ equal to the product of **distinct** primes dividing $N$ other than $q$, and put $I(T)=\{1\le j\le T:(j,N)=1\}$. Use $0\le T\le\lfloor(N-1)/2\rfloor$ for the prefix describing the signs up to complementation. The minimum-valuation conclusion still holds for any two actual failures at the same $n$ with the same $P\bmod2$, $Q\bmod4$ and comparison bit defined below. Hence the candidate count per such class is at most
$$
 2(\lfloor N/(2q)\rfloor+1)\lceil\log_3 q\rceil+
 \sum_{\ell\mid R,\ \ell\text{ prime}}\lfloor N/(2\ell)\rfloor .
$$
All steps $h$ are odd. The count is useful mainly for conductors with no small prime factors.

To prove the comparison put $s=1$ at $n=N$ and $s=-1$ otherwise. Set $B=P^2-2Q-sQ\eta_1$ at conductor $N$. Use [the arithmetic argument of §1](angle-lock.md#1-what-is-being-measured), before any size or signature constraints. At failure $B$ is a dyadic unit with all valuations even except possibly above $q$. This follows by the order test since the order at any smaller index prime would have to be divisible by $q$. The comparison bit is the parity of the valuation of its norm at $q$, plus the parity of the relative degree to the real field of conductor $q$ if the signs are complemented. Two such elements $B$ with the same indicated coefficient residues agree modulo four. Their ratio is one modulo four, so it pairs trivially with units at two. Pair that ratio with $-1$ and the translated sine units at level $q$. At places over $q$ their reductions are $-1,m$ respectively, so after summing with residue degrees the finite contributions exactly cancel the possible full-sign terms by equality of comparison bits. Indeed the full sign at level $q$ is the Legendre bit by Eisenstein's lemma. Thus the left sides of (2) agree between the two cutoffs. The argument above only used that equality. This comparison bounds the number of possible exceptional cutoffs even when their individual right-hand sides have not been evaluated.
