# A second splitting for odd square Q and exactly one factor of two in P

**Follow-up.** Read [the audit and extension](audit-transfer.md) for the missing odd-index comparison, the correction at (30,1) and the strengthened cutoffs. This file records the earlier argument.

Research draft for independent review. All implications use the written theorems at [a526915](https://github.com/iandoxsee/polygon-tilings/tree/a526915/working-notes/lucas-frontier/sieve), especially [Common quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/common-quarter.md), [Critical quarter](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/critical-quarter.md) and [Return](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/return-rank.md). The complete theorem has not been formalized.

## Claim

Let $P\equiv2\pmod4$, $Q=v^2$, $v>0$ odd, $\gcd(P,v)=1$ and $|P|>2v$. Replace $P$ by its absolute value, preserving absolute terms. Put
$$
 B=(P+2v)/v,\quad C=\sqrt B>2,\quad D=\operatorname{sf}_{\rm odd}(v(P+2v)).
$$
The last operation multiplies odd primes of odd valuation. Take $n=2^a m\ge13$, $m>3$ odd. Write $S$ for the primes of $D$ missing from $m$, $s=\prod_{\ell\in S}\ell$, $t=ms$. Use the project's test
$$
 \delta_2\prod_{\ell\in S}\delta_\ell T_m(x,u)=1,
 \qquad T_m(x,u)=\sum_{m/4<j<m/2,\ (j,m)=1}
 \big(\lfloor jxu/m\rfloor-\lfloor jx/m\rfloor\big)\pmod2,
$$
where $\delta_h f(x)=f(hx)+f(x)$, $x\not\equiv0\pmod m$, and $u$ is an odd positive unit modulo $m$. A successful test gives a primitive prime divisor of odd multiplicity outside the discriminant at $n$ in the following cases.

| Row | Hypothesis | Indices |
|---|---|---|
| Large | $v_2(B)\ge4$ | all $a$ |
| Middle | $v_2(B)=3$ | $a\ge1$ |
| Critical | $v_2(B)=2$, $B/4\equiv3\pmod4$ | all $a$ |

In particular $D\mid m$ suffices by Common quarter §5. The original direct comparison with $P/\sqrt Q$ in Critical quarter fails for all these pairs. Here we work at virtual index $2n$ with trace parameter $C$, which need not be rational. No integer sampling assumption is needed.

## 1. Splitting at the doubled index

Set $k=2n$, $M=4n$. Take $X$ a primitive $M$th root, $\xi=X+X^{-1}$, $\eta=X^2+X^{-2}=\xi^2-2$. Then
$$
 Z=P^2-v^2(2+X^4+X^{-4})=(P-v\eta)(P+v\eta),
 \qquad P-v\eta=v(C^2-\xi^2).
$$
Since $X^4$ has order $n$, the norm of $Z$ from $K_n=\mathbb Q(\zeta_n)^+$ is the original homogeneous cyclotomic factor. Work in the larger real cyclotomic field of level $L=2^{\max(3,a+2)}t$ for Large and Middle, or $L=M s$ for Critical. It contains $C$ by the conductor formula (in Critical, $D\equiv3\pmod4$). Even valuations remain even on extension.

Suppose a witness is absent. By Common quarter §1 every odd valuation of $Z$ in $K_n$ is even, except possibly at $p$ for $n=p^j$ or $2p^j$. Away from $v$ a zero specifies the residue of the integral generator $X^4+X^{-4}$, so a single prime of residue degree one accounts for the entire norm valuation. At a prime outside $n$ this is the exact primitive valuation. At an odd index prime with reduced order greater than two, Return excludes failure. No prime of $v$ divides $Z$.

Consider the comparison elements of the earlier proofs,
$$
 R=1+C/\xi,\qquad W=(\xi+C)/(\xi+2).
$$
At an odd place away from $v$ with $\eta,\xi$ units, both stages preserve parity. The factors $P\pm v\eta$ cannot vanish together, and the factors $C\pm\xi$ cannot vanish together. Also $\xi+2$ is a unit since $-X$ has order divisible by two distinct primes. At primes of $v$, $C$ has strictly negative valuation, giving uniform pole orders over each prime, including any denominator contribution from $\xi$ to $R$.

At odd primes reduction of $X$ loses only the residue-characteristic part of its order. Consequently:

* $\xi$ can vanish only for $n=m=p^j$ at $p$. It has valuation one in the full field over $p$ by $\xi=X^{-1}(1+X^2)$ and the primitive $p^j$th root $-X^2$. A positive valuation of $C$ is at least $\varphi(p^j)/2>1$. Thus each of $R,W$ has uniform valuation over $p$, even if $p$ divides $v$. In this case only quotients $hR/R$ or $hW/W$ are used.
* $\eta$ can vanish only for $n=2p^j$ at $p$. Here $\xi$ is a unit. The old zero can occur only if $p\mid P$, in which case $p\nmid vD$ since $B\equiv2\pmod p$. Valuations at that prime need not be uniform. Require the multiplier of the test unit to satisfy $u\equiv1\pmod{16s}$. Indeed $L=8p^j s$ here and the $p$-power part of a root of unity reduces to one. The denominator of the sine quotient stays nonzero since the test exponent is odd. Its monomial is one by the congruence modulo $16s$. Thus the unit reduces to one above $p$, killing any odd-place symbol. This leaves $u\bmod m$ arbitrary by CRT.

The trace $\xi$ is a dyadic unit since $m>3$. Both exceptional-place treatments use the original index $n$.

## 2. Applying the common quarter comparison

In Large and Middle use $hR/R$ paired with the sine unit $E_L(x,u)$ of Common quarter §2. The preceding analysis makes all odd-place symbols trivial, imposing $u\equiv1\pmod{16s}$ if needed. The sign of $R$ at each real embedding is the sign of $C/\xi$ because $|C|>2$. The character contributes a constant bit after taking the quotient, invisible by norm positivity.

In Large, $v_2(C)\ge2$, so the quotient is one modulo four for all $h$. In Middle, $v_2(C)=3/2$ and $M$ is divisible by eight in the allowed range. Take $h=1+M/4$ modulo $M$ lifted to a unit at $L$. Then $hX=\pm iX$, and both $h\xi\pm\xi$ have valuation at least $1/2$ at two. Thus the quotient is again one modulo four. The remaining sign computation and projection are exactly Common quarter §§2–3 at $M=2^{a+2}m$. There is no odd-level $b=0$ case. The resulting obstruction is the displayed test at $m$.

## 3. Applying the critical comparison

In Critical, $C=2c$ with $c^2\equiv3\pmod4$ and $\mathbb Q(c)=\mathbb Q(\sqrt D)$ of conductor $4D$. Take $X=\theta w$ in the notation of Critical quarter, with $e=2^{a+1}$, $\theta=\zeta_{2e}$ and $w=\zeta_t^s$. This is primitive of order $M$. The local calculation of Critical quarter §§2–3 depends only on this conductor and dyadic square class. Indeed $c/i$ belongs to the odd cyclotomic field and is one modulo two there. The critical digit of $W=1+2(c-1)/(\xi+2)$ is unchanged.

For $e=2$ and $e\ge8$ the proof uses $hW/W$ with $h$ fixing $C$. All odd and real contributions vanish by §1 and the sign of $W$. For $e=4$ it uses $W$ itself. The only possible nonuniform odd zero was handled by the test-unit congruence above when $p\mid P$. In that event $p\nmid D$ and $D=s$, so $u\equiv1\pmod{16s}$ fixes $C$ as required. Otherwise use the original choice $u\equiv\pm1\pmod{16}$ fixing $C$, possible since $D\equiv3\pmod4$. The uniform poles are over primes of $v$, and their aggregate symbols vanish by the positive reduced norm argument in Critical quarter §4. The character-sign permutation there also applies unchanged. Critical quarter §§4–5 give the same displayed obstruction at the original odd part $m$.

## 4. Consequences and limits

**Update from the parallel work.** The [two-difference argument](q3.md) now supplies a proposed proof of the additional squarefree sign hypothesis used below. Thus the unrestricted consequences below follow at the level of proof drafts. The finite peeling certificate remains an independent fallback for small prime supports.

* For $(P,Q)=(10,1)$, $B=12$ and $D=3$. Every index from 13 with all prime factors at most 10,000 has a witness, conditional on the [peeling certificate](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/peeling.md) and its dependencies. Use only the sign part of that certificate, leaving odd parts $1,3,5$ after the explicit check at $15$. At indices at least 31 use the [universal bases](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/universal.md) $32,48,40$ and doubling. At $16,20,24$ the primitive remainders are $46099201,92188801,92198401$, all nonsquares. No assumption $3\mid Q$ is made here.
* For $(P,Q)=(30,1)$, $B=32$ and $D=1$. **Every even index from 14** has a witness, conditional on the common quarter inputs and the universal bases $32,48$. Only odd parts $1,3$ remain, with primitive remainders $325142092801,650284185601$ at $16,24$. More generally $P=8u^2-2$, $Q=1$, $u\ge3$ odd gives $D=1$ in Middle, so every even index from 32 is covered.
* **Conditional on an additional sign theorem.** Suppose $\delta_2\delta_3 T_d$ is nonzero somewhere at every odd squarefree $d>5$ coprime to three. Then every Large or Critical pair with $D=3$ has a witness at every $n\ge31$, and $(10,1)$ at every $n\ge13$. Indeed when $3\mid m$, $m>3$, Common quarter §5 applies. Otherwise project to $d=\operatorname{rad}(m)$ by $x=(m/d)y$ as in Common quarter §5. If $d=5$ and $25\mid m$, [Last kernel](https://github.com/iandoxsee/polygon-tilings/blob/a526915/working-notes/lucas-frontier/sieve/last-kernel.md) applies since $3^4\not\equiv1\pmod{25}$. At $m=5$ the sign test itself fails since $3\equiv-2\pmod5$. The three residual odd parts are covered as above. Infinite examples are $Q=1$, $P=12u^2-2$ for odd $u\ge1$ (Critical) and $P=48u^2-2$ for $u\ge1$ (Large).
* The transfer alone does not establish an additional eventual coefficient count. A successful sign test leaves room for other criteria to overlap, and Large with $D=1$ already comes from sampling when $P+2v$ and $v$ are squares. The remaining quarter class $B/4\equiv1\pmod4$ has the original modulo-four obstruction in this split. For Middle at odd indices the required turn $1+M/4$ is even. For positive nonsquare $Q$, the analogous $B=2+P/\sqrt Q$ has a negative conjugate, so $C$ cannot belong to a totally real field.

[The finite checker](check_transfer.py) enumerates eligible positive $P$ with $P\equiv2\pmod4$, $Q=v^2$, $|P|,|Q|\le1000$. There are 800 Large, 795 Critical, 795 Middle and 797 untreated pairs. Of the allowed tests for $13\le n\le96$, 129,063 passed and all had a witness by direct recurrence. The checker strips every prime common with the discriminant or some $U_{n/q}$ for a prime $q\mid n$, then checks nonsquareness. Strong divisibility justifies the stripping. These data check the application, not the number-field proof.

All 43 Large or Critical $D=3$ pairs with positive $P$ in this box pass direct checks at $16,20,24$. Consequently the above conclusion for $(10,1)$ extends to these 43 pairs and their sign reflections. This is a domain count, with no subtraction for overlaps.

### A lower threshold for the infinite Q=1 family

For $P=12u^2-2$ with arbitrary positive $u$ the 10,000-prime conclusion holds from **17**, and likewise the unrestricted conclusion from 17 under the additional squarefree sign hypothesis. Indeed $B=12u^2$, hence odd $u$ gives Critical and even $u$ gives Large. Only 20 and 24 remain below 31. With $V_j=\alpha^j+\beta^j$ put $A=V_4=P^4-4P^2+2$. The two homogeneous cyclotomic factors are
$$
 C_{20}=V_8-V_4+1=A^2-A-1,\qquad C_{24}=V_8-1=A^2-3.
$$
Both are odd and strictly between $(A-1)^2$ and $A^2$. Also $A\bmod5\in\{2,-1\}$, so $5\nmid C_{20}$, and $A\not\equiv0\pmod3$, so $3\nmid C_{24}$. Thus no index prime interferes, and each nonsquare supplies a witness. If also $u\equiv\pm2\pmod5$, the threshold lowers to 13. Indeed $C_{16}=V_8$ has exactly one factor of two, and $V_8/2=(A^2-2)/2\equiv2\pmod5$ in this case, a nonsquare.
