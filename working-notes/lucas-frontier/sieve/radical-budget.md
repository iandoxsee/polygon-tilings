# One radical inequality for all the divisors of an index

**Research draft.** The inequality below is unconditional. Its applications to the eventual existence of primes use unproved hypotheses. The fixed-sequence result for $\varphi(n)/n$ bounded below is already in [Riasat, Theorem 1.1](https://arxiv.org/abs/2611.20650). His statement explicitly permits excluding discriminant primes. We use the same rational identity as his Lemma 4.1. Here we track the radical of the *product* of the two companion terms, keeping one explicit estimate for all divisors and allowing the coefficients to vary without a height restriction.

Fix coprime nonzero integers $P,Q$ with nontorsion ratio of the roots $\alpha,\beta$ of $X^2-PX+Q$. Write $\Delta=P^2-4Q$, $U_0=0,U_1=1,U_{n+2}=PU_{n+1}-QU_n$ and $V_n=\alpha^n+\beta^n$. Put $A=\max(|\alpha|,|\beta|)$ and $h=\log A$, using natural logarithms. We have $A\ge\sqrt2$ from the product if $|Q|\ge2$, and directly from the quadratic formula for $|Q|=1$ after excluding torsion.

Let $S_d$ be the product of the primes outside $\Delta$ first dividing the sequence at $d$ and occurring there **exactly once**. An empty product is one. Let $N=2m$ be even. Rearrange
$$
 V_m^2-\Delta U_m^2=4Q^m
$$
as a positive sum, dividing by the common gcd to get a coprime triple $a+b=c$. No term vanishes. Put
$$
 D=\max(0,\log c-\log\operatorname{rad}(abc)).
$$
Writing $x_+=\max(0,x)$ and $\tau$ for the divisor count, we have
$$
 \boxed{\displaystyle
 \sum_{d\mid N}(\varphi(d)h-\log S_d)_+
 \le 2D+8h+\log 2048+2\tau(N^2)\log(2N).} \tag{1}
$$

In particular every set of divisors missing an odd-valuation witness costs the sum of their totients times $h$ on the left. One triple tests both $m$ and $2m$, even for complex roots.

## Proof

The common gcd divides four, since $V_m$ is prime to $Q$. Also $2\alpha^m=V_m+(\alpha-\beta)U_m$, and similarly for $\beta$. Hence $A^N/4\le c\le4A^N$. Using $U_m V_m=U_N$ gives
$$
 \operatorname{rad}(abc)\le 2|Q\Delta|\sqrt{|U_N|\prod_{d\mid N} S_d}.
$$
Indeed a prime of $U_N$ outside $2Q\Delta$ of exponent at least two is paid for by $\sqrt{|U_N|}$. If its exponent is one, its first index $d$ divides $N$ by the order of the reduced root ratio, and $U_d\mid U_N$ gives exponent one there as well. Thus the remaining square root supplies that prime's other half. This is where both companion sequences enter the same bound.

Since $|Q\Delta|\le4A^4$ and $|U_N|\le2A^N$ by the root formula and $|\Delta|\ge1$, squaring and using $c\le e^D\operatorname{rad}(abc)$ gives
$$
 Nh-\sum_{d\mid N}\log S_d\le 2D+8h+\log2048.
$$
It remains to prevent an unusually large term from cancelling another term's deficit.

For $d>1$, $S_d$ divides the absolute value of the homogeneous cyclotomic factor $\Phi_d(\alpha,\beta)$, since all proper factors occur earlier. For $|z|\le1$ we have
$$
 \log|\Phi_d(z)|\le 2\cdot 2^{\omega(d)}\log(2d).
$$
Indeed apply the maximum modulus principle on the circle of radius $1+1/d$. There each $|1-z^j|$ for $j\mid d$ lies between $1/d$ and $1+e<4$, and the Möbius product uses $2^{\omega(d)}$ factors. Apply this to the root ratio of modulus at most one. Summing the possible excesses uses $\sum_{d\mid N}2^{\omega(d)}=\tau(N^2)$, while $\sum_{d\mid N}\varphi(d)=N$ and $S_1=1$. This proves (1).

## What would suffice for uniformity?

Take $N=n$ for even $n$ and $N=2n$ otherwise. As $n\to\infty$, $\log c=Nh+O(1)$ uniformly in $P,Q$. The terms after $2D$ in (1) are $o(\varphi(n)h)$ uniformly, since $\tau(N^2)=N^{o(1)}$ and $\varphi(n)=n^{1-o(1)}$.

* **Ordinary rational abc.** Assuming $c\ll_\epsilon\operatorname{rad}(abc)^{1+\epsilon}$ for each fixed $\epsilon>0$, we have $D=o(\log c)$. Thus for every fixed $\eta>0$ and $\varphi(n)/n\ge\eta$, we get $\log S_n=(1+o(1))\varphi(n)h$ uniformly over **all** admissible $P,Q$. This includes an arbitrary fixed bound on the number of distinct index primes, with unrestricted exponents. It also allows unboundedly many primes when their reciprocal sum stays bounded. The error can depend on $\eta$.
* **All indices.** A sufficient stronger hypothesis, needed only for the displayed Lucas triples, is $D=o(\log c/\log\log\log c)$ as $c\to\infty$. Indeed $n/\varphi(n)=O(\log\log n)$ by the standard totient estimate, and $\log\log n\le\log\log\log c+O(1)$ uniformly. This yields the same conclusion for every sufficiently large $n$ with a single threshold for all coefficients. Ordinary abc supplies no such rate directly.

Thus the second approach would even give a prime of exponent one. It provides no cutoff of 30. The unconditional content is a necessary lower bound on the radical deficit of triples coming from failures. It leaves open whether those deficits can occur.

![The Lucas identity at m=15 sees all divisors of 30, including the missing prime at 30.](radical-budget.svg)

**Example and checks.** At $(P,Q)=(2,-1)$ and $m=15$, $U_{15}=195025$ and $V_{15}=551614$. Their product is $U_{30}$. The new part at 30 is $31^2$, so $S_{30}=1$. The [check script](audit_radical_budget.py) computes first indices and exponents directly and checks the inequalities in the proof on a finite box. These computations test no asymptotic hypothesis.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the derivation, checking and exposition. No priority or formal verification is claimed.
