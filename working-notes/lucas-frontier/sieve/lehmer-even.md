# A square root of the recurrence gives extra Jacobi tests

**Proof draft.** Take coprime integers $P,Q$ and $U_0=0,U_1=1,U_{j+2}=PU_{j+1}-QU_j$. A witness at $n$ is a prime $\ell$ outside $P^2-4Q$ dividing $U_n$ to an odd power and dividing none of $U_1,\ldots,U_{n-1}$.

**Lucas conclusion.** Suppose $P^2>4Q$ and $Q=t^2$ with $t\equiv2\bmod4$. Then **every $n\ge5$ has a witness**. This includes $p^2$, $pq$ and all higher products, with no restrictions on the primes of the index. For $(P,Q)=(19,36)$ we have $U_4=19\cdot17^2$ with $19=U_2$, so the cutoff is sharp for the family.

![The terms at even positions of a Lehmer sequence recover the Lucas sequence.](lehmer-even.svg)

Why take square roots? With $4\mid Q$, Jacobi symbols between ordinary Lucas terms lose almost all dependence on the index, as in [Granville, Corollary 6.3](https://arxiv.org/abs/1212.6306). Insert intermediate terms by taking square roots of the two characteristic roots. Their product is now $2\bmod4$. The sum of the new roots can be irrational, so we use Lehmer's normalization. A second normalization by a power of $t$ leaves a single extra Jacobi character, which cancels at mixed indices.

## 1. The stronger statement

Take coprime integers $A,t$ with $A>0$, $B=A-4t>0$, $t\equiv2\bmod4$. Put
$$
 \theta=(\sqrt A+\sqrt B)/2,\qquad \psi=(\sqrt A-\sqrt B)/2.
$$
Then $\theta\psi=t$ and $\theta>|\psi|>0$. Define $W_j$ by dividing $\theta^j-\psi^j$ by $\theta-\psi$ at odd $j$ and by $\theta^2-\psi^2$ at even $j$.

**Lehmer claim.** For $n>2$ outside $\{3,4,6,8\}$, the homogeneous cyclotomic value $C_n=\Phi_n(\theta,\psi)$ has a prime $\ell\nmid n$ of odd valuation. This gives a first divisor of $W_n$ outside $AB$ to odd order.

For the Lucas conclusion make $P$ positive by changing alternating signs if necessary, take $t>0$, and put $A=P+2t$. Then $B=P-2t$ and $W_{2n}=U_n(P,t^2)$ with $AB=P^2-4Q$.

More generally, for **every even $s\ge2$**, set $P_s=\theta^s+\psi^s$, $Q_s=t^s$. These are coprime integers by the trace recurrence for $\theta^2,\psi^2$ with sum $A-2t$ and product $t^2$. We have
$$
 U_n(P_s,Q_s)=W_{sn}/W_s,\qquad P_s^2-4Q_s=AB W_s^2.
$$
So $n>1$ and $sn>8$ suffice, since the witness for $sn$ misses $W_s$ and all earlier sampled terms. This gives families with unbounded $v_2(Q_s)$.

The initial values $1,1,A-t,A-2t$ and $W_{j+4}=(A-2t)W_{j+2}-t^2 W_j$ show that the $W_j$ are odd integers coprime to $t$. Positivity follows from the roots. For $n>2$, the factorization $W_n=\prod_{d\mid n,\,d>2} C_d$ gives positive odd integral factors by induction, since each $C_n$ is an algebraic integer. For any prime $\ell\mid C_n$ reduce the roots at a prime above $\ell$. They are units there. The order of $g=\psi/\theta$ is $h=n/\ell^{v_\ell(n)}$ by the cyclotomic factorization in characteristic $\ell$ (the $\ell$-power part only repeats roots). Since $g+g^{-1}=A/t-2$, Frobenius fixes or inverts $g$, giving $h\mid\ell-1$ or $h\mid\ell+1$.

If $\ell\nmid n$, then $h=n>2$, so $\ell\nmid AB$, no earlier $W_j$ vanishes there and the valuation in $W_n$ is the one in $C_n$. If $\ell\mid n$, then every other prime of $n$ is smaller than $\ell$, since $\ell$ is odd and $\ell+1$ is even. Thus **failure of the claim implies $C_n=y^2$ or $q y^2$**, with $q$ the largest odd prime of $n$ in the second case.

For $n=2j$ with $j>1$ odd, replacing $\psi$ by $-\psi$ changes $(A,t)$ to $(B,-t)$ and $C_{2j}(A,t)=C_j(B,-t)$. The off-index primes are unchanged because $C_j$ is odd. It remains to treat odd $n\ge5$ and multiples of four greater than eight.

## 2. The extra test

For odd $r$ put $R=(r-1)/2$ and
$$
 F_r=t^{-R}W_r=g^{-R}(1+g+\cdots+g^{r-1}).
$$
Use rational residues only at moduli coprime to their denominators. For $d>2$ coprime to $r$, let $H_d(r)$ be one if the least positive inverse of $r$ modulo $d$ exceeds $d/2$, zero otherwise. Put $H_2(r)=0$ and $\kappa=[A\equiv3\bmod4]$.

For positive coprime odd $r,d$ with $d>1$ we have the Jacobi identity
$$
 \left(\frac{F_r}{W_d}\right)=(-1)^{H_d(r)}\left(\frac rd\right)^\kappa. \tag{1}
$$

First, modulo $W_d$ the geometric sum of length $d$ vanishes and $g^d=1$. These computations can be made in the ring of integers with $t$ inverted and descend to rational residues by integrality. Hence $F_r$ is periodic modulo $2d$ in $r$ and negating the index negates the value. For odd $d>1$, writing $D=(d-1)/2$, we have
$$
 W_d\equiv(-t)^D\pmod A,\qquad W_d\equiv-A^D\pmod4.
$$
Indeed the usual Lucas polynomial in $\sqrt A,t$ has last term $(-t)^D$ and starts with $A^D-(d-2)tA^{D-1}$, with higher powers of $t$ zero modulo four. Thus negating $r$ multiplies both sides of (1) by $(-1)^{1+\kappa D}$.

Second, $F_{d+2}^2\equiv g+2+g^{-1}=A/t\bmod W_d$. Consequently, writing $(-1)^e=(-1)^\kappa(\frac{-t}A)$, reciprocity gives
$$
 \left(\frac t{W_d}\right)=\left(\frac A{W_d}\right)
 =(-1)^{\kappa+eD}.
$$
On exchanging $r,d>1$, quadratic reciprocity therefore gives the sign exponent on the left of (1)
$$
 (1+\kappa R)(1+\kappa D)+R(\kappa+eD)+D(\kappa+eR)
 \equiv 1+\kappa RD\pmod2.
$$
On the right we get the same exponent since $H_d(r)+H_r(d)=1$. Indeed for the two least inverses $u,v$ one has $ru+dv=rd+1$. This puts exactly one above halfway. Reduce the larger index to the absolute least residue modulo twice the smaller and exchange as needed. Coprimality and oddness give strict descent, ending at $r=1$, where (1) holds.

## 3. Pass to one factor

Take odd $r>1$ coprime to $n$ and $u>0$ inverse to $r$ modulo $n$. Write
$$
 N(n,x)=\mu^2(n)+\#\{1\le i<2x\operatorname{rad}(n)/n:\gcd(i,n)=1\}.
$$
Then $\sum_{d\mid n,\,d>2}\mu(n/d)H_d(r)\equiv N(n,u)\bmod2$. Indeed $H_d(r)$ has the parity of $\lfloor 2u/d\rfloor$, counting multiples of $d$ below $2u$. Including $d=1$ adds $\mu(n)(2u-1)$, and $d=2$ when present adds an even number since $u$ is then odd. By inclusion-exclusion the full sum counts integers below $2u$ divisible by $n/\operatorname{rad}(n)$ whose quotient is coprime to $n$.

For odd $n$, multiply (1) over the divisors with Möbius weights. The symbols are nonzero by (1). Since $\prod_{d\mid n}d^{\mu(n/d)}=\Phi_n(1)$, we get
$$
 \left(\frac{F_r}{C_n}\right)=(-1)^{N(n,u)}
 \begin{cases}
 (\frac rp)^\kappa& n=p^a,\\
 1&\text{otherwise}.
 \end{cases} \tag{2}
$$

For $4\mid n$, all contributing divisors $d$ are even. Now put the **test** in the denominator. Modulo $W_r$ we have
$$
 t^{1-d/2}W_d=F_{d+r}/F_{2+r}.
$$
Indeed the geometric sums of lengths $d+r,2+r$ reduce to those of lengths $d,2$ and $F_{2+r}^2\equiv A/t$ is a unit. The Jacobi symbol of the right side against $W_r$ is
$$
 (-1)^{H_r(d)+H_r(2)}\left(\frac{2d}r\right)^\kappa
 =(-1)^{H_d(r)}\left(\frac{2d}r\right)^\kappa
$$
by (1) and the inverse identity, including $d=2$. Multiplying with Möbius weights cancels the constant factor and introduces $t$ to an even power since $4\mid\varphi(n)$ here. Hence
$$
 \left(\frac{C_n}{W_r}\right)=(-1)^{N(n,u)}
 \begin{cases}
 (\frac 2r)^\kappa& n=2^a,\\
 1&\text{otherwise}.
 \end{cases} \tag{3}
$$

## 4. Why the signs cannot come from a square class

All units $u$ occur by choosing suitable odd representatives $r>1$.

* For $n=p^a$ odd, the left side of (2) at failure would be $1$ or $(\frac rp)$, since $p\mid C_n$ forces $g=1\bmod p$ in the residue field, so $F_r\equiv r$. For $a=1$ and $p\ge5$, the sign $(-1)^{H_p(r)}$ is not multiplicative in $u$. Both $2$ and $(p-1)/2$ are below halfway and their product is above it. For $a\ge2$ take $u=1$ and $1+((p+1)/2)p^{a-1}$. The two choices agree modulo $p^{a-1}$ and flip $H_{p^a}$, so $N$ changes parity with the character fixed.
* For $n=2^a$, $a\ge4$, failure requires a square. Use $u=1,1+2^{a-1}$. Again $N$ changes parity and $(\frac 2r)$ is unchanged.
* For mixed $n$, a square contradicts the nonconstancy of $N(n,u)$ modulo two on units by Granville's Proposition 4.1. Suppose $C_n=q y^2$. Write $n=q^a h$ with $q\nmid h$. Now $h>2$ and $h\mid q\pm1$. If $u,u'$ agree modulo $h$, choose odd inverse representatives $r,r'$ agreeing modulo $2h$. For odd $h$ this is automatic, and for even $h$ one can add $n$ to one representative. Because $g$ has order $h$ in the residue field at $q$, $F_r\equiv F_{r'}\bmod q$. This fixes $(\frac{F_r}q)$ for (2). In (3) we have $4\mid h$, so $W_r,W_{r'}$ agree modulo four and differ by a square factor modulo $q$ since $(r-r')/2$ is even. By reciprocity $(\frac q{W_r})$ is fixed as well. In either case $N(n,u)$ would have constant parity on each class modulo $h$.

The last conclusion contradicts [Granville, Proposition 5.3](https://arxiv.org/abs/1212.6306) with his $(m,p,e,n)$ equal to our $(n,q,a,h)$. For $a\ge2$ it supplies units $u,u+h$ with opposite parity of $N(n,\cdot)$. For $a=1$ it gives odd difference for $N(h,(u+h)/q)-N(h,u/q)$. This has the required parity too. In the difference for $N(n,\cdot)$ the interval has length $2\operatorname{rad}(h)$, so counting integers coprime to $h$ gives an even number. Remove the multiples of $q$, counted by precisely the difference just given. This is the counting step of Granville's Lemma 5.2. The exceptional $h=2$ never enters. This completes the argument.

## Checks and scope

Run [audit_lehmer_even.py](audit_lehmer_even.py) with Python and SymPy. It tests 240 admissible pairs, indices through 110 and odd test indices through 41. It checked 207,840 odd cases and 100,560 even cases in (2) and (3). All four excluded indices occur in the search. These checks do not establish the general identities.

[Granville, §7](https://arxiv.org/abs/1212.6306) asks for an eventual odd-order primitive divisor for each non-periodic Lucas sequence. His Theorem 3 handles real roots and $Q\equiv2\bmod4$ in our convention. Here $A$ need not be a square. This is important when the auxiliary sum $\sqrt{P+2t}$ is irrational. Among other limitations, this construction alone gives no conclusion for general even $P$, nonsquare $Q$ divisible by four or complex roots. Related earlier work includes A. Rotkiewicz, *Applications of Jacobi's symbol to Lehmer's numbers*, Acta Arith. 42 (1983), 163–187. Priority and the exact overlap with earlier Lehmer results remain to be checked. This proof has not been formalized.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the proof and checks.
