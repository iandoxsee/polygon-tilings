# A binary sum test at (56,15)

[General sign calculation](antipodal.md) · [Pair theorem](pair-detect.md) · [Finite checker](check_56.py) · [Run log](fixed-56-checks.txt)

**Proof draft.** Let $P=56,Q=15$ and $n=2^c m>30$ with $m$ odd and at least two distinct primes dividing $m$. Put
$$
               W(m)=\sum_{p\mid m,\ p\ {\rm prime}}2^{v_2(p^2-1)-3}.
$$
There is a witness whenever
$$
                  2^{\max(c-1,0)} W(m)\in\{2,8,16,128\}.
$$
This depends only on the primes present and the power of two. In particular choose **any 2, 8, 16 or 128 distinct primes congruent to 3 or 5 modulo 8**, each to any positive exponent. Both the resulting odd index and its double work above 30. These classes contain half the odd primes in relative density. The assertion specifies the number chosen. For four such primes the same argument covers $c=2,3,6$.

For the four respective targets take $(k,\ell)$ as follows.
$$
                 (3,151),\ (5,25087),\ (6,127),\ (9,350719).
$$
The checker verifies primality, $\ell\equiv3\bmod4$, and exact rank $2^k$ for each. For instance computing $U_i\bmod\ell$ through $2^k$ suffices. As in [the inert calculation §5](antipodal.md), put $v=k-\max(c-1,0)$. We have $v\ge3$ since $W(m)\ge2$. The nonsquare bit $f(a)$ of $L_c(a)$ on odd inputs has period dividing $2^{v+1}$ and changes under addition of $2^v$.

We can negate each prime multiplier independently when computing the product of differences. Indeed $f(-a)+f(a)$ is constant on odd inputs by $U_{-a}=-Q^{-a}U_a$ and $V_{-j}=Q^{-j}V_j$. Changing one multiplier thus adds a constant before the other differences, which kill it. Keep the original starting point unchanged. Orient each prime to $\epsilon p\equiv1\bmod4$. Then
$$
   v_2(\epsilon p-1)=v_2(p^2-1)-1.
$$
Our condition is exactly the sum in [§5](antipodal.md) with target $2^{v-2}$. Every valuation is at most $v$, so the binary shift calculation applies. This gives $(C_n/\ell)=-1$.

Both roots are positive and $C_n>0$. A failure therefore requires a returning prime. With two odd prime factors in the index the only possible return is at the largest prime $q$, with order $H=n/q^{v_q(n)}>2$. Thus $q$ avoids $PQ\Delta$ and first appears at $H$. The repository's real-root [Return theorem](../sieve/return-rank.md) gives a witness at $Hq^{v_q(n)}=n$, as required. This use of Return is the paper input beyond the elementary local calculation.
