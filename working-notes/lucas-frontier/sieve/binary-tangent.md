# A telescoping test for the second tangent

**Proof draft.** The [second tangent calculation](curvature.md) needed a specific sum to be one modulo two. At 277 and 349 this was checked separately. Here is an infinite family for which the equality follows from the order of two, along with a test for any other pair of orbits. This settles the choice of branch indices for one step. The other global descent and tangent-rank tests are still needed.

Take $p\ge13$ prime, $G=(\mathbb Z/p)^\times/\{\pm1\}$ and $\eta_i=\zeta_p^i+\zeta_p^{-i}$. The branch set $I$ in that proof is a union of two distinct cosets of an odd-order subgroup $H$ of $G$, of order $r\ge3$. At the even centers the needed residue is
$$
                 S\bmod2=\sum_{i\in I}\frac1{\eta_i}
$$
in the full residue algebra, by the logarithmic derivative in [§4](curvature.md#4-reproducing-the-new-test).

**Choice valid for every prime with $v_2(\operatorname{ord}_p 2)=2$.** Write $\operatorname{ord}_p 2=4r$ with $r$ odd. Take
$$
                  H=\langle4\rangle\ \text{in }G,\qquad I=H\cup2H .
$$
Then $H$ has order $r$, the two cosets are distinct, and $S\equiv1$ at **every** dyadic place. The case $r=1$ would require $p\mid15$. This applies in particular to all $p\equiv5\bmod8$ in range, since two is then a nonsquare and $4\parallel p-1$.

![The two terms contributed by one trace cancel the adjoining terms around a doubling orbit.](binary-tangent.svg)


**Proof.** Work in the cyclotomic ring modulo two, with $Z$ the image of $\zeta_p$. All the denominators below are units. Write $A(y)=1/(1+Z^y)$. In characteristic two
$$
     1/\eta_i=A(i)+A(2i),\qquad A(-i)=1+A(i).
$$
The $2r$ indices $2^j$, $0\le j<2r$, represent $I$. Thus the sum telescopes to $A(1)+A(2^{2r})=1$ since $2^{2r}=-1\bmod p$. The calculation uses no choice of prime over two. More generally for **any** doubling-stable set the answer is the parity of the orbits which return with a minus sign in the unfurled group.

For example at 277 the choice $H=\langle4\rangle$ has order 23. At 349 the full doubling orbit has size 174 in $G$, so this rule would use a much larger set than the 58 indices of the original calculation. There is a simple way to test smaller sets too.

## Any two cosets

For each coset $C$ of $H$ in $G$ form the bit
$$
       u(C)=\#\{1\le j<p:j\equiv3\bmod4,\ [j]\in C\}\bmod2 ,
$$
where $[j]$ is reduction modulo sign. Then for $I=H\cup bH$ the exact condition is
$$
                    S\equiv1\quad\Longleftrightarrow\quad
                    u(C)+u(b^{-1}C)=1\quad\text{for every }C .
$$
In particular the index of $H$ must be even and the bit vector must have half its entries equal to one.


Indeed $A(2i)=\sum_{j=1,3,\ldots,p-2}Z^{2ij}$ by multiplication by $1+Z^{2i}$. Multiply by $Z^i$ to get $1/\eta_i$. The exponents before multiplication by $i$ are $3,7,\ldots,2p-3$. Opposite pairs about $p$ give the trace terms indexed by $3,7,\ldots$ below $p$. A possible central term at $p$ cancels over the even set $I$. In the basis of all folded traces, the resulting coefficient at a member of $C$ is exactly $u(C)+u(b^{-1}C)$. The traces form a basis modulo two because the nonconstant powers $Z^j$, $1\le j<p$, are a basis in the full cyclotomic ring modulo two. Their sum is one, giving the criterion.

The [replay](audit_binary_tangent.py) compares this test with direct arithmetic in the cyclotomic ring for the two original pairs and verifies the orbit choices for small examples. In the tangent test itself the two choices of the extra bit in [equation (2)](curvature.md#3-subtract-a-known-class) differ by the old first direction. Thus if that direction was already allowed, the two new directions stand or fall together by linearity.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, checks and writing. This is a paper argument without Lean verification.
