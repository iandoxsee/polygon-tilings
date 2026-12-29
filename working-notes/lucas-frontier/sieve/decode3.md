# A quadratic test without an inverse label at 3s

For ordinary labels at $m=3s$, $s\ge5$ prime, the upper table is determined by the lower answers and one bit. The reconstruction has degree two over $\mathbb F_2$. It works for every cutoff, with no invertibility assumption.

![Only the middle third changes between the two rows.](decode3.svg)

Use the [three-level equations](pair_transport.md#1-the-equations). For given weights write $L(k)=E_s(k)$ and $R_i(k)=E_m(i,k)$ for the upper answer at residues $i,k$ modulo $3,s$. Include the zero answers at identity multipliers. Set

$$
M(k)=L(k)+L(k/3),\qquad J(k)=L(k/2)+L(1/2).
$$

Every ordinary solution satisfies the following linear constraints for all nonzero $k$.

$$
 E_3(2)=1,\quad L(k)+L(-k)=1,\quad
 R_1(k)+R_2(-k)=1,\quad R_1(k)+R_2(k)=M(k). \tag{1}
$$

Moreover, for a single bit $e$ independent of $k$,

$$
 R_1(k)=J(k)(1+M(k))+e\big(M(k)+M(1)\big). \tag{2}
$$

**Why the product occurs.** Choose the sign of $c$ so $z=2c/3\bmod s$ lies in $[1,(s-1)/2]$. Sign change preserves the ordinary answers. For $t=z/k\bmod s$, the lower formula gives $L(k)=f_s(t)+f_s(z)$. Hence $M(k)=f_s(t)+f_s(3t)$ indicates the middle third, while $J(k)=f_s(2t)$ indicates the upper half because $f_s(2z)=0$. The product in (2) selects precisely the top third.

Let $x=2c/s\bmod3$ and $e=[x=1]$. By the [column formula](pair_transport.md#2-a-table-with-at-most-p-different-columns), apart from a constant independent of $k$, row $x=2$ reads $0,0,1$ across the thirds and row $x=1$ reads $0,1,1$. Their difference as functions of the third is the middle indicator. Normalizing at $k=1$ gives (2) since $z$ lies outside the top third. Switching $i$ changes $x$ to $3-x$, and the discarded constants $\lfloor sx/3\rfloor$ have even sum $s-1$. Thus the column sum is $M(k)$. The other three assertions of (1) follow from negation complementing every nonzero half-interval bit.

**Exact scope.** If $L$ has the prescribed inverse form for some normalized $z$, (1) and (2) suffice. Indeed combine $2c=3z\bmod s$ and $2c=s(2-e)\bmod3$ by CRT. The lower tables and the first upper row agree by construction. The column sum fixes the second row.

There is no need to scan inverse labels to recognize $L$. For $q=\lceil\log_2 s\rceil$, the bits $L(2^{-r})+L(1/2)$ for $1\le r\le q$ are the first $q$ digits of $z/s$ in base two, since $f_s(2^r z)=\lfloor2^r z/s\rfloor\bmod 2$. The corresponding half-open interval has length less than $1/s$, giving at most one numerator. Check its range and all the lower entries. Without this final condition (1) and (2) give a relaxation.

**Computation.** Solve (1) first. If the affine space of attainable $L$ has dimension zero or one, every product in (2) is affine on this space since a bit satisfies $u^2=u$. For each choice of $e$, ordinary elimination therefore tests (2). In higher dimensions one can restrict to affine lines or retain the quadratic equations. No general dimension bound is asserted.

The [check](decode3.py) tests all 958 reflected cutoffs $a=3b$, $0\le b<s$, for primes from 5 through 89. Equation (1) is inconsistent in 843 cases. The remaining 104 and 11 cases give lower dimensions zero and one respectively. **Even dropping the inverse condition on $L$, (2) leaves only $s=5,b=3,e=1$.** Retaining the inverse condition but dropping (2) leaves $(s,b,z)=(5,3,2),(7,4,2),(17,8,5)$. The script checks the formulas against every ordinary target in the range and compares with direct four-floor elimination.

The open question is whether (1) and (2) alone are inconsistent for $s\ge7$. The exceptional signs have different upper targets.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument, audit and exposition. Draft for independent review.
