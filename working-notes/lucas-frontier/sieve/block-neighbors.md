# What both neighbors of an index prime see

**Proof draft.** At an index $n=hp^e$, $p$ an odd prime, $p\nmid h$, $h>2$, consider all the primes in $U_{p-1}$ and $U_{p+1}$. There is one exact integer congruence governing both tests, independent of the root type. It explains why these moduli alone cannot exclude an actual square in much of the remaining problem.

![The four terms next to 23 and 29 at index 667.](block-neighbors.svg)

Let $C_j=\Phi_j(\alpha,\beta)$ in the [block theorem](block-dichotomy.md), $d=\varphi(n)/2$ and $\Delta=P^2-4Q$. Put
$$
 L=\Delta U_{p-1}U_{p+1},\qquad
 T=\begin{cases}
 C_h & p\equiv\epsilon\bmod h,\quad\epsilon\in\{1,-1\},\\
 1&\text{otherwise}.
 \end{cases}
$$
Then $T\mid L$ and
$$
 C_n\equiv Q^d\pmod{L/T}.
$$
When $p\equiv\epsilon\bmod h$ we also have
$$
                    C_n\equiv\epsilon p Q^d\pmod{C_h}.
$$
Here $d$ is even. We make no coprimality assumption between the two moduli.

For example, at $n=23\cdot29=667$ neither prime is congruent to $\pm1$ modulo the other. **Every** prime divisor of $U_{22}U_{24}U_{28}U_{30}$ therefore sees a square residue of $C_{667}$ for **every** recurrence. For arbitrary products of at least two distinct odd primes, with arbitrary positive exponents, only the largest prime can give an exception. This test can still constrain a *twisted* square such as $q$ times a square.

### Proof

Write $\Phi_j(X)=\Phi_j(X,1)$. The polynomial
$$
              f(X)=\Phi_n(X)-X^d
$$
is reciprocal of degree $2d$. At any root $x$ of $X^{p-1}-1$ or $X^{p+1}-1$, put $z=x^{p^{e-1}}$. Then $z^p=z^\epsilon$ with $\epsilon=1$ or $-1$ respectively. Unless $x$ has order $h$, we have
$$
 \Phi_n(x)=\Phi_h(z^p)/\Phi_h(z)=
 \begin{cases}1&\epsilon=1,\\ z^{-\varphi(h)}&\epsilon=-1.\end{cases}
$$
Both equal $x^d$ since $\varphi(h)$ is even. The common roots $1,-1$ are double zeros of $f$ by reciprocity, by differentiating at either fixed point of inversion. Hence
$$
 \frac{(X^{p-1}-1)(X^{p+1}-1)}
 {\Phi_h(X)^{[p\equiv\pm1\bmod h]}}\quad\text{divides }f(X).
$$
At the excluded roots of order $h$, the ratio instead evaluates by differentiation at $z$ to $p z^{p-1}\Phi_h'(z^p)/\Phi_h'(z)$. For the minus case use $\Phi_h'(z^{-1})=-z^{2-\varphi(h)}\Phi_h'(z)$, obtained by differentiating the reciprocal identity at a root. This gives exactly $\epsilon p x^d$, proving the second divisibility.

All divisions are integral by monicity. Homogenize and evaluate at $\alpha,\beta$. The first divisor becomes $L/T$ since $(\alpha-\beta)^2=\Delta$. The evaluated quotients are algebraic integers and rational, being ratios of rational integers with nonzero denominator. This proves the congruences including repeated prime factors of the moduli.

[The audit](audit_block.py) checks the integer divisibilities in 1,986 nonexceptional and 702 exceptional cases through 400. Compare the [previous local criterion](return-filter.md) and the broader [limitations of finite tests](local-limits.md). Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the argument and checks.
