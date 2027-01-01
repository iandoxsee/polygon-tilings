# An absolute character restriction in the corrected row

[Projected tests](projected-collapse.md) · [Lean identities](AbsoluteBlock.lean) · [Arithmetic audit](audit-absolute.py) · [Output](audit-absolute.txt)

**Independent audit and alternative argument.** For admissible coefficients with $Q\not\equiv2\bmod4$, the projected bounds $|Q|\le2^{19},2^7,2^7$ respectively for $p=337,1009,1021$ hold at $p$ without restriction on the correction. At $2p$ this argument leaves only $P$ even divisible by $p$ and $Q=-v^2$. The new sign-correlation bounds go further in these examples. The absolute local test below applies independently of any size bound.

Write $s=1,-1$ at $p,2p$ respectively. The **real** signature rank needed in these examples is full in the subfield of degree $d/h$, $d=(p-1)/2$ and $h=3,9,3$ respectively. The [independent computation](audit-projected-direct.cpp) verifies this directly as well as nonconstant real signs of both twists after norm. Thus the subfield index formula suffices without the exact-order decomposition. The **finite** tests compare characters of block products, ignoring zero entries. They prove divisibility of the displacement and give no positivity at real places.

The [earlier bounds](projected-collapse.md#4-three-deficient-fields) leave only even $P$, $Q\equiv s\bmod4$ and a correction. This means $p\mid\Delta=P^2-4Q$ at $p$ or $p\mid P$ at $2p$. Thus $p\nmid Q$. In the earlier normalization $\delta=-1,\lambda_i=1,e=1$, and the norm of $B_i/\pi_i$ down to the indicated subfield is square. This follows from even valuations and the square modulo four, preserved under norm, and odd narrow class number there.

At any accepted prime $\ell\equiv1\bmod p$ one must have $(sQ/\ell)\in\{0,1\}$ in Legendre notation. If $\ell\nmid Q$, the finite test forces $x=s(P^2/Q-2)$ to reduce to $\pm2$. For reduced trace $t=z+z^{-1}$ with $z$ a primitive $p$th root in $\mathbb F_\ell$, each factor is
$$
 sQ(x-t)/(2-t).
$$
It equals $sQ$ at $2$ and $sQ((z+1)/(z-1))^2$ at $-2$. The square norm contains an odd number of such nonzero factors. [Lean](AbsoluteBlock.lean) checks the two identities and odd-product implication. The [audit](audit-absolute.py) tests all signed $sQ\equiv1\bmod4$ of the stated sizes excluding multiples of $p$. Only positive squares survive the first 18, 6, 4 split primes respectively, using direct squaring and Euler's criterion independently.

## The prime index

Here $Q=v^2$ with $v>0$. Since $2+\eta_i=\eta_{i/2}^2$ with indices modulo $p$, the full norm splits into the integers $\prod_i(P\pm v\eta_i)$. Both are odd by the unit property of the traces. They are coprime since a common odd divisor would force opposite traces at one place above it, impossible for traces of roots of odd order. Indeed a trace determines the inverse pair, even in characteristic $p$ where both roots reduce to one. At failure all valuations away from $p$ are even, so at least one integer is square up to sign.

Put $R=|P|$, $d=2k$, and $F(X)=\prod_i(1\pm\eta_i X)$. Neither integer can be square up to sign if
$$
 R>\max(2^{4d+5}v,2^{2d+3}v^{k+1}).
$$
Indeed both are positive there. Let $T$ truncate the analytic square root of $F$ at degree $k$ from constant one. Then $D T$ is integral for $D=4^k$ by binomial expansion. On the circle of radius $1/2$ the root has modulus at most $2^{d/2}$. Cauchy gives coefficients bounded by $2^{d/2+j}$ in degree $j$. Hence $D^2(F-T^2)$ is integral with coefficient norm below $2^{4d+3}$ by $\|T\|_1<2^{d+1}$ and $\|F\|_1\le3^d$. It is nonzero by simplicity, and cannot vanish at $v/P$ by the rational root theorem. Yet if $R^d F(v/P)$ is square, the distinct integers $D R^k\sqrt{F(v/P)}$ and $D R^k T(v/P)$ differ by at most $2^{2d+2}v^{k+1}/R<1$ by geometric tail summation.

The checker verifies that the previously accepted prime product exceeds $B M(M^2+4B)$ for the given coefficient bound $B$ and the larger of the earlier height threshold and this new threshold at $v=\lfloor\sqrt B\rfloor$. Thus the displacement divisibility forces $R>M$. Run with Python 3 and assertions enabled. The global argument remains a paper proof.
