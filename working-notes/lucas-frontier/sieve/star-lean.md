# The algebra behind the half-turn

In [the self-pairing argument, §2](self-pairing.md#2-multiple-cyclic-factors), a vanishing product in a group algebra forces equality between positions half a cycle apart. [TruncatedStar.lean](TruncatedStar.lean) checks the step **inside each truncated polynomial component**, including the construction of the substitution on the quotient.

Let $K$ be any field, let $m$ be positive and write $x$ for the class of $X$ in $R=K[X]/(X^{2m})$. Choose any unital field endomorphism $\sigma$. Apply $\sigma$ to coefficients and send $x$ to $x/(1+x)$, writing the resulting map as $v\mapsto v^*$. This is well-defined because $1+x$ is a unit and the image of $x$ has $2m$-th power zero. Then
$$
 vv^*=0\quad\Longleftrightarrow\quad x^m\mid v
 \quad\Longleftrightarrow\quad x^m v=0.
$$
The endomorphism need not have order two.

![Over the binary field, a first nonzero term of degree two survives the self-product modulo X to the eighth. A first term of degree four gives a zero product.](star-lean.svg)

**Why half?** For a nonzero element with first term $a x^d$, the first term of its image is $\sigma(a)x^d$. So the product has a surviving first term $a\sigma(a)x^{2d}$ precisely when $2d<2m$.

**How Lean handles zero divisors.** Cancellation by $x$ would be invalid in $R$. Instead carry an extra exponent $e$ through the induction. Whenever
$$
 x^{e+2k}=0,\qquad x^e vv^*=0,
$$
we have $x^{e+k}v=0$. At $k=0$ use the first hypothesis. For a unit $v$ the second already gives $x^e=0$. Otherwise $v=xw$, since a nonzero constant term makes an element invertible. Multiplying the second equation by $1+x$ gives $x^{e+2}ww^*=0$. Now use the induction hypothesis at $(e+2,k-1)$.

Setting $e=0$ and $k=m$ gives the forward implication to annihilation. To see divisibility, lift $v$ to a polynomial $f$. Then $X^{2m}\mid X^m f$ in the polynomial ring, where cancellation is valid. Conversely, if $x^m\mid v$, then $x^m$ divides both factors in $vv^*$ and the product vanishes.

**The half-turn.** In characteristic two, put $z=1+x$. Then $z^*z=1$. For $m=2^a$, the identity $z^m=1+x^m$ gives
$$
 vv^*=0\quad\Longrightarrow\quad z^m v=v.
$$
Thus a cyclic component of length $2m$ is fixed by the half-turn. In length one the product equation forces $v=0$.

Lean checks these claims for the quotient itself. The preceding arithmetic comparison, passage to character components and Fourier inversion on the odd group remain separate steps in the paper proof.

Run `bash verify_star.sh | diff - star-lean.txt` here with the repository's Lean 4.24.0 setup. [The script](verify_star.sh) checks the file. [The recorded output](star-lean.txt) lists nine declarations using only propositional extensionality, classical choice and quotient soundness.

Ian Doxsee used Astra 6.3 extensively in this research. ChatGPT and Codex assisted with the arguments, formalization and checks.
