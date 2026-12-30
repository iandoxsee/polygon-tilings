# Two threshold counts force a larger power of two

[Lean source](ThirdStep.lean) and [axiom checks](third-step.txt). Run `bash verify_third_step.sh` with the repository's Lean project.

## Lower list

Suppose $q,T,m,w$ are natural numbers with $4\mid m$, $m\ge4$ and $q+1=3mw$. For odd $0<i<2m$, count $i$ as active when
$$
  \left\lfloor\frac{qi}{2m}\right\rfloor\not\equiv1\pmod 3.
$$
The theorem `active` shows this happens precisely when $w$ is even or $i>m$. The full count is even by pairing indices about $m$ when $w$ is even, or about $3m/2$ when $w$ is odd.

Assume $T/q>1-1/m$. Form two counts.

* `seen` counts active indices with $i/(2m)<T/q$.
* `triples` counts odd $i$ with $3i<2m$, $3i$ active, and $3i/(2m)<T/q$.

If the first count is even and the second odd, `step` proves
$$
 T/q>1-1/(2m),\qquad 2\mid w.
$$
Only the final active index $2m-1$ could have been omitted. An even first count rules that out, including a tie under the strict convention. If $w$ were odd, the second count would now contain exactly the odd $i$ with $m<3i<2m$. They come in pairs $i,m-i$ since $m/2$ is even.

For example, at $q=23,m=8,w=1$, the first list of active indices is $9,11,13,15$. Its even count above the starting cutoff forces all four to be seen. The second list then contains $i=3,5$, contradicting odd parity.

The theorem `no_survivor` starts with $12\mid q+1$ and $T/q>3/4$. If the two parity requirements hold at every $m=4\cdot2^k$ with $3m\mid q+1$, the step gives arbitrarily large divisors of $q+1$. This is a contradiction.

## Upper list

Here $q+1=6mw$. An odd $i<2m$ is active if the floor residue modulo six is zero or five. The theorem `upper_floor` proves
$$
 \left\lfloor\frac{qi}{2m}\right\rfloor=3wi-1.
$$
If $w$ is odd every residue is two, so `upperTriples` cannot have odd cardinality. Thus $w$ is even and all indices are active. The first count `upperSeen` now coincides with the lower list's first count with quotient $2w$. The theorem `upper_step` uses that identity to deduce the stronger cutoff. Starting from $24\mid q+1$ and $T/q>3/4$, `upper_no_survivor` gives the contradiction assuming the two parity requirements at each $m=4\cdot 2^k$ with $6m\mid q+1$.

The formal proof uses integer cross products throughout. Deriving the starting conditions and both parity requirements from a sign system or a Lucas term is a separate task.

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, testing and formalization.
