# When a full interval loses parity

The [three-block lemma](levels-lean.md#removing-multiples-of-three) extends to every sieving modulus $A>1$. The extension gives a reason to change methods when several primes appear together.

Take an even integer-valued function $f$ of positive period $M$, with $(A,M)=1$ and $2b=Mr$. Then
$$
 2\sum_{1\le i\le Ab,\ (i,A)=1} f(i)
    =\varphi(A) r\sum_{i=0}^{M-1} f(i).
$$
Reflect the interval about $Ab$. The complete sum over $0\le i<2Ab$ is twice the displayed half sum since $0,Ab$ are nonunits and $2Ab$ is a multiple of $M$. In each unit residue class modulo $A$ the progression has $2b$ terms. Its step $A$ permutes residues modulo $M$, so each class yields $r$ copies of the period weight.

At $A=3$, the half sum has odd parity whenever $r$ and the period weight are odd. At $A=15$, the same expression always carries a factor of four. More generally **every** such half sum is even if $4\mid\varphi(A)$. This happens whenever $A$ has two coprime divisors greater than two. The argument is specific to the indicated interval, coprime period, and reflection symmetry. It does not obstruct other masks or a combination of other divisor levels.

[Lean proof](UnitBlocks.lean) and [axiom output](unit-blocks.txt). Use `bash verify_unit_blocks.sh` to replay. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with mathematics, testing and formalization.
