# A single compatibility bit for singular interval operators

**What is proved.** Fix any distinct odd primes $p,s$ and any cutoff. In the [reflected system](pair_fold.md), hold the first set of unknowns $Y$ fixed. Suppose the upper interval equation is solvable, and each lower equation can be solved together with the upper one. **At most one further binary condition is needed to solve all three together.** We give the exact condition. It applies even when the upper operator has a large kernel.

**What remains open.** For the inverse targets in the [Lucas problem](pair_span.md), we want to rule out *every* choice of $Y$ for $ps\ge21$. The theorem below decides how to combine the lower equations for a given $Y$. It does not prove that all candidates fail.

The [inverse target analysis](pair_transport.md) gives a separate full-rank theorem and a way to read off the smaller-prime target.

The proof uses a symmetry. Rotate the output at one prime by a generator while keeping the output at the other prime fixed. Subtract the two solutions. Every difference obtained this way is available at the first prime alone. Only the constant vectors are fixed by the rotation, so these differences can miss at most one dimension.

## Why the last bit can matter

Take $m=65$ and $a=16$. For a vector $z$ on the unit classes up to sign, write

$$
 R_v(z)=\sum_j z_j[|vj|_{65}>16],\qquad |x|_m=\min(x\bmod m,(-x)\bmod m).
$$

Prescribe zero for the upper rows, those with $v$ a unit. The lower rows have indices $13,26$ and $5,10,15,20,25,30$. The all-zero vector gives both lower outputs zero. The indicator of $\{2,4,6,7,14,16,18,19\}$ gives both lower outputs all ones, still with upper output zero. But the following identity holds column by column.

$$
 R_{13}+R_5=R_4+R_6+R_7+R_{11}+R_{22}+R_{24}.
$$

The right side vanishes, so the first lower coordinates agree. One cannot prescribe zero at level 5 and all ones at level 13. Both targets have even parity.

![Two separately achievable lower targets are incompatible together at cutoff 16](pair_glue.svg)

[Lean certificate](PairSharp.lean) · These are test targets for the operator. They do not purport to arise from a Lucas sequence.

## Exact criterion

Take $m=ps$ and $G_d=(\mathbb Z/d)^\times/\{\pm1\}$. Use the representatives between 1 and $(d-1)/2$. Work over $\mathbb F_2$. For $z$ on $G_m$ put $R_v(z)=\sum_j z_j[|vj|_m>a]$. Denote the three output maps by

$$
 (Az)_v=R_v(z)\quad(v\in G_m),\qquad
 (Pz)_v=R_{sv}(z)\quad(v\in G_p),\qquad
 (Sz)_v=R_{pv}(z)\quad(v\in G_s).
$$

Here $P,S$ denote linear maps. Write $K=\ker A$. Choose any $z_0$ with the desired upper output. Subtract $Pz_0,Sz_0$ from the desired lower outputs to obtain residuals $x,y$. Put

$$
 J_p=P(K),\qquad H_p=P(K\cap\ker S),
 \qquad J_s=S(K),\qquad H_s=S(K\cap\ker P).
$$

**Theorem.** The two codimensions $\dim J_r-\dim H_r$ are equal and belong to $\{0,1\}$. There is a joint solution exactly when

$$
 x\in J_p,\qquad y\in J_s,\qquad
 (x\in H_p\ \Longleftrightarrow\ y\in H_s).
$$

**Proof.** Choose a generator of the cyclic group $G_p$. By the Chinese remainder theorem lift it to $g\in G_m$ whose image in $G_s$ is the identity. Replacing $z_j$ by $z_{g^{-1}j}$ permutes the upper output, cycles the first lower output by a rotation $T$, and fixes the second. In particular it preserves $K$. Subtract the original input. This proves $(T-I)J_p\subseteq H_p$. On the whole space of functions on $G_p$ the kernel of $T-I$ consists of constants. Rank-nullity on $J_p$ gives the bound.

For equality of codimensions observe that $Pw\bmod H_p\mapsto Sw\bmod H_s$ for $w\in K$ defines an isomorphism. Indeed, if $Pw\in H_p$, subtract an element of $K$ with the same first output and second output zero. What remains witnesses $Sw\in H_s$. The converse follows by interchanging the roles. Both projections are onto their respective images.

The residuals must correspond under this isomorphism. Conversely, choose $w\in K$ giving the first residual. If the classes correspond, $y-Sw\in H_s$ can be added without altering the first output. Since a one-dimensional binary space has a unique nonzero vector, class agreement is exactly the displayed test. Changing $z_0$ shifts both classes by corresponding elements. This proves the criterion.

The proof uses only a cyclic lower group and the ability to lift its generator independently. The interval shape is unnecessary. [PairGlue.lean](PairGlue.lean) proves the bound and equivalence for general kernels. [PairInterval.lean](PairInterval.lean) specializes them with the actual unit groups, Chinese remaindering and interval functions. Lean uses all unit labels. Opposite labels give identical columns, so summing their weights gives the folded input, and any folded input lifts by using one representative. Repeated output rows have no effect.

## Which bit is shared?

The preceding criterion uses image membership. Here is an explicit version using weighted sums. These refinements are mathematical arguments with independent numerical checks. Their full derivation has not been formalized.

For $r=p,s$ let $n_r=|G_r|$. Order its coordinates by powers $g_r^i$ of a generator. For $0\le k<2^{v_2(n_r)}$ define the binary functional

$$
 M_{r,k}(x)=\sum_{i=0}^{n_r-1}\binom{i}{k}x(g_r^i)\pmod2.
$$

Choose the **first** $k$ for which this functional is nonzero on $J_r$. If there is none at either one of the two levels, the levels are independent. Otherwise write $f,g$ for the selected functionals. There is one shared bit precisely if $fP=gS$ on $K$. In this case the extra test is $f(x)=g(y)$. Testing equality on $K$ amounts to checking whether the row $fP+gS$ belongs to the row space of $A$.

To see this, identify the lower space with $\mathbb F_2[X]/(X^{n_r}-1)$ in generator order. Rotation is multiplication by $X$ or its inverse. The translation-invariant subspace $J_r$ is an ideal generated by a monic divisor $D$ of $X^{n_r}-1$, by taking its preimage in the polynomial ring. The multiplicity of $X+1$ in the modulus is $e=2^{v_2(n_r)}$. The coefficient of $t^k$ in $x(1+t)$ is $M_{r,k}(x)$ and is well-defined for $k<e$.

If $X+1$ has multiplicity $e$ in $D$, multiplying $J_r$ by $X+1$ leaves it unchanged, since $X+1$ is coprime to the complementary divisor. Otherwise its multiplicity in $D$ is the first $k$ above. On $J_r$ the kernel of this coefficient is exactly $(X+1)J_r$, of codimension one. Thus a nonzero shared quotient must use this coefficient at both primes. Conversely, two nonzero functionals agreeing on $K$ forbid independent changes of their values. The one-bit theorem then proves sufficiency. [Lean's shared_bit lemma](PairAverage.lean) verifies this last sufficiency step.

## Discarding odd-order components

Only the shared condition can be computed this way. **Keep the full upper and separate image tests.** For each group $G$ above let $O$ be its odd-order subgroup and $G_2=G/O$. Replace each of the three interval functions by the parities of its support on the cosets of $O$. Use the corresponding quotient projections for the two lower maps.

The resulting smaller system has exactly the same shared codimension. Here are the details. Sum all the translates of an input by $O_m$ and call the resulting projection $B$. The number of translates is odd, so $B$ fixes the inputs constant on those cosets. It preserves $K$ and acts on each output by averaging over the corresponding odd subgroup. Indeed the two lower projections take $O_m$ onto $O_r$ with odd fiber size, by decomposing a finite abelian group into its odd and power-of-two parts. Restricted to the invariant inputs the interval sums use exactly the coset parities described above.

Each translation acts trivially on $J_r/H_r$, since it preserves both spaces and the quotient has at most two elements. Thus averaging does too. The invariant inputs still attain every class. If an invariant first output lies in $H_p$, average a witness that leaves the second output zero. This shows that the restricted system has the same quotient, with no extra obstruction. [Lean's average_alone lemma](PairAverage.lean) checks the preservation of individual membership under odd sums of rotations.

**Closed test when one prime is 3 modulo 4.** Let $A_2,B_2,C_2$ be the three coset parity functions, respectively for $[j>a]$, $[sj>a]$, $[pj>a]$. If either $p$ or $s$ is $3\pmod4$, there is one shared bit exactly when

$$
 A_2=0,\qquad B_2\ne0,\qquad C_2\ne0.
$$

These are tests of entire functions. For example if both primes are $3\pmod4$, the upper quotient has order two and both lower quotients have order one.

To prove the test, suppose $p\equiv3\pmod4$. The first lower quotient is trivial. Its output is the scalar $B_2$ times the sum of the input weights. On a finite abelian 2-group any binary group-ring element of odd weight is a unit. Raise it to the group order and Frobenius gives the identity. The upper operator is multiplication by $A_2$ after inverting input labels. Thus if $A_2\ne0$ no odd-weight input is in its kernel and the first lower correction is zero. If either lower function vanishes, there is again no coupling. In the remaining case every input is in the upper kernel. An odd-weight input changes the first output, and its projection to the second group still has odd weight, so multiplication by $C_2\ne0$ cannot annihilate it. This forces coupling.

## What rejected the Lucas targets?

The [target audit](pair_singular.py) uses the previous [restored targets and offsets](pair_fold.py) and keeps the same $Y$ throughout. In the separate test the two lower equations may use different $Z$ vectors with the same prescribed upper output. The final test requires a single $Z$. Rows count cutoff and target choices after reflection, including the control $m=15$.

| Upper operator | After (F) | Upper attainable | Both separately | Joint |
|---|---:|---:|---:|---:|
| Invertible | 132 | 132 | 2 | 2 |
| Singular, independent | 6,192 | 23 | 0 | 0 |
| Singular, shared bit | 8 | 2 | 0 | 0 |

The only joint survivors have $m=15,a=5,L\equiv7,8\pmod{15}$, plus the reflected cutoffs. For the tested Lucas targets, **no final rejection required the shared bit**. The example at 65 explains why one cannot infer this for arbitrary right sides. The unresolved mathematical step is to exploit the inverse residues in the targets to force failure of (F), upper solvability, a lower image test or the shared equality. A proof for (F) and separate solvability alone would suffice.

The [operator audit](pair_core_audit.py) checks every one of the 18,505 reflected cutoffs for the 116 prime pairs through product 600, including those rejected before any lower test. The defect is computed directly by rank-nullity as

$$
 \operatorname{rank}(A,P)+\operatorname{rank}(A,S)
 -\operatorname{rank}(A)-\operatorname{rank}(A,P,S),
$$

where commas mean vertically stacked maps. All results agreed with the quotient calculation and first-coefficient test. Of 908 coupled cases, 143 required a coefficient beyond ordinary parity on at least one side. These are operator statistics, independent of the Lucas targets.

## Reproduce

From this directory with the [Lean project](../../lean/) dependencies prepared, run

~~~sh
bash verify_glue.sh | diff - pair-glue-lean.txt
python3 -B pair_singular.py | diff - pair_singular.txt
python3 -B pair_core_audit.py | diff - pair_core_audit.txt
~~~

[Lean axiom report](pair-glue-lean.txt) · [Target counts](pair_singular.txt) · [Operator counts](pair_core_audit.txt). The listed Lean declarations use only standard axioms. The two numerical audits are separate Python calculations. The earlier [scope note](pair-lean.md) explains what remains between the arithmetic of a missing Lucas witness and the linear system.

Research draft for review. Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the mathematics, implementation and exposition. No priority claim is made.
