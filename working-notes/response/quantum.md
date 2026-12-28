# Measuring an orientation preference in a quantum dimer state

[Classical model and definitions](README.md) · [Recurrence and strip calculation](response.pdf) · [Exact small-board checks](quantum.py)

**[Extension to spatially varying fields](patterns.md)** · The total count can lose all first-order sensitivity when the preference reverses across the board. The [new draft](fields.pdf) gives a criterion using elementary flips and a variational upper bound for the excitation gap.

Suppose an experiment prepares a state with a slightly unknown preference for vertical dimers. How much information about the preference can we get by counting just the vertical dimers? For the ideal state below, that count retains **all** the information available for estimating the preference locally, even compared with general quantum measurements on the state.

![Two flippable configurations have amplitudes in the ratio one to x and probabilities in the ratio one to x squared](flip.svg)

## A model with an explicit ground state

On a tileable rectangle give each domino tiling $T$ its own orthonormal basis state. Put $h=\log x$, let $V(T)$ count the vertical dimers and set

$$
\lvert\Phi(h)\rangle=\sum_T e^{hV(T)/2}\lvert T\rangle,\qquad
\lvert\psi(h)\rangle=\frac{\lvert\Phi(h)\rangle}{\sqrt{Z_l(e^h)}}.
$$

These are real, positive amplitudes. Squaring them in the normalized state recovers precisely the classical dimer probabilities. One can realize the state with a sum of local positive operators. On each two-by-two square with fixed exterior, order its two possible internal tilings as horizontal and vertical. Use the projector

$$
 \frac{1}{1+x^2}\begin{pmatrix}x^2&-x\\-x&1\end{pmatrix}
$$

on this pair and zero when the square is not internally tiled. Flipping horizontal to vertical increases the count by two, giving amplitude ratio $x$. The matrix kills the vector $(1,x)$, so every term annihilates the state. The sum is positive semidefinite, proving that this is a ground state. This is a weighted Rokhsar–Kivelson construction. We need no assumption on the gap or on uniqueness.

## What the measurement tells us

At two fields the overlap is exactly

$$
 \langle\psi(h)\mid\psi(h')\rangle=
 \frac{Z_l(e^{(h+h')/2})}{\sqrt{Z_l(e^h)Z_l(e^{h'})}}.
$$

Write $\widehat V$ for the diagonal count operator. Differentiating the normalized state gives $\partial_h\psi=(\widehat V-\mathbb E[V])\psi/2$, orthogonal to $\psi$. Thus the pure-state quantum Fisher information for the parameter $h$ is

$$
 F_Q=4\left(\langle\partial_h\psi\mid\partial_h\psi\rangle-
 |\langle\psi\mid\partial_h\psi\rangle|^2\right)=\operatorname{Var}(V).
$$

In the convention where the absolute overlap equals $1-\chi_F(\delta h)^2/2+O((\delta h)^3)$, the fidelity susceptibility is $F_Q/4$. Now measure only the total count. If $a_v$ tilings have count $v$, its probability is $a_v e^{hv}/Z_l(e^h)$. The logarithmic derivative of this probability is $v-\mathbb E[V]$. Its mean square, the classical Fisher information of the count measurement, equals $F_Q$. The locations of the dimers supply no further information about this single parameter.

For example, at equal weights the $13\times20$ board has $F_Q$ about 40.4653 per preparation. For independent identical preparations, the usual local unbiased estimation bound on the standard deviation is $1/\sqrt{mF_Q}$ for $m$ copies. With 100 copies this is about 0.0157 in $h$. The bound need not be attained by an estimator at finite sample size.

## Which result comes from the recurrence?

The information identity is standard for positive square-root probability amplitudes. It turns [the free-strip calculation, §6](response.pdf) into a prediction of the field giving maximum information per column in this model. No Lucas assumption enters that calculation.

The arithmetic theorem has a different role. The squared norm of the $r$th field derivative of the **unnormalized** state equals $4^{-r} M_{2r,l}(e^h)$. Hence at $h=0$ our proposed all-width argument gives the exact generating denominator $Q_{k,1}^{2r+1}$ for these norms as length varies. We extend their values by zero on untileable rectangles. At width 13 the first derivative gives order 336. This says nothing about the minimum recurrence of a normalized state or its Fisher information.

The model prescribes how the amplitudes vary with the field. Unknown phases, interactions changing the amplitudes, imperfect state preparation or a different physical parameter can change the measurement conclusion. No claim about laboratory feasibility, excitation energies or quantum advantage is intended.

Run **python3 quantum.py** for [the output](quantum.txt). It enumerates tilings, checks the local null vector on each flip pair, and compares the pure-state information to the count information using rational arithmetic at $x=3/2$. Only the printed information is rounded.

For context see [Rokhsar and Kivelson on quantum dimers](https://doi.org/10.1103/PhysRevLett.61.2376) and [Braunstein and Caves on statistical distance and quantum information](https://doi.org/10.1103/PhysRevLett.72.3439). This is an application of established constructions. The project used Astra 6.3 extensively, with ChatGPT and Codex assistance on the mathematics, writing and code.
