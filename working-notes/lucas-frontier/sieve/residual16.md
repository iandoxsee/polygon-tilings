# From twenty additional tests to sixteen

**Update.** This is the intermediate reduction. The [new paired proofs](through-thirty.md) leave eight additional tests.

Let $\Theta$ mean that every admissible Lucas sequence has a first prime divisor outside the discriminant of odd valuation at each $n>30$. The [Lean reduction](TwelveIndices.lean) is conditional. Its hypotheses are the universal witness assertions at
$$
 11,22,28,32,36,40,48,49,52,60,98.
$$
There are eleven inputs for twelve positions. The claim at 22 already implies 44 by sampling at stride two.

Starting from [the previous twenty tests](EightIndices.lean), 49 and 98 settle themselves. The other two removals are $121=11\cdot11$ and $242=11\cdot22$. The stride 11 introduces no new prime factor into either base. Hence $\Theta$ is equivalent to the universal squarefree question above 30 together with these tests.

| Prime factors | Remaining tests |
|---|---|
| All in $\{2,3,5,7\}$ | 45, 50, 54, 63, 75, 81, 90, 125, 147, 150 |
| At least one outside that set | 169, 289, 338, 361, 529, 841 |

For a fixed sequence, each squarefree or additional test must hold on every sample whose positive stride is supported on its prime factors.

## Conditional priorities

Proving nine further low positions would settle eleven of the sixteen tests.

| Proposed position | Tests it would settle |
|---|---|
| 15 | 45, 75 |
| 21 | 63, 147 |
| 25, 26, 27 | 125, 338, 81 respectively |
| 17, 19, 23, 29 | 289, 361, 529, 841 respectively |

Even after all those steps the squarefree question would remain, along with **50, 54, 90, 150 and 169**. For example the argument for 25 cannot be applied directly to 50, because 2 does not divide 25. This is a route to try. Each proposed position could still fail for some admissible sequence.

The [Lean output](twelve-indices-lean.txt) can be reproduced using the existing project and running

~~~sh
bash verify_twelve_indices.sh | diff - twelve-indices-lean.txt
~~~

Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with proofs and checks.
