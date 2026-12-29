# Primitive prime factors of odd multiplicity

Ian Doxsee · Review package · Extensive use of Astra 6.3, with ChatGPT and Codex assistance in the mathematics, writing, checks and formalization. Independent expert review is pending.

**[Paper](../unrestricted.pdf) · [Download the standalone Lean project and paper](https://github.com/iandoxsee/polygon-tilings/raw/refs/heads/main/working-notes/fibonacci/release/lucas-odd-multiplicity.zip) · [Read the independent statement](Check.lean) · [Review questions](REVIEW.md) · [LaTeX source archive](arxiv-source.zip)**

The standalone archive contains the files named below. Its SHA-256 is `ce9b15bf5b70f6aff156ac6d8387791af1fdbcaef3e8763c81b8b6c4a33b5af2`. The separate LaTeX archive contains main.tex only and has been compiled after extraction. No submission has been made.

For coprime odd integers $P,Q$ with $P^2>4Q$, start with $U_0=0$, $U_1=1$ and put $U_{n+2}=P U_{n+1}-Q U_n$. At every $n$ from 13 onward a prime first appears, avoids the discriminant and divides the term to an odd power. Either sign of $P$ is allowed. Fibonacci shows sharpness at $F_{12}=144$, followed by $F_{13}=233$.

A new prime with odd exponent cannot be cancelled by multiplying by earlier terms. For Fibonacci the square products of distinct positive-index terms come from precisely the 16 unions of the blocks $\{1\}$, $\{2\}$, $\{3,6\}$, $\{12\}$, counting the empty set.

## What to inspect

* Read Check.lean first. It introduces a separate recurrence, states first appearance using every earlier positive index and derives that result from the stronger rank theorem. This is a check on definitions, not a second proof.
* See FirstPrimes/Unrestricted.lean for primitive_odd, fibonacci and the final assembly. The 104 modules under FirstPrimes are the transitive project imports of that file, taken from [this snapshot](https://github.com/iandoxsee/polygon-tilings/tree/7f0f408f3536e7f03b5b915bd03cacd97ca7a8fe/working-notes/lean). The umbrella imports only the final module.
* Read paper.pdf for the mathematical proof. Its reciprocity step uses Hilbert symbols. The Lean proof uses integral matrices. The [guide](https://github.com/iandoxsee/polygon-tilings/blob/main/working-notes/lean/proof.md) describes the formal route. Compile main.tex twice with pdfLaTeX to regenerate the paper.
* This package does not include the complex-root extensions. See REVIEW.md for literature and open review questions.

## Reproduce

Extract the source archive, enter the directory containing lakefile.toml and use a POSIX shell with Git and elan. The first use requires network access to fetch the pinned toolchain and packages. Leave the manifest in place.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
sh verify.sh
~~~

The script runs the following checks and compares the printed axioms against check.log.

~~~sh
lake build
lake env lean Check.lean
lake env lean --run Replay.lean
~~~

The reference build used Lean 4.24.0 and a clean project build directory with cached dependencies at the nine pinned revisions. It completed 3,138 jobs. Each of four checked declarations used only propext, Classical.choice and Quot.sound. Replay.lean asked Lean's kernel to replay 2,385 declarations in 105 project modules including the umbrella, excluding 18 compiler-generated unsafe recursion helpers and reusing two theorems with matching names and types already present in the dependencies. It checks inclusion of FirstPrimes.Unrestricted.target. The external reader statement is checked separately. See check.log and replay.log. This is a replay over imported dependencies, using the Lean kernel. It does not independently recheck all of Mathlib or certify the prose.
