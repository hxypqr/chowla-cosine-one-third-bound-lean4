# Chowla's cosine problem: a lower bound with exponent 1/3

Lean 4 formalization of the minimum estimate in Xiyu Hu's manuscript *A cube-root bound for Chowla's cosine problem*. The proof establishes the exponent $1/3$ and leaves the optimal exponent open.

For every nonempty set $A$ of $N$ distinct positive integers, the project proves

$$
-\min_{x\in\mathbb R/\mathbb Z}\sum_{a\in A}\cos(2\pi ax)
\ge \frac{N^{1/3}}{16}.
$$

The constant is independent of the largest frequency. The proof also supplies a minimizer in $[0,1)$. The assumptions, sum, exponent and exact constant appear directly in [Statements.lean](Chowla/Statements.lean).

## Start here

- [ChowlaOneThird.lean](ChowlaOneThird.lean) is the complete unweighted argument in one file. It imports only Mathlib. Its last two theorems state the result with explicit and existential constants.
- [Chowla.lean](Chowla.lean) imports the modular development, including the weighted and signed-frequency results. Use either this library or the single file in a given Lean environment. They define the same unweighted declarations.
- [PROOF_GUIDE.md](PROOF_GUIDE.md) explains the argument, the conversion to period one and the numeric constants.
- [DIAGONAL.md](DIAGONAL.md) derives the local heat estimate, the sum of squares and the scalar primitive.
- [Audit.lean](Audit.lean) checks statements using only Mathlib notation and audits the axioms of every project declaration.
- [Replay.lean](Replay.lean) replays the declarations with Lean's kernel in a fresh environment initialized with Mathlib. It checks for missing results and changed types.
- [Verification.txt](Verification.txt) records the build, axiom audit, kernel replay and single-file check.

## Verified results

| Lean theorem | Conclusion |
| --- | --- |
| `Chowla.chowla_one_third` | An attained minimum, with depth at least $N^{1/3}/16$ |
| `Chowla.chowla_uniform` | The uniform existential-constant statement, using only standard definitions |
| `Chowla.chowla_circle` | The infimum on the quotient $\mathbb R/\mathbb Z$ |
| `Chowla.shift_bound` | $N\le477(K^2-K)K$ if $K+2C_A$ is nonnegative |
| `Chowla.chowla_integer_min` | The same minimum estimate for integer frequencies with no opposite pair, excluding zero |
| `Chowla.symmetric_exponential_min` | A real-valued character sum for a symmetric nonzero frequency set $S$, with depth at least $(\#S/2)^{1/3}/8$ |
| `Chowla.Weighted.diagonal_integral_of_nonneg` | Time integrability and the two-speed estimate for a nonnegative finite cosine polynomial |
| `Chowla.Weighted.ruzsa_cosine` | Depth at least $N^{1/3}/26$ for every coefficient in $[0.99,1.01]$ |
| `Chowla.Sharp.ruzsa_four_percent` | Depth at least $N^{1/3}/105$ for every coefficient in $[0.96,1.04]$ |
| `Chowla.Sharp.ruzsa_moments` | Depth at least $S_3^{1/3}/100$ for nonnegative weights with $624S_2S_4\le625S_3^2$, where $S_j=\sum d_a^j$ |

The project uses the direct constant-cutoff proof. It also treats signed coefficient errors by a two-speed Bellman function. The moving-cutoff argument for the stronger negative-part integral, the stochastic estimates and the sharp integral corollaries are outside its scope.

## Reproduce

The toolchain is Lean 4.32.1 with Mathlib v4.32.1 pinned by the Lake manifest. With Elan installed, run these commands from the extracted directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
lake env lean ChowlaOneThird.lean
```

The first command retrieves precompiled dependencies on a fresh installation. The source archive omits all package caches and generated object files.

On Windows, the equivalent PowerShell command is

```powershell
.\Verify.ps1 -FetchCache
```

Use `.\Verify.ps1` when the dependencies are already available. To check just the unweighted proof in an existing Mathlib v4.32.1 project, copy the single Lean file there and run `lake env lean ChowlaOneThird.lean`. Python is optional. Running `python MakeStandalone.py` regenerates the single file from the source dependency graph.

The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The verification scripts fail on an unexpected axiom or a missing endpoint. The audit covers generated declarations as well as named results.

## Attribution

The mathematical source is Xiyu Hu's manuscript. The Lean implementation, the local differential proof of the two-time estimate and these explanatory notes were prepared with AI assistance. The machine checks certify the formal statements and their dependencies.
