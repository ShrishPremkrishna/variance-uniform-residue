# How much variance is left when a sum is uniform modulo one?

Shrish Premkrishna · December 22, 2026

[Paper (PDF)](paper/variance.pdf) · [LaTeX source](paper/variance.tex) · [Lean proof](lean/README.md)

Add n independent random variables with values in [0, 1]. Call the sum S and its fractional part R.

**Theorem 1.** If R is uniform on [0, 1), then the conditional variance of S given R is on average at most (n − 1)/4. If the variables
are multiples of 1/r and R is uniform on {0, 1/r, …, (r−1)/r}, the bound is (n − 1 + 1/r)/4.

Nothing else is assumed. The theorem also gives an explicit deficit, and equality holds only for n − 1 fair bits and one further variable
that is uniform modulo 1 with mean 1/2.

For symmetric variables on the interval the bound follows from a lemma of Ordentlich (1999), who also proposed the reflection step we use. The
question is motivated by a conjecture of Shamai on the entropy of such sums, and the paper proves nothing about entropy.

The case r = 3 was essentially contained in a
[manuscript by LUOLINGc325](https://github.com/LUOLINGc325/EDGE-Public/tree/38c36d3ee07e65cda14f6e22a96a66130f41efa5/papers/quaternary-sum-entropy)
first posted on November 25, 2026, which we found after the first version was public. The paper says in detail what was known before.

## The Lean proof

Lean checks Theorem 1 in full, as `ResidueVariance.grid_theorem` and `ResidueVariance.interval_theorem`. It uses the three standard axioms and
assumes no result from the literature.

With [Elan](https://github.com/leanprover/elan) installed, this rebuilds the proof and compares its statements and axioms with the
recorded ones:

```sh
cd lean && lake exe cache get && lake build && lake env lean ResidueVariance/Audit.lean | diff - audit.txt && echo VERIFIED
```

The last line it prints should be `VERIFIED`. The first step downloads a prebuilt Mathlib, several GB.

## Provenance and licences

AI systems (OpenAI Codex and Anthropic Claude) found the proof, wrote the Lean formalization, searched the literature and wrote the
paper. No person has checked the argument. The literature search found no earlier proof beyond the cases
named above but was not exhaustive.

`make pdf` rebuilds the paper. Licences: [CC BY 4.0](paper/LICENSE) for the paper, [MIT](lean/LICENSE) for the Lean code.
