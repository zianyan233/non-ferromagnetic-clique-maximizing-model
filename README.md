# A clique-maximizing model with a negative eigenvalue

**Answer to the conjecture after Theorem 1.14 of Sah–Sawhney–Stoner–Zhao,
*Inventiones mathematicae* (2020): no.** A single loop of weight 1
and a separate two-spin block with matrix
`[[epsilon, epsilon], [epsilon, 0]]`, where `epsilon = 2^(-24)`,
give a symmetric nonnegative model that is not positive semidefinite,
but satisfies the published clique bound for every finite simple graph.

For a connected nonclique, the weak block contributes at most
`2^n * epsilon^m`. The smallest reference clique has at least
`(n-2)/2` fewer edges, so even its single root factor absorbs that
correction. The paper also proves equality exactly for disjoint unions
of cliques.

| Artifact | Contents |
| --- | --- |
| [Target](TARGET.md) | Verbatim conjecture, exact citation and overlap audit |
| [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) | Full proof, including the equality criterion |
| [Review](REVIEW.md) | Adversarial audit of scope and inequalities |
| [Lean](lean/) · [Axiom queries](lean/CliqueCounterexample.lean) | End-to-end counterexample for arbitrary finite simple graphs |
| [Verifier](verification/verify.py) · [exact log](verification/verify.log) | Exhaustive small-graph replay and stress cases |
| [Status](STATUS.md) | Current verification boundary |

## Reproduce

Run the integer-only replay with `python3 verification/verify.py`.
From the `lean/` directory with Lean 4.33.1, run `lake exe cache get` and then `bash verify.sh`. The terminal axiom query is `CliqueCounterexample.counterexample`. To regenerate the PDF, run `pdflatex main.tex` twice in `paper/`.

The Lean statement covers the clique inequality and the negative quadratic form. Equality and minimal spin count are separate paper arguments. The numerical checks do not replace the proof on graphs of arbitrary order. This is an AI-assisted preprint, not a claim of external peer review or priority.
