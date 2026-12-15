# A clique-maximizing model with a negative eigenvalue

**Answer to the conjecture after Theorem 1.14 of Sah–Sawhney–Stoner–Zhao,
*Inventiones mathematicae* (2020): no.** A single loop of weight (1)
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
| [Lean](lean/CliqueCounterexample.lean) · [build log](lean/build.log) | End-to-end counterexample for arbitrary finite simple graphs; standard axioms only |
| [Verifier](verification/verify.py) · [exact log](verification/verify.log) | Exhaustive small-graph replay and stress cases |
| [Status](STATUS.md) | Current verification boundary |

## Reproduce

Run the integer-only replay with `python3 verification/verify.py`.
Run `./lean/with-lock.py` to build and audit the Lean theorem; the project
pins Lean and Mathlib, and the script serializes builds with the sprint
lock. For a fresh checkout, run `lake exe cache get` in `lean/` to
download the Mathlib object cache (use the same lock when sharing this
machine with other builds). To regenerate the PDF, run `pdflatex main.tex`
twice in `paper/`.

The Lean entry point is `CliqueCounterexample.counterexample`. It proves the
full clique inequality and the negative quadratic form; the paper's
additional equality and spin-minimality statements are not formalized.
Lake emits only module-system compatibility notices; direct Lean checking
uses `warningAsError` and exits successfully. The package can be rechecked
with `python3 verification/check_package.py`.

The finite replay supplements the proof, not the other way round. This
is a local research artifact, not a claim of peer review or publication.
