# Verification scope

The conjectured converse of Theorem 1.14 in Sah–Sawhney–Stoner–Zhao,
*Inventiones mathematicae* (2020), is false. The explicit three-spin
model in [the paper](paper/main.pdf) is not positive semidefinite and
satisfies (1.2) for **every** finite simple graph, including irregular,
disconnected, and empty graphs.

- The Lean 4.33.1 source targets `CliqueCounterexample.counterexample`: nonnegativity, symmetry, the degree-dependent upper bound on every finite simple graph, and a negative quadratic form.
- Exact verifier: 1,100 labeled simple graphs of order 0 through 5 and five further eight-vertex examples. All comparisons use integers or rational arithmetic.
- Equality precisely on disjoint unions of cliques and the impossibility for fewer spins with unit weights are in the paper only.

No conclusion about the stronger variable-fugacity version, the biclique conjecture or the full classification is asserted.

The source contains 3 axiom queries. Run `bash lean/verify.sh` once the pinned cache is installed. The output distinguishes dependencies on standard axioms from any other assumptions.

The source modules in dependency order are [SpinRoot](lean/SpinRoot.lean), [SpinScale](lean/SpinScale.lean), [SpinModel](lean/SpinModel.lean), [SpinConnected](lean/SpinConnected.lean), [SpinComponents](lean/SpinComponents.lean), then [CliqueCounterexample](lean/CliqueCounterexample.lean) for the axiom queries.

[Verification log](lean/build.log): all 3 axiom queries report only standard axioms. The release checksums cover every file except [the checksum list](SHA256SUMS) itself.
