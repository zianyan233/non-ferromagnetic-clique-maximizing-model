STATUS: SOLVED

The conjectured converse of Theorem 1.14 in Sah–Sawhney–Stoner–Zhao,
*Inventiones mathematicae* (2020), is false. The explicit three-spin
model in [the paper](paper/main.pdf) is not positive semidefinite and
satisfies (1.2) for **every** finite simple graph, including irregular,
disconnected, and empty graphs.

- Lean 4.37.0-rc2 with pinned Mathlib: build exited 0 under
  `/tmp/math-sprint-lean-build.lock`. No sorries or errors.
- `CliqueCounterexample.counterexample`: `propext`, `Classical.choice`
  (printed as `choice`), `Quot.sound` only.
- Exact verifier: all 1,100 labeled simple graphs on up to five vertices
  plus five eight-vertex stress cases passed.
- Paper PDF: compiled and both pages rendered and inspected.

The equality criterion and the three-spin minimality argument are in the
paper; they are additional results, not part of the Lean claim.
Local research result; not peer-reviewed or submitted. No push or email.
