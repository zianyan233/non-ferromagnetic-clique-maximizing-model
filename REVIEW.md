# Adversarial review

This is an internal proof audit, not external peer review.

1. **Strongest interpretation of the conjecture.** The counterexample
   must satisfy (1.2) on *irregular* source graphs, not just maximize a
   regular-graph normalization. The proof uses the actual minimum degree
   only to select one factor and bounds every other factor below by 1.
   It does not replace the right side of (1.2) by a function of the mean or
   minimum degree. When the reference convention uses normalized vertex
   weights, both sides gain the same factor `3^(-n)`; PSD is unaffected.
2. **Target admissibility.** All entries are finite and nonnegative;
   the definition in §1.4 allows zero weights and disconnected support.
   The quadratic form of the actual matrix at `(0, 1, -1)` is
   `-epsilon`. Neither a forbidden signed edge nor a hidden change of
   vertex fugacities is used. This is not a counterexample to an inequality
   required to hold under every possible reweighting of the same matrix.
3. **Mixed assignments.** A connected graph has an edge across every
   nontrivial cut. Such an edge forces weight zero if its endpoints use
   different target blocks. The argument must therefore decompose the
   source first; it must not drop nonzero assignments that put different
   components in different blocks. The graph product and degree-dependent
   product both factor.
4. **Extremes and empty cases.** A connected noncomplete graph has
   `n >= 3` and `1 <= d <= n-2`. A (K_1), (K_2), or larger complete
   component is handled by equality rather than the gap argument. An
   empty source gives 1 on both sides.
5. **Exponent size and sign.** The exact identity
   `d(n-d-1) = n-2 + (d-1)(n-d-2)` makes the crucial edge gap
   uniform. At `n=3`, `12(n-2)=12 > 10=3n+1`; the margin
   increases thereafter. Because `epsilon < 1`, the larger exponent
   suppresses the correction, rather than amplifying it.
6. **Radical and strictness.** The proof uses a lower bound on the root
   of the reference clique partition function; Jensen's usual upper
   bound would not suffice. The finite estimate uses `2jy <= x <= 1` to absorb the cross term
   in the induction step. The root is uniquely specified by nonnegativity
   and its ordinary integer power. The positive correction from the all-second-spin
   assignment is real even for large cliques; there is no approximation
   that rounds it to zero. Strictness propagates through products because
   each partition function is positive.
7. **Independent arithmetic replay.** The verifier sums all three-spin
   assignments directly, compares against a component/independent-set
   computation, and checks (1.2) after clearing every root by an integer
   power. No floating-point rounding can turn a strict comparison into
   equality. Its finite tests supplement the unbounded proof.
8. **Scope and prior art.** The regular-only Widom–Rowlinson example from
   §1.4 fails on an irregular graph and does not establish this result.
   The neighboring biclique conjecture, the full classifications, and
   vertex-inhomogeneous versions are not answered here. The public-source
   check is not a claim of priority or independent acceptance.
9. **Two-spin control.** For a non-PSD two-spin symmetric nonnegative
   matrix, the trace condition gives one positive eigenvalue and one
   negative eigenvalue. Traces of its third and fourth powers move in
   opposite directions from the powers of the positive eigenvalue.
   This rules out the same phenomenon on two spins by the (C_4) test,
   independently of the component argument.
