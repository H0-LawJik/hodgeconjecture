# Handoff 2026-11-28: `elliptic-uniformization-bijective`

- Checked: `HodgeLadder/Tests/EllipticUniformizationBijective.lean` (namespace `HodgeLadder.Tests`), imported from `HodgeLadder.lean`, 2 declarations in the ledger, standard axioms only. Sub-rung U6 of `docs/sketches/elliptic-curve-uniformization.md` (steps 4 and 5).
- `uniformizationQuot_injective`: O lies off the chart z ≠ 0 and every affine point lies in it, which separates Λ from its complement; off Λ, `isOpenEmbedding_affinePoint.injective` and `weierstrassP_derivWeierstrassP_eq_iff` (the factor 1/2 cancels by `linear_combination`) give z − w ∈ Λ.
- `uniformizationQuot_surjective`: `compl_ellipticAffineOpen` sends the point off the chart to Φ̄ 0; an affine point (x, y) takes z ∉ Λ with ℘ z = x from `weierstrassP_surjOn`, then ℘′ z / 2 = ±y from the curve equation, with −z for the sign −y.
- Proofs copied from the red team's closed scratch, renamed from `HodgeLadder.Scratch`; no general lemma, so no gaps row. No sign enters.
- Next: `elliptic-uniformization-continuous`, then `elliptic-curve-uniformization` assembles the homeomorphism by `Continuous.homeoOfEquivCompactToT2`.
