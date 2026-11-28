# Handoff 2026-11-28: `elliptic-omega`

- Checked: `HodgeLadder/Tests/EllipticOmega.lean` (the ledger module) and the general leaf `HodgeLadder/General/ContMDiffInv.lean` (layer 0, gaps row), rung `elliptic-omega`, issue #301, sub-rung S5 of `elliptic-curve-holomorphic-form`; 53 ledger declarations, standard axioms only.
- Statement: `ellipticOmega`, a section over ⊤ of upstream's `holomorphicDeRhamSheaf ellipticCurve (dim ellipticCurve.left) 1`; `ellipticOmega_res` (on V₁ it is `toSheafify` of the class of w dx = y⁻¹ dx); `ellipticOmega_eq_of_res` (uniqueness from the three restrictions); `germ_ellipticOmega_ne_zero` on V₁ and `ellipticOmega_ne_zero`.
- Route: Kähler identities w dx = 2a dy and w dx = −2b du in any commutative ℂ-algebra (`linear_combination` over the module), carried to `HolomorphicForm` by `formRestriction_mk` and `exteriorPower.oneEquiv`; compatibility by naturality of `toSheafify`; Mathlib's `existsUnique_gluing'` over the cover V₁, V₂, V₃.
- Nonvanishing: the stalk map of `toSheafify` is an isomorphism; a vanishing chart evaluation of w dx makes x ∘ e⁻¹ constant on a ball, giving three points of E(ℂ) with one value of x, against the fibre lemmas.
- Tests: +2(1 + 2uw)⁻¹ du and (3x² − 1)⁻¹ dy disagree with y⁻¹ dx on every nonempty open of the overlaps, both nonempty ((2, √6) and [i : 1 − i : 1]).
- Signs: the constants 2 and −2 came out as the sketch states; ω = 2 · (dx/2y), Φ^*ω = 2 dz (conventions row "Holomorphic form on E").
- Red team: `docs/sketches/elliptic-omega.redteam.md`, pass with changes; required changes 1 and 2 applied, advisories A (elliptic-prefixed helper names) and C (uniqueness lemma) taken, B (germs off V₁ by density) left out.
- Failed attempts: mixing the `EllipticHolomorphic` and `OpenHolomorphicFunctions` spellings in one expression fails instance search; the file fixes one spelling (`EllipticHol`) and reads values through `ellipticToEH`.
- Timing: the Tests file elaborates in about 10 s.
- Next: S3 `curve-one-form-class` and S2a, then S6 closes F¹H¹_dR(E) ≠ ⊥ from `ellipticOmega_ne_zero` (red team finding 9).
