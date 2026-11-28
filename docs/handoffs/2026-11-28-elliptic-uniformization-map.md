# Handoff 2026-11-28: `elliptic-uniformization-map`

- Checked: `HodgeLadder/Tests/EllipticUniformizationMap.lean` (namespace `HodgeLadder.Tests`), imported from `HodgeLadder.lean`, 10 declarations in the ledger, standard axioms only. Sub-rung U5 of `docs/sketches/elliptic-curve-uniformization.md`.
- Coordinates: `affineCoord_mem` puts (℘ z, ℘′ z / 2) on y² = x³ − x for every z (off Λ by `ellipticPeriods_curve`, on Λ both junk values are 0); `infinityCoord_mem` puts (℘ z / (℘′ z / 2), 1 / (℘′ z / 2)) on w = u³ − uw² for every z (junk (0, 0) where ℘′ z = 0).
- Map: `uniformizationFun` is O on Λ and `affinePoint` of the affine coordinate off Λ; `_of_mem`, `_of_not_mem` give the branches; `uniformizationFun_eq_infinityPoint` gives the infinity-chart form on Λ ∪ {℘′ ≠ 0}; `uniformizationFun_add_mem` is Λ-periodicity from Mathlib's `weierstrassP_add_coe`, `derivWeierstrassP_add_coe`; `uniformizationQuot` descends it by `Quotient.lift`, and `uniformizationQuot_mk` is `rfl`.
- Junk test: `uniformizationFun_half_ne_infinityPoint` at c/2, where ℘′ = 0 (proved inline from oddness and periodicity, so the module needs no import of `weierstrass-two-to-one`) and the infinity-chart form collapses to O. The test sits in this module; `elliptic-curve-uniformization` cites it from here.
- Proofs copied from the red team's closed scratch, renamed from `HodgeLadder.Scratch`; no general lemma, so no gaps row. Conventions row "Uniformization Φ of E" was already on main.
- Next: `elliptic-uniformization-bijective` and `elliptic-uniformization-continuous` are ready once this merges.
