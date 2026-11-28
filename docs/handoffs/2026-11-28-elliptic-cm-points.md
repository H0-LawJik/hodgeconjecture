# Handoff 2026-11-28: `elliptic-cm-points`

- Checked: `HodgeLadder/Tests/EllipticCurveCMPoints.lean`, imported from `HodgeLadder.lean`, five declarations in the ledger, standard axioms only. Sub-rung U7 of `docs/sketches/elliptic-curve-uniformization.md`.
- `affinePoint_comp_ellipticI`: `affinePoint p ≫ ellipticI = affinePoint (−x, iy)`, by `chartComplexPoint_comp_diagHom_eq` in chart 2 (`iScalars 2 = 1`, scalars (−1, i) on (x, y)); `affineI_mem` is the membership proof.
- `ellipticCurveInfinity_comp_ellipticI`: O ≫ ellipticI = O. If the image lay in the chart z ≠ 0, three more applications of `ellipticI` and `ellipticI_pow_four` would put O in the chart; the complement of the chart is {O} (`compl_ellipticAffineOpen`).
- `continuousMap_ellipticI_apply` holds by `rfl`.
- Added sign test `affinePoint_comp_ellipticI_ne`: at y ≠ 0 the image differs from any affine point with second coordinate −iy (the [i]³ value), through `isOpenEmbedding_affinePoint.injective`. The sign agrees with conventions row "Complex multiplication on E".
- Proofs copied from the red team's closed scratch with the namespace renamed to `HodgeLadder.Tests`; no general lemma, so no gaps row.
- Timing: the module elaborates in about 9 s wall, imports included.
- Next: `elliptic-uniformization-map` once `elliptic-lattice-scaled` is checked; the rung `elliptic-curve-uniformization` uses these lemmas for its CM conjunct.
