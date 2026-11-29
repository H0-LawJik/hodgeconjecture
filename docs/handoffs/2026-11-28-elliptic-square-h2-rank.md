# Handoff 2026-11-28: `elliptic-square-h2-rank`

- Checked: `HodgeLadder/Tests/EllipticSquareH2Rank.lean`, imported from `HodgeLadder.lean`, 4 declarations in the ledger, standard axioms only. The brief named `HodgeLadder/Elliptic/Square/H2/Rank.lean`; the module sits beside `HodgeLadder.Tests.EllipticSquareCohomology`, and the ledger records that module.
- `finrank_deRham_two_ellipticSquare : Module.finrank ℂ H_dR^2(ellipticSquare) = 6` from `finrank_deRham_eq_finrank_rat` and `finrank_ellipticSquareH2` (4.choose 2 through Ψ and the chart `ellipticSquareTorusHomeo`).
- `linearIndependent_ellipticSquareH2`: the six cups are independent (Ψ⁻¹ of the negated torus cups); with `span_ellipticSquareH2`, `ellipticSquareH2Basis`. No sign enters.
- Kernel and elaboration: about 45 s for the file.
- Red team: `docs/sketches/elliptic-square-h2-rank.redteam.md`, pass with changes; changes 1 and 2 applied (`winding-class-pullback` in `depends_on`, timing and red-team pointer in the ledger note, roadmap dependencies and pointers). No issue was posted for this rung (O2).
- Next: `weil-elliptic-square-nonzero` through `finrank_weilSpace_of_sq` at d = 1, which now has its rank hypotheses on E × E.
