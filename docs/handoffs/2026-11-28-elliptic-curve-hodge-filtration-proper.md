# Handoff 2026-11-28: `elliptic-curve-hodge-filtration-proper`

- Checked: `HodgeLadder/Tests/EllipticHodgeFiltrationProper.lean`, imported from `HodgeLadder.lean`, standard axioms only; three ledger declarations.
- `ellipticCurve_hodgeFiltration_one_ne_top : F^1 H_dR^1(ellipticCurve) ≠ ⊤`, the ledger title, by `hodgeFiltration_one_one_ne_top_of_cup` with `dim_ellipticCurve`.
- Input `ellipticCurve_deRhamCup_angle_ne_zero`: deRhamCup (ι x₁) (ι x₂) 2 ≠ 0 for the angle classes of the torus data, from `Cup.cup_sheafWinding_ne_zero`, `fieldToDeRhamCohomology_cup` (exact) and `fieldToDeRhamCohomology_rat_injective`. The nonzero sheaf cup is derived inline, so the file does not depend on `cup-odd-degree-test`.
- Two-sided form `ellipticCurve_hodgeFiltration_one_proper`: F¹ ≠ ⊥ ∧ F¹ ≠ ⊤ on H¹ of E, with D5. This closes on E the filtration-degeneracy guard recorded for T1 (`weil-elliptic-square` note updated).
- The proof is the red team's scratch closure (finding 6 of `docs/sketches/elliptic-curve-torus-data.redteam.md`); it elaborated on the first attempt, about 11 s for the file.
- No sign: nonvanishing hypotheses and a properness conclusion.
- Left as is: the "Scope" paragraph of `HodgeLadder/Tests/EllipticHodgeFiltration.lean` still calls this rung open; that file belongs to rung `elliptic-curve-holomorphic-form`.
- Next: a guard at the level of the reduction's conclusion, F^1 H_dR^2(ellipticSquare) ≠ ⊤, has no rung yet; the dimension count finrank F^1 H_dR^1(E) = 1 waits on `elliptic-curve-cohomology`.
