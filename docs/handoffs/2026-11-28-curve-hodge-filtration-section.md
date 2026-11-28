# 2026-11-28 curve-hodge-filtration-section

- Rung `curve-hodge-filtration-section` (S6 of `elliptic-curve-holomorphic-form`, issue #314): checked in `HodgeLadder.Hodge.CurveHodgeFiltration` (layer 18).
- `curveHodgeFiltrationOneAddEquiv X hX : Γ(X(ℂ), Ω¹) ≃+ F^1 H_dR^1(X)` for X smooth integral with compact complex points and `hX : dim X.left = 1`: `curveOneFormAddEquiv` (S3) followed by `filteredOneOneEquivHodgeFiltrationComplexSubmodule`, whose hypothesis is `deRhamToHolomorphicFunctionCohomology_zero_surjective`.
- `curveHodgeFiltrationOneAddEquiv_apply` by `rfl`: the value in H_dR^1 is upstream's `filteredToDeRhamCohomology X 1 1` applied to `curveOneFormClass X hX s`.
- The ledger title is `hodgeFiltration_one_one_ne_bot_of_section`: a nonzero global holomorphic one-form gives F^1 H_dR^1(X) ≠ ⊥.
- Text: the red team's follow-up for S6 in `docs/sketches/curve-one-form-class.redteam.md`, used unchanged apart from docstrings. Elaboration about 5 s; no release, no new conventions row (row "Curve one-form class" covers it).
- No test in this module: the hypotheses need a compact curve with a nonzero form, which D5 supplies on E.
- Next: D5 `elliptic-curve-holomorphic-form`, text in the same follow-up section.
