# Handoff 2026-11-28: `cup-positive-degree-test`

- Checked: `HodgeLadder/Tests/CupPositiveDegreeP1p1.lean` (module `HodgeLadder.Tests.CupPositiveDegreeP1p1`), imported from `HodgeLadder.lean`, standard axioms only. Issue #334.
- Statement as posted in the ledger note: `p1p1Pullbacks_cup_ne_zero`, `cup (pr₁^*[∞]) (pr₂^*[∞]) (2 * (1 + 1)) ≠ 0` on `p1p1`, with `pullbackCoh` in degree `2 * 1` of upstream's `cycleComponentSheafClass projectiveLine infty coheight_infty'`.
- Proof: two rewrites, `pullbackCoh_prodFst_infty` and `pullbackCoh_prodSnd_infty` (rung `fibre-class-pullback-p1p1`, exact, sign +), then `p1p1Fibres_cup_ne_zero` (rung `p1p1-point-class-nonzero`). The factor order matches, first factor {∞} × ℙ¹; no commutativity lemma is used.
- Source: the file text of change 5 in `docs/sketches/fibre-class-pullback-p1p1.redteam.md`, unchanged apart from the module docstring and a longer theorem docstring. The module builds in 4.6 s.
- Limit: the test is a nonvanishing statement, so it is blind to the sign of the product (−[pt] is also nonzero); the sign is fixed by `cycle-class-multiplicative` and the identities of `fibre-class-pullback-p1p1`.
- Rows: ledger (checked, declaration, contributor, note), roadmap row, conventions row "Point ∞ of ℙ¹ and the fibres of ℙ¹ × ℙ¹" (consumer cell marks this rung checked).
- Next: optional test `p1p1-fibre-classes-independent` (O3 of the same verdict), which needs H⁴(ℙ¹; ℚ) = 0.
