# 2026-11-28 elliptic-curve-holomorphic-form

- Rung `elliptic-curve-holomorphic-form` (D5 of the T1 plan, issue #283): checked in `HodgeLadder.Tests.EllipticHodgeFiltration`.
- `ellipticOmegaClass_ne_zero`: the class `filteredToDeRhamCohomology E 1 1 (curveOneFormClass E dim_ellipticCurve ellipticOmega)` of ω = dx/y in H_dR^1(E) is nonzero, through `curveHodgeFiltrationOneAddEquiv_apply` and `ellipticOmega_ne_zero`.
- `ellipticOmegaClass_mem_hodgeFiltration`: that class lies in F^1 H_dR^1(E), by `⟨_, rfl⟩`.
- `ellipticCurve_hodgeFiltration_one_ne_bot` (the ledger title): S6's `hodgeFiltration_one_one_ne_bot_of_section` at E and ω. Route (a) closes the kill criterion of plan §7.
- Companion `hodgeFiltration_one_one_ne_top_of_cup` (red team O1 of `curve-one-form-class`) moved to its own rung `curve-hodge-filtration-proper` and pull request (red team of this rung, finding 7).
- Text: the red team's follow-up for D5 in `docs/sketches/curve-one-form-class.redteam.md`, used unchanged apart from docstrings. Elaboration about 5 s; no release.
- Conventions: no new row (no sign enters); row "Hodge filtration" status now records F¹H¹(E) ≠ ⊥ and the open ⊤ half.
- Red team: pass with changes (`docs/sketches/elliptic-curve-holomorphic-form.redteam.md`); changes 1 to 9 applied. The ≠ ⊤ lemma left this pull request; rungs `curve-hodge-filtration-proper` (open, proof saved for its own pull request) and `elliptic-curve-hodge-filtration-proper` (O2, open) posted; `weil-elliptic-square` depends on the latter.
- Next: `curve-hodge-filtration-proper` (pull request, text in the red team's change 1); O2 `elliptic-curve-hodge-filtration-proper` (posted, waits on `elliptic-curve-torus-data`); D6 `elliptic-curve-h1-eigen`.
