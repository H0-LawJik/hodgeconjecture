# 2026-11-28 curve-hodge-filtration-proper

- Rung `curve-hodge-filtration-proper` (issue #326): checked in `HodgeLadder.Hodge.CurveHodgeFiltrationProper` (layer 25, gaps row added).
- `hodgeFiltration_one_one_ne_top_of_cup X hX x y hxy`: on a smooth integral `X` with `hX : dim X.left = 1`, a nonzero `deRhamCup x y 2 _` for `x y : H_dR^1(X)` forces `F^1 H_dR^1(X) ≠ ⊤`. From `deRhamCup_mem_hodgeFiltration` and upstream's `hodgeFiltration_eq_bot_of_lt`.
- Text: optional change O1 of the `curve-one-form-class` red team, split out of D5 by the D5 red team (finding 7, required change 1); file as checked on the D5 candidate, with the first docstring paragraph replaced as that change gives.
- Red team: attack 2 of the `elliptic-curve-holomorphic-form` red team covers this proof (correct, every hypothesis used, `hX` necessary on ℙ¹, no sign).
- Next: O2 `elliptic-curve-hodge-filtration-proper` (F^1 H_dR^1(E) ≠ ⊤) waits on `elliptic-curve-torus-data`; the general torus form `hodgeFiltration_one_one_ne_top_of_torus` (D5 red team finding 8) is not in this rung.
