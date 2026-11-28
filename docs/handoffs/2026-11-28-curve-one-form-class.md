# 2026-11-28 curve-one-form-class

- Rung `curve-one-form-class` (S3 of `elliptic-curve-holomorphic-form`, issue #291): checked in `HodgeLadder.Hodge.CurveOneFormClass` (layer 17).
- `curveOneFormClass X hX : Γ(X(ℂ), Ω¹) →+ FilteredDeRhamHypercohomology X 1 1` for `hX : dim X.left = 1` is the map of an additive bijection `curveOneFormAddEquiv`, so `_injective` and `_surjective` both hold.
- Route: `F¹Ω• ≅ Ω¹[-1]` on a curve (`cochainIsoSingleOfIsZero`, upstream's `holomorphicDeRhamComplexInt_isZero_X_of_lt`); `ℍ¹(F[-1]) ≃+ ℍ⁰(F[0])` by postcomposition with Mathlib's `singleFunctors.shiftIso 1 0 1`; `ℍ⁰ ≃+ Γ` from `hypercohomologyZeroAddEquivGlobalSections`. Reuses `hyperAddEquiv`, `isoPostcompAddEquiv`, `hypercohomologyMapIso` from `HodgeLadder.Hodge.RationalHypercohomology`.
- Signs: none. Two pins: the cochain shift is `eqToHom` in degree zero (`rfl`), and its derived form is `Q` of it followed by `Q.commShiftIso 1` (`simp`). The δ of the first-filtration triangle is not used. New conventions row "Curve one-form class".
- Test `HodgeLadder.Tests.EllipticOmegaClass`: the class of ω = dx/y (rung `elliptic-omega`) is nonzero in ℍ¹(E; F¹Ω•). The de Rham class, membership in F¹ and F^1 H_dR^1(ellipticCurve) ≠ ⊥ moved to S6 and D5 (red team change 2).
- Elaboration: about 7 s for the Hodge module, 3 s for the test; every step went through on the first route, no release.
- Red team: pass with changes (`docs/sketches/curve-one-form-class.redteam.md`). Changes 1 to 4 applied: `cochainIsoSingleOfIsZero` and `singleFunctors_shiftIso_one_zero_hom_f_zero` moved to `HodgeLadder.General.SingleComplex` (layer 0), the test trimmed to S3's own theorem, `depends_on` extended, conventions rows edited; optional changes O1 to O3 skipped.
- Next: S6 `curve-hodge-filtration-section` and D5 `elliptic-curve-holomorphic-form`, one pull request each, text in `docs/sketches/curve-one-form-class.redteam.md` (follow-ups).
