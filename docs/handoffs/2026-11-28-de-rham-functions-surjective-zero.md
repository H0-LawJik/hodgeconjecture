# Handoff 2026-11-28: `de-rham-functions-surjective-zero`

- Checked: `HodgeLadder/Hodge/FunctionsSurjectiveZero.lean` (general, layer 7) and `HodgeLadder/Tests/FunctionsSurjectiveP1.lean` (ℙ¹ tests, the ledger module), rung `de-rham-functions-surjective-zero`, issue #304, sub-rung S2a of `elliptic-curve-holomorphic-form`; 20 ledger declarations, standard axioms only.
- Statement: for X smooth integral with X(ℂ) compact, `Function.Surjective (deRhamToHolomorphicFunctionCohomology X 0)` (`deRhamToHolomorphicFunctionCohomology_zero_surjective`); corollary with `filtered-one-injective`: `filteredToDeRhamCohomology X 1 1` is injective (`filteredToDeRhamCohomology_one_one_injective_of_compact`).
- Route: ℍ⁰(X; F[0]) ≃ Γ(X(ℂ), F), natural in F (`hypercohomologyZeroEquivGlobalSections`: the port's `analyticSheafCohomologyEquivExt`, Mathlib's `Abelian.Ext.homEquiv₀`, upstream's `integerConstantHomAddEquivGlobalSections`), additive form `hypercohomologyZeroAddEquivGlobalSections`; the port's ℂ_X → 𝒪 through locally constant functions is onto on ⊤ by S1; ℂ[0] → Ω• → 𝒪[0] is ℂ_X → 𝒪 in degree zero (from the port's `constantsToHolomorphicDeRhamComplex_comp_toFunctions`).
- Tests: on ℙ¹ the surjectivity and the injectivity hold, and both ℍ⁰(𝒪[0]) and H_dR^0 are nontrivial (constants 0 and 1), so the surjectivity is onto a nonzero group.
- Red team: `docs/sketches/de-rham-functions-surjective-zero.redteam.md`, pass with changes; required changes 1 to 3 applied (`FilteredOneInjective.lean` docstring, `filtered-one-injective` ledger note, the 𝔸¹ argument in the P1 docstring); O1 (additive equivalence) and O2 (`nontrivial_deRhamHypercohomology_projectiveLine`) added.
- Signs: none.
- Failed attempts: `rw` across the `AnalyticAdditiveSheaf` and `TopCat.Sheaf` spellings fails at implicit transparency; `(lemma …).trans ?_` works. `Abelian.Ext.homEquiv₀` and `mk₀` elaborated without an expected type need `.{0} (C := AnalyticAdditiveSheaf X)`, otherwise the `HasExt` search times out or picks universe 1.
- Timing: the general module elaborates in about 7 s, the test in about 4 s.
- Next: S3 `curve-one-form-class`, then S6 `curve-hodge-filtration-section`, which consumes this rung.
