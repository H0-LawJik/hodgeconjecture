# Red team: `curve-one-form-class`

Date: 2026-11-28. Candidate: commit `3822290` on `track/curve-one-form-class` (base `98eae87`), files `HodgeLadder/Hodge/CurveOneFormClass.lean` (14 declarations) and `HodgeLadder/Tests/EllipticOmegaClass.lean` (4 declarations), root-imported; ledger entry set `checked`. Issue #291, sub-rung S3 of `docs/sketches/elliptic-curve-holomorphic-form.md`. Pin: `Paul-Lez/HodgeConjecture@2ead713`, Lean and Mathlib `v4.35.0-rc4`.

Read: `python3 tools/next.py` for this rung, `curve-hodge-filtration-section` (S6) and `elliptic-curve-holomorphic-form` (D5); the sketch (Statement, S3, S6, Signs); the red-team files of `filtered-one-injective`, `de-rham-functions-surjective-zero` and `elliptic-omega` (finding 9); `docs/conventions.md` rows "Hodge filtration", "First-filtration triangle", "Holomorphic form on E"; upstream `Definitions/AlgebraicGeometry/Hodge/Filtration.lean` (`Hypercohomology`, `hypercohomologyAddCommGroup`, `hypercohomologyMap`, `hodgeFilteredDeRhamComplex`, `FilteredDeRhamHypercohomology`, `filteredToDeRhamCohomology`, `hodgeFiltration`, `hodgeFiltrationComplexSubmodule`), `HolomorphicDeRham.lean` (`holomorphicDeRhamSheaf`, `holomorphicDeRhamComplex`, `holomorphicDeRhamComplexInt`, `holomorphicDeRhamComplexInt_isZero_X_of_lt`), `Topology/Dimension/Basic.lean` (`dim`), `Other/AlgebraicGeometry/Hodge/Filtration.lean` (`hodgeFiltration_eq_bot_of_lt`); Mathlib `HomotopyCategory/SingleFunctors.lean` (`CochainComplex.singleFunctors`), `DerivedCategory/Basic.lean` (`DerivedCategory.singleFunctors`), `Embedding/CochainComplex.lean` (`exists_iso_single`); the ladder's `RationalHypercohomology.lean` (`hyperAddEquiv`, `isoPostcompAddEquiv`, `hypercohomologyMapIso`), `FunctionsSurjectiveZero.lean`, `FilteredOneInjective.lean`, `CupHodgeFiltration.lean`; the port's `analyticSheafComplexIntIsoSingle`.

Scratch: `scratch-rt-cofc/` in the worktree (`Probe.lean`, `General.lean`, `S6.lean`, `TestsTrim.lean`), each run with `lake env lean` against the built `.olean`; deleted after the pass. Every Lean claim marked "scratch" below elaborated there with no error.

**Verdict: pass with changes.** No sign error and no hidden identification. The equivalence lands in upstream's `FilteredDeRhamHypercohomology X 1 1 = ℍ^1(X; F^1 Ω•(X))` itself, every step is an isomorphism whose components are identities or `eqToHom` (Mathlib's `CochainComplex.singleFunctors.shiftIso` read from source: `eqToIso` in every degree, no `negOnePow`), and the shift enters by plain postcomposition, so no Koszul sign can arise. The E corollary is a genuine chain through compactness and `ellipticOmega_ne_zero`. The changes are structural: the Tests file proves D5's statement and part of S6's under S3's name, which breaks one rung per pull request and would leave the ledger saying `open` for a statement that is checked in the tree; the two Mathlib-only lemmas belong under `HodgeLadder/General/`; three dependencies are missing; two conventions rows need correcting. S6 (with the exact identification F¹H¹_dR ≃+ Γ(Ω¹) on a compact curve) and D5 both elaborated in scratch on top of this rung and are given below as their own pull requests.

## Findings

1. **Statement against the literature (item 1).** `Voisin2002` (vol. I, locator unverified): on a compact curve F¹H¹(X) = H⁰(X, Ω¹), and for any complex manifold of dimension one, F¹Ω• = Ω¹[−1], so ℍ¹(X, F¹Ω•) = H⁰(X, Ω¹) by degree reasons alone. S3 is this second statement; compactness enters only at S6.

   | Field | Literature | Lean | Match |
   |---|---|---|---|
   | space | complex manifold of dimension 1 | `X : Over (Spec ↧ℂ)`, `[IsIntegral X.left] [Smooth X.hom]`, `hX : dim X.left = 1` | yes |
   | dimension | 1 | upstream `TopologicalSpace.dim : ℕ`, `(topologicalKrullDim X).unbotD 0).toNat`; infinite Krull dimension gives 0, so `= 1` cannot hold by a truncation accident | yes |
   | F¹Ω• | stupid truncation σ≥1 | upstream `hodgeFilteredDeRhamComplex X 1 = Ω•(X).stupidTrunc (embeddingUpIntGE 1)`, used unchanged | yes |
   | ℍ¹ | Hom_D(ℤ[0], F¹Ω•[1]) | `FilteredDeRhamHypercohomology X 1 1`, arguments `p = 1`, `n = 1` in upstream's order; group structure `hypercohomologyAddCommGroup` (upstream's) | yes |
   | H⁰(Ω¹) | global sections | `(holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤)`, upstream's sheaf at the dimension `dim X.left`, no cast | yes |
   | map | the identification through Ω¹[−1] | additive bijection `curveOneFormAddEquiv`; `curveOneFormClass` its underlying map | yes, stronger than the posted "map and injectivity" |

2. **The truncation step is honest in dimension one (attack 1).** `isZero_hodgeFilteredDeRhamComplex_one_X` covers i < 1 by `isZero_stupidTrunc_X` (the image of `embeddingUpIntGE 1` is i ≥ 1) and i ≥ 2 by upstream's `holomorphicDeRhamComplexInt_isZero_X_of_lt` after `stupidTruncXIso`; this is the only place `hX` is used, and it is used. `hodgeFilteredDeRhamComplexOneXOneIso` is `stupidTruncXIso (i := 0) rfl` (f 0 = 1 + 0) then `extendXIso (i := 1) rfl`, two object isomorphisms with no map content. `cochainIsoSingleOfIsZero` is `mkHomToSingle (𝟙 _)` with inverse `mkHomFromSingle (𝟙 _)`, the same term as the witness inside Mathlib's `CochainComplex.exists_iso_single` (`Embedding/CochainComplex.lean:238`), which is existential and needs `IsStrictlyGE`, `IsStrictlyLE` instances, so a named local copy is justified.

3. **The shift step and signs (attack 2).** `hypercohomologySingleShiftAddEquiv` is `hyperAddEquiv X _ 0`, then `isoPostcompAddEquiv (singleShiftZeroOneIso X F)`, then `(hyperAddEquiv X _ 1).symm`: a class `ℤ[0] ⟶ (Q F[0])⟦0⟧` is composed on the right with an isomorphism `(Q F[0])⟦0⟧ ≅ (Q (single 1 F))⟦1⟧`. No `ShiftedHom.comp`, no `shiftFunctorComm` and no shift of a morphism occurs, so the (−1)^{ab} of shifted compositions cannot enter. The isomorphism is `shiftFunctorZero` followed by the inverse of `DerivedCategory.singleFunctors.shiftIso 1 0 1`, which Mathlib defines as `(CochainComplex.singleFunctors C).postcomp Q` (`DerivedCategory/Basic.lean:238`). In source, every component of `CochainComplex.singleFunctors.shiftIso n a a'` is `eqToIso` (`HomotopyCategory/SingleFunctors.lean:41`), and the shifted differential's `n.negOnePow` multiplies the zero differential of a single complex. `singleFunctors_shiftIso_one_zero_hom_f_zero` pins degree zero by `rfl`, and `singleShiftZeroOneIso_hom` pins the derived form as `Q.map` of that iso followed by `Q.commShiftIso 1`. The sign relative to Mathlib's shift convention K[n]^i = K^{n+i}, d = (−1)^n d, is +1, which is the literature's identification ℍ¹(F[−1]) = H⁰(F).

4. **What a sign would change (attack 2, continued).** For every conclusion in this rung (`_injective`, `_surjective`, `_ne_zero`, `F¹H¹ ≠ ⊥`) a global −1 or any nonzero scalar on the identification is immaterial. I checked which later rungs would be exposed, and the answer is narrower than the candidate's conventions row says. An eigenvalue statement f^*c(ω) = λ c(ω) is unchanged under c ↦ −c, provided the pullback compatibility [f^*ω] = f^*[ω] is proved for this same map; D6 `elliptic-curve-h1-eigen` as posted (`= I • ω or = −I • ω`) is insensitive outright. A quadratic expression such as c(ω) ∪ conj c(ω) is unchanged under a sign (|λ|² under a scalar λ). What does depend on the normalization: a rung that equates c(ω) with a class built another way, such as periods ∫_γ ω compared through the singular comparison, or an explicit rational combination (the elements of `weil-elliptic-square-nonzero`). One further convention is unstated: ℂ-linearity c(λω) = λ • c(ω) against upstream's `deRham_complex_smul_eq`. A form-level computation [i]^*ω = iω reaches `deRhamPullback` only through it, and a conjugate-linear slip there would turn i into −i. F1's balance condition is insensitive to that swap (`isBalanced_neg_iff`, row "Abelian surface E × E"), so the exposure is the explicit-element rungs only. Required change 4 records this.

5. **The degree-zero step.** `hypercohomologyZeroAddEquivGlobalSections` (rung `de-rham-functions-surjective-zero`, red-teamed) is evaluation at the constant section 1 of the sheaf map ℤ_X → F given by `Ext⁰`; no sign. The port's `analyticSheafComplexIntIsoSingle` is `extendSingleIso`, an identity in degree zero.

6. **No hidden iso before `filteredToDeRhamCohomology` (attack 1).** The last step is `hypercohomologyMapIso X (hodgeFilteredDeRhamComplexOneIsoSingle X hX).symm 1`, landing in `ℍ^1(X; hodgeFilteredDeRhamComplex X 1)` literally. In the Tests file, `filteredToDeRhamCohomology ellipticCurve 1 1` is applied to `curveOneFormClass … ellipticOmega` with no transport, and the file sets no local instance; the `≃+` in `CurveOneFormClass.lean` is typed against upstream's `hypercohomologyAddCommGroup`, and `hyperAddEquiv`'s `map_add'` is upstream's `hypercohomologyEquiv_add`, so the local `rhHasDerivedCategory` is the same term as upstream's (row "Derived-category instances in statements"). Scratch: `(curveOneFormAddEquiv X hX : _ →+ FilteredDeRhamHypercohomology X 1 1) = curveOneFormClass X hX` by `rfl`.

7. **Hypotheses satisfiable (item 2).** Scratch: `∃ (X : Over (Spec ↧ℂ)) (_ : IsIntegral X.left) (_ : Smooth X.hom) (_ : CompactSpace (ComplexPoint X)), dim X.left = 1 := ⟨ellipticCurve, inferInstance, inferInstance, inferInstance, dim_ellipticCurve⟩`; compactness comes from upstream's `IsProjective.complexPoint_compactSpace` (`#synth`).

8. **Triviality attempts (item 3).** Injectivity of the underlying map of an `AddEquiv` is one line, so the content of the rung is the existence of the bijection, and that is non-trivial only if neither side collapses. It does not: scratch `Nontrivial (FilteredDeRhamHypercohomology ellipticCurve 1 1)` and `Nontrivial H_dR^1(ellipticCurve)` from the test theorems, both resting on `ellipticOmega_ne_zero` (germ nonvanishing on V₁, rung `elliptic-omega`). No definition unfolds to `True`, the index type is ℤ at degrees 0 and 1, and `hX` is consumed (finding 2). I found no proof of `F^1 H_dR^1(ellipticCurve) ≠ ⊥` that avoids the chain ω ≠ 0, c injective, ℍ¹(F¹) → H¹_dR injective on compact X(ℂ).

9. **Interface (item 4).** Not an interface rung; no structure axioms.

10. **Checker (item 5).** `lake build HodgeLadder.Tests.EllipticOmegaClass` current; `python3 tools/check.py --no-build` ends `ACCEPTED: all checks passed`, and each of the 18 ledger names prints `[Classical.choice, Quot.sound, propext]`. Each is the declaration the note describes.

11. **Ledger structure (attack 4).** `HodgeLadder.Tests.ellipticOmegaClass_ne_zero` and `ellipticCurve_hodgeFiltration_one_ne_bot` are the two theorems of D5's Statement in the sketch, with D5's names, and the second is S6 specialized to E. Listing them under S3 would make the ledger say D5 is `open` while its statement is checked under another rung, and would credit three rungs in one pull request (`AGENTS.md` step 6, `docs/harness.md` gate "One rung per pull request"). Crediting S6 and D5 here would fix the first problem and keep the second. So: land S3 with its own test only (the class of ω is nonzero in ℍ¹(E; F¹Ω•)), then S6 and D5 as their own pull requests. Both elaborated in scratch on top of this branch: S6 in 30 lines including the exact identification below, D5 in 15. Required change 2 and the follow-up section give the text.

12. **Equality first (item 7).** S3 is an exact identification (`≃+`), with no scalar. The equality it is a step toward is F¹H¹_dR(X) ≅ Γ(X, Ω¹) on a compact curve, which `filtered-one-injective` finding 10 recorded as having no rung. With this rung it is four lines: `(curveOneFormAddEquiv X hX).trans (filteredOneOneEquivHodgeFiltrationComplexSubmodule X (deRhamToHolomorphicFunctionCohomology_zero_surjective X))`, with `_apply` by `rfl` to `filteredToDeRhamCohomology X 1 1 (curveOneFormClass X hX s)` (scratch). The follow-up text puts it in S6's pull request as the construction S6's nonvanishing theorem is proved from.

13. **Non-vacuity (item 7b).** The smallest test that fails if the statement held trivially (ℍ¹(F¹Ω•) zero, or c the zero map) is `HodgeLadder.Tests.curveOneFormClass_ellipticOmega_ne_zero`; it exists and stays under S3 after change 2.

14. **F¹H¹_dR(E) ≠ ⊤ (the strategy's degeneracy risk).** The T1 reduction would hold for a degenerate reason if upstream's F¹ were ⊤. F¹ ≠ ⊥ on E is one half of the check. The other half is in reach conditionally, in eleven lines (scratch): on a curve, if `deRhamCup x y 2 _ ≠ 0` for some x, y ∈ H¹_dR(X), then `F^1 H_dR^1(X) ≠ ⊤`, because F¹ = ⊤ puts x ∪ y in F²H²_dR (`deRhamCup_mem_hodgeFiltration`) and F² = ⊥ above the dimension (upstream `hodgeFiltration_eq_bot_of_lt`), the pattern of `planeLine_not_mem_hodgeFiltration_two`. Its hypothesis on E needs two degree-one classes with nonzero cup, which `cup-odd-degree-transfer` (checked) supplies from torus data, and the torus data for E is `elliptic-curve-torus-data`, open behind `elliptic-curve-uniformization`. So the unconditional F¹H¹_dR(E) ≠ ⊤ is two open rungs away; a dimension count (finrank F¹H¹ = 1) is further, since Γ(Ω¹) has no ℂ-module structure upstream and dim H¹_dR(E) = 2 needs the same torus input. Optional changes O1, O2 post both.

15. **Placement and gaps rows (attack 5).** `pinwalk.py` puts `HodgeLadder.Hodge.CurveOneFormClass` at layer 17, as both gaps rows say. The first row's declarations (`cochainIsoSingleOfIsZero`, `singleFunctors_shiftIso_one_zero_hom_f_zero`) name no Hodge object and elaborate with the single import `Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors` (scratch `General.lean`, as a `module` file), so their layer can be 0. The precedent is `filtered-one-injective` change 1 (`HodgeLadder/General/TriangleShiftedHom.lean`); a pin walk in layer order otherwise reaches two Mathlib-only lemmas at layer 17. Change 1 moves them. The second row (hypercohomology and curve declarations, category "De Rham complex and holomorphic forms", layer 17) is accurate. The module imports `HodgeLadder.Hodge.RationalHypercohomology` for three small helpers, which places it downstream of the cup stack; acceptable, noted as advisory A.

16. **Frozen hubs (attack 6).** `python3 tools/pinwalk.py --hubs`: the commit edits no existing Lean module apart from two lines appended to `HodgeLadder.lean`; no frozen hub is touched.

17. **Pin drift (item 8).** Checked at upstream `2ead713179628a3c738197d5996f51c8a9c886ac`, the current pin. `main` is two commits ahead of the base (`3d27989`, `4d70ca0`), neither touches `lakefile.toml`, `lake-manifest.json` or any declaration this rung uses, and `git grep` on `main` finds none of the new names. No drift.

18. **Conventions (item 6).** Used: Mathlib's shift of single complexes (sign +1, finding 3); the stupid-truncation index map `embeddingUpIntGE 1 : n ↦ 1 + n`; evaluation at 1 for ℍ⁰ ≃ Γ; upstream's group structure on ℍ. None is load-bearing for this rung's conclusions. The candidate's row "Curve one-form class" is right on the construction and overstates the exposure of eigenvalue rungs (finding 4); the row "First-filtration triangle" still says S3 may compute ℍ¹(F¹Ω•) through δ, which it does not. Change 4.

## Required changes

1. **Move the general lemmas.** Create `HodgeLadder/General/SingleComplex.lean`:

   ```lean
   module

   public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

   /-!
   # Single complexes: a named isomorphism and the shift in degree zero

   General lemmas for rung `curve-one-form-class`, kept local (decision 0011).

   ## Main definitions

   * `HodgeLadder.cochainIsoSingleOfIsZero`

   ## Main results

   * `HodgeLadder.singleFunctors_shiftIso_one_zero_hom_f_zero`
   -/

   @[expose] public noncomputable section

   open CategoryTheory CategoryTheory.Limits

   namespace HodgeLadder
   ```

   followed by the `section General` block of `CurveOneFormClass.lean` (universes, variables, both declarations with their docstrings and `set_option` lines, unchanged) and `end HodgeLadder` (this layout elaborated in scratch). Delete that section from `CurveOneFormClass.lean`, add `public import HodgeLadder.General.SingleComplex` there and in `HodgeLadder.lean` (before `public import HodgeLadder.Hodge.CurveOneFormClass`). In the module docstring of `CurveOneFormClass.lean`, delete the bullet `* `HodgeLadder.cochainIsoSingleOfIsZero`` under "Main definitions", replace `* `HodgeLadder.singleFunctors_shiftIso_one_zero_hom_f_zero`, `HodgeLadder.singleShiftZeroOneIso_hom`` under "Main results" by `* `HodgeLadder.singleShiftZeroOneIso_hom``, and append to "Main results": `* the general steps `HodgeLadder.cochainIsoSingleOfIsZero` and `HodgeLadder.singleFunctors_shiftIso_one_zero_hom_f_zero` are in `HodgeLadder.General.SingleComplex`.` In `docs/gaps.md`, first new row, replace the module cell `HodgeLadder.Hodge.CurveOneFormClass` by `HodgeLadder.General.SingleComplex` and the layer cell `17` by `0`. The ledger `declarations` list is unchanged.

2. **One rung per pull request: trim the test to S3's own.** Replace the body of `HodgeLadder/Tests/EllipticOmegaClass.lean` by (elaborated in scratch):

   ```lean
   module

   public import HodgeLadder.Hodge.CurveOneFormClass
   public import HodgeLadder.Tests.EllipticOmega

   /-!
   # The class of `ω = dx/y` in `ℍ¹(E; F¹Ω^•)`

   Test of rung `curve-one-form-class` on the plane cubic `E : y²z = x³ − xz²`
   (`HodgeLadder.Tests.ellipticCurve`). The global form `ω = dx/y` of rung `elliptic-omega` has a
   class `curveOneFormClass E dim_ellipticCurve ω` in `ℍ¹(E; F¹Ω^•)`; it is nonzero by
   `curveOneFormClass_ne_zero` and `ellipticOmega_ne_zero`, so `ℍ¹(E; F¹Ω^•)` is a nontrivial
   group. The image of the class in `H_dR^1(E)` and `F¹H¹_dR(E) ≠ ⊥` are rungs
   `curve-hodge-filtration-section` and `elliptic-curve-holomorphic-form`.

   No sign enters: the conclusion is a nonvanishing claim.

   ## Main results

   * `HodgeLadder.Tests.curveOneFormClass_ellipticOmega_ne_zero`
   -/

   @[expose] public noncomputable section

   open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
   open AlgebraicGeometry.ComplexPoint

   namespace HodgeLadder.Tests

   /-- The class of `ω = dx/y` in `ℍ¹(E; F¹Ω^•)` is nonzero. -/
   theorem curveOneFormClass_ellipticOmega_ne_zero :
       curveOneFormClass ellipticCurve dim_ellipticCurve ellipticOmega ≠ 0 :=
     curveOneFormClass_ne_zero ellipticCurve dim_ellipticCurve ellipticOmega_ne_zero

   end HodgeLadder.Tests
   ```

   In `ledger/ladder.json`, rung `curve-one-form-class`: delete `"HodgeLadder.Tests.ellipticOmegaClass_ne_zero"`, `"HodgeLadder.Tests.ellipticOmegaClass_mem_hodgeFiltration"` and `"HodgeLadder.Tests.ellipticCurve_hodgeFiltration_one_ne_bot"` from `declarations`; in `note`, replace from `Test on the plane cubic E` to the end by: `Test on the plane cubic E (HodgeLadder.Tests.EllipticOmegaClass): the class of ω = dx/y (rung elliptic-omega) is nonzero in ℍ¹(E; F¹Ω•), so that group is nontrivial. The de Rham class of ω and F^1 H_dR^1(E) ≠ ⊥ are rungs curve-hodge-filtration-section and elliptic-curve-holomorphic-form (docs/sketches/curve-one-form-class.redteam.md, follow-ups). Red team: pass with changes (docs/sketches/curve-one-form-class.redteam.md).` In `docs/roadmap.md`, row `curve-one-form-class`, replace `(the class of ω = dx/y on E is nonzero in H_dR^1, F^1 H_dR^1(E) ≠ ⊥)` by `(the class of ω = dx/y on E is nonzero in ℍ¹(E; F¹Ω•))`. In `docs/handoffs/2026-11-28-curve-one-form-class.md`, replace the bullet starting `- Test `HodgeLadder.Tests.EllipticOmegaClass`` by `- Test `HodgeLadder.Tests.EllipticOmegaClass`: the class of ω = dx/y (rung `elliptic-omega`) is nonzero in ℍ¹(E; F¹Ω•). The de Rham class, membership in F¹ and F^1 H_dR^1(ellipticCurve) ≠ ⊥ moved to S6 and D5 (red team change 2).`, and the bullet starting `- Next:` by `- Next: S6 `curve-hodge-filtration-section` and D5 `elliptic-curve-holomorphic-form`, one pull request each, text in `docs/sketches/curve-one-form-class.redteam.md` (follow-ups).`

3. **Dependencies.** In `ledger/ladder.json`, rung `curve-one-form-class`, set `depends_on` to `["de-rham-functions-surjective-zero", "rational-hypercohomology-equiv", "elliptic-curve-witness", "elliptic-omega"]` (the module imports `HodgeLadder.Hodge.RationalHypercohomology` for `hyperAddEquiv`, `isoPostcompAddEquiv`, `hypercohomologyMapIso`; the test uses `dim_ellipticCurve` and `ellipticOmega_ne_zero`). In `docs/roadmap.md`, same row, replace the depends cell `` `de-rham-functions-surjective-zero` `` by `` `de-rham-functions-surjective-zero`, `rational-hypercohomology-equiv`, `elliptic-curve-witness`, `elliptic-omega` ``.

4. **Conventions.** In `docs/conventions.md`:
   - row "Curve one-form class", Results cell: replace `A rung that compares the class of a form with another construction of F¹H¹ (cup products, periods, the eigenvalue of `deRhamPullback`) depends on this normalization and must cite this row` by `A global sign or nonzero scalar on this map changes no nonvanishing, rank or eigenvalue statement, provided the pullback compatibility [f^*ω] = f^*[ω] is proved for this same map (D6 as posted, ±i, is insensitive outright), and a sign leaves c(ω) ∪ conj c(ω) unchanged. A rung that equates the class of a form with a class built another way (periods ∫_γ ω through the singular comparison, explicit rational combinations as in `weil-elliptic-square-nonzero`) depends on it and must cite this row; so does ℂ-linearity c(λω) = λ • c(ω) against upstream's `deRham_complex_smul_eq`, which no rung states yet and which a form-level [i]^*ω = iω needs in order to reach `deRhamPullback` (a conjugate-linear slip turns i into −i; F1's balance is insensitive, `isBalanced_neg_iff`)`;
   - same row, Status cell: replace `(rung `curve-one-form-class`, red team pending)` by `(rung `curve-one-form-class`); Mathlib's `CochainComplex.singleFunctors.shiftIso` read from source, `eqToIso` in every component with no `negOnePow`, and the shift enters by postcomposition only, so no shifted-composition sign (red team 2026-11-28, `docs/sketches/curve-one-form-class.redteam.md`)`;
   - row "First-filtration triangle", Results cell: replace `A rung that states an identity through δ or computes ℍ¹(F¹Ω•) through it (possibly S3 `curve-one-form-class`) depends on the sign and must extend this row` by `A rung that states an identity through δ depends on the sign and must extend this row; S3 `curve-one-form-class` computes ℍ¹(F¹Ω•) on a curve without δ (row "Curve one-form class")`.

## Follow-ups: S6 and D5, one pull request each

**S6 `curve-hodge-filtration-section`** (branch `rung/curve-hodge-filtration-section`). New file `HodgeLadder/Hodge/CurveHodgeFiltration.lean`, module `HodgeLadder.Hodge.CurveHodgeFiltration`, imported from the root after `HodgeLadder.Hodge.CurveOneFormClass` (elaborated in scratch as a `module` file; write the docstrings out):

```lean
module

public import HodgeLadder.Hodge.CurveOneFormClass

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry ComplexPoint Opposite TopologicalSpace

namespace HodgeLadder

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [CompactSpace (ComplexPoint X)]

/-- **On a compact curve, `Γ(X(ℂ), Ω¹) ≃+ F¹H¹_dR(X)`**: `curveOneFormAddEquiv` followed by
`filteredOneOneEquivHodgeFiltrationComplexSubmodule`, whose hypothesis is
`deRhamToHolomorphicFunctionCohomology_zero_surjective`. -/
def curveHodgeFiltrationOneAddEquiv (hX : dim X.left = 1) :
    (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤) ≃+ F^1 H_dR^1(X) :=
  (curveOneFormAddEquiv X hX).trans
    (filteredOneOneEquivHodgeFiltrationComplexSubmodule X
      (deRhamToHolomorphicFunctionCohomology_zero_surjective X))

theorem curveHodgeFiltrationOneAddEquiv_apply (hX : dim X.left = 1)
    (s : (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤)) :
    ((curveHodgeFiltrationOneAddEquiv X hX s : F^1 H_dR^1(X)) : H_dR^1(X)) =
      filteredToDeRhamCohomology X 1 1 (curveOneFormClass X hX s) := rfl

theorem hodgeFiltration_one_one_ne_bot_of_section (hX : dim X.left = 1)
    (s : (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤)) (hs : s ≠ 0) :
    F^1 H_dR^1(X) ≠ ⊥ := by
  intro h
  apply hs
  apply (curveHodgeFiltrationOneAddEquiv X hX).injective
  rw [map_zero]
  exact (Submodule.eq_bot_iff _).1 h _ (curveHodgeFiltrationOneAddEquiv X hX s).2 |> Subtype.ext

end HodgeLadder
```

Ledger moves: `status` `checked`, `module` `"HodgeLadder.Hodge.CurveHodgeFiltration"`, `declarations` `["HodgeLadder.curveHodgeFiltrationOneAddEquiv", "HodgeLadder.curveHodgeFiltrationOneAddEquiv_apply", "HodgeLadder.hodgeFiltration_one_one_ne_bot_of_section"]`, `depends_on` unchanged; note: `Checked. On a compact curve (hX : dim X.left = 1), curveHodgeFiltrationOneAddEquiv : Γ(X(ℂ), Ω¹) ≃+ F^1 H_dR^1(X), the exact identification F¹H¹ = H⁰(Ω¹) (Voisin2002, locator unverified), with _apply equal by rfl to filteredToDeRhamCohomology X 1 1 ∘ curveOneFormClass; corollary hodgeFiltration_one_one_ne_bot_of_section. No sign (row "Curve one-form class").` A `docs/gaps.md` row in "De Rham complex and holomorphic forms", layer 18 (one above `CurveOneFormClass`; confirm with `tools/pinwalk.py`).

**D5 `elliptic-curve-holomorphic-form`** (branch `rung/elliptic-curve-holomorphic-form`). New file `HodgeLadder/Tests/EllipticHodgeFiltration.lean`, module `HodgeLadder.Tests.EllipticHodgeFiltration`, importing `HodgeLadder.Hodge.CurveHodgeFiltration` and `HodgeLadder.Tests.EllipticOmegaClass`, namespace `HodgeLadder.Tests`, with the three theorems below (elaborated in scratch) and the candidate's docstrings:

```lean
theorem ellipticOmegaClass_ne_zero :
    filteredToDeRhamCohomology ellipticCurve 1 1
      (curveOneFormClass ellipticCurve dim_ellipticCurve ellipticOmega) ≠ 0 := by
  rw [← curveHodgeFiltrationOneAddEquiv_apply, ne_eq, ZeroMemClass.coe_eq_zero,
    AddEquivClass.map_eq_zero_iff]
  exact ellipticOmega_ne_zero

theorem ellipticOmegaClass_mem_hodgeFiltration :
    filteredToDeRhamCohomology ellipticCurve 1 1
        (curveOneFormClass ellipticCurve dim_ellipticCurve ellipticOmega) ∈
      F^1 H_dR^1(ellipticCurve) :=
  ⟨_, rfl⟩

theorem ellipticCurve_hodgeFiltration_one_ne_bot : F^1 H_dR^1(ellipticCurve) ≠ ⊥ :=
  hodgeFiltration_one_one_ne_bot_of_section ellipticCurve dim_ellipticCurve ellipticOmega
    ellipticOmega_ne_zero
```

Ledger moves: `status` `checked`, `module` `"HodgeLadder.Tests.EllipticHodgeFiltration"`, the three names as `declarations`, `depends_on` unchanged. D5 closes the kill criterion of plan §7 for route (a).

## Optional changes

O1. **Post `curve-hodge-filtration-proper`** (foundation, small, depends on `cup-hodge-filtration`, `de-rham-cup-exact`): on a curve a nonzero cup product on H¹_dR forces F¹H¹_dR ≠ ⊤. Elaborated in scratch:

```lean
theorem hodgeFiltration_one_one_ne_top_of_cup (hX : dim X.left = 1)
    (x y : H_dR^1(X)) (hxy : deRhamCup x y 2 (by norm_num) ≠ 0) :
    F^1 H_dR^1(X) ≠ ⊤ := by
  intro h
  have hx : x ∈ hodgeFiltration X 1 1 := by
    change x ∈ F^1 H_dR^1(X); rw [h]; trivial
  have hy : y ∈ hodgeFiltration X 1 1 := by
    change y ∈ F^1 H_dR^1(X); rw [h]; trivial
  have hm := deRhamCup_mem_hodgeFiltration (X := X) (n := 2) (by norm_num) hx hy
  rw [AlgebraicGeometry.ComplexPoint.hodgeFiltration_eq_bot_of_lt X
    (p := 1 + 1) (by rw [hX]; norm_num) 2] at hm
  exact hxy ((AddSubgroup.mem_bot).mp hm)
```

O2. **Post `elliptic-curve-hodge-filtration-proper`** (foundation, medium): `F^1 H_dR^1(ellipticCurve) ≠ ⊤`, from O1 with x, y the de Rham images of the classes of `cup-odd-degree-transfer` (nonzero cup via `fieldToDeRhamCohomology_cup` and injectivity of `fieldToDeRhamCohomology`); depends on `curve-hodge-filtration-proper`, `elliptic-curve-torus-data` (open), `cup-odd-degree-transfer`, `de-rham-cup-exact`. With D5 this is the two-sided check that upstream's F¹ on H¹ of E is proper, the vacuity guard the T1 reduction lacks.

O3. **Post `curve-one-form-class-smul`** before any rung that computes an eigenvalue of `deRhamPullback` from a form-level pullback: c(λ · s) = λ • c(s), with λ · s the degree-one component of upstream's `scalarHolomorphicDeRhamComplexInt X λ` on global sections and • upstream's ℂ-action on H_dR (`deRham_complex_smul_eq`). Route: naturality of each step of `curveOneFormAddEquiv` in the sheaf (`hypercohomologyZeroEquivGlobalSections_naturality`, `NatIso` naturality of `singleFunctors.shiftIso`, `stupidTruncMap` in degree one).

## Advisory

A. `CurveOneFormClass.lean` imports `HodgeLadder.Hodge.RationalHypercohomology` for `hyperAddEquiv`, `isoPostcompAddEquiv` and `hypercohomologyMapIso`, which puts it downstream of the cup stack (`filtered-one-injective` finding 8 measured that module at about 758 s). If these three helpers move to a light module on a later edit, S3, S6 and D5 drop to a lower layer.

## Not done

No locator check of `Voisin2002`. No Lean statement of the pullback compatibility of `curveOneFormClass` (no pullback of holomorphic forms exists at the pin, `elliptic-omega` finding 8).
