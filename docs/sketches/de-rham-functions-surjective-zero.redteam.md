# Red team: `de-rham-functions-surjective-zero`

Date: 2026-11-28. Branch `track/de-rham-functions-surjective-zero` at `aca89b6`, three commits on `main` at `ec4c8e2`. Pin: `Paul-Lez/HodgeConjecture@2ead713`, Lean and Mathlib `v4.35.0-rc4`; `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are unchanged on the branch. Sub-rung S2a of `elliptic-curve-holomorphic-form` (issue #304).

**Verdict: pass with changes.** The theorem is about the port's own map `deRhamToHolomorphicFunctionCohomology X 0`, unchanged; the identification ℍ⁰(F[0]) ≃ Γ(X(ℂ), F) is used only through a naturality square whose right column is the sheaf map on `⊤`; the factorization lemma is an equality of upstream and port morphisms with the one canonical isomorphism that already sits inside the port's definition; compactness is used; the target is nonzero on ℙ¹. Required changes are three stale or loose sentences (changes 1 to 3); option O1 upgrades the equivalence to an additive one, compiled.

## Findings

1. **Statement against the literature (item 1).** `Voisin2002` (vol. I; locator unverified) and `GriffithsHarris1978` (ch. 0; locator unverified, outside the key's scope line): on a compact complex manifold X, H⁰(X, 𝒪_X) consists of the locally constant functions, so H⁰(X, ℂ) → H⁰(X, 𝒪_X) is onto; with H⁰(X, ℂ) = ℍ⁰(X, Ω•) (holomorphic Poincaré lemma) this is the surjectivity of H⁰_dR → H⁰(𝒪). Field by field:

   | Literature | Lean | Agrees |
   |---|---|---|
   | X a compact complex manifold | `X : Over (Spec ↧ℂ)`, `[IsIntegral X.left] [Smooth X.hom]`, `[CompactSpace (ComplexPoint X)]` | yes; integrality is upstream's standing hypothesis for `dim X.left` and `Ω•(X)` |
   | H⁰_dR(X) = ℍ⁰(X, Ω•) | upstream `DeRhamHypercohomology X 0` = `Hypercohomology X Ω•(X) 0` | yes |
   | H⁰(X, 𝒪) | `Hypercohomology X (holomorphicFunctionComplexInt X (dim X.left)) 0`, 𝒪 in degree zero by `CochainComplex.singleFunctor _ 0` | yes |
   | the projection Ω• → 𝒪[0] | the port's `holomorphicDeRhamToFunctionsComplexInt X` (`extendMap` of `toSingle₀Equiv.symm (holomorphicZeroFormToFunctionSheaf X d)`, then `extendSingleIso.hom`), on ℍ⁰ by `hypercohomologyMap` | yes |
   | surjective | `Function.Surjective (deRhamToHolomorphicFunctionCohomology X 0)` | yes |

2. **The ℍ⁰ ≃ Γ identification (attack 1).** `hypercohomologyZeroEquivGlobalSections X F` is `analyticSheafCohomologyEquivExt X F 0`, then `Abelian.Ext.homEquiv₀`, then `(integerConstantHomAddEquivGlobalSections F).toEquiv`. It is a plain `Equiv`. For the rung this is enough: the theorem's map is the port's `hypercohomologyMap`, and the equivalence enters only through `hypercohomologyZeroEquivGlobalSections_naturality`, whose right-hand side is `c.hom.app (op ⊤)`, the map of the sheaf morphism on global sections. That is the right square: top row ℍ⁰(F[0]) → ℍ⁰(G[0]) by `hypercohomologyMap X (analyticSheafComplexIntMap X c) 0`, bottom row Γ(F) → Γ(G) by `c`, verticals the equivalence. Any bijection making this square commute transfers surjectivity, so additivity does not affect the truth of the main theorem. It does matter for a consumer that wants ℍ⁰(F[0]) ≃+ Γ(F). Probe: the additive version composes from the port's `analyticSheafCohomologyAddEquivExt X F 0`, Mathlib's `Abelian.Ext.addEquiv₀` and upstream's `integerConstantHomAddEquivGlobalSections F`, and its `toEquiv` is the posted definition by `rfl` (compiled; text in O1). So the posted equivalence is additive for upstream's group structure on `Hypercohomology` and the sheaf's group structure on sections; no group structure is changed.

3. **The factorization lemma (attack 2).** `constantsToHolomorphicDeRhamComplexInt_comp_toFunctionsComplexInt` states `constantsToHolomorphicDeRhamComplexInt X ≫ holomorphicDeRhamToFunctionsComplexInt X = analyticSheafComplexIntMap X (complexConstantsToHolomorphicSheaf X (dim X.left)) ≫ (analyticSheafComplexIntIsoSingle X (holomorphicAdditiveSheaf X (dim X.left))).hom`. Every map is upstream's or the port's: `constantsToHolomorphicDeRhamComplexInt` (upstream, `extendMap` of `constantsToHolomorphicDeRhamComplex X (dim X.left)`), `holomorphicDeRhamToFunctionsComplexInt` and `complexConstantsToHolomorphicSheaf` (port), `analyticSheafComplexIntMap` and `analyticSheafComplexIntIsoSingle` (port). The isomorphism on the right is `HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat _ 0 0 rfl`, the same term that closes the port's definition of `holomorphicDeRhamToFunctionsComplexInt`; the proof is `extendMap` of the port's `constantsToHolomorphicDeRhamComplex_comp_toFunctions` followed by `reassoc_of%` with that `.hom`. In the main proof the isomorphism enters as `e.inv` then `e.hom` and cancels by `e.inv_hom_id`, `hypercohomologyMap_id`. No hidden isomorphism, no sign, no scalar.

4. **`complexConstantsToHolomorphicSheaf_eq` (O1 of the S1 red team).** The port's map is a `sheafifyLift`; the lemma identifies it with `constantSheafIsoLocallyConstantSheaf.hom ≫ locallyConstantToHolomorphicSheaf` by `sheafifyLift_unique`, and `locallyConstantToHolomorphicSheaf` is the identity on underlying functions (`toFun f := ⟨f, _⟩`, `map_add' _ _ := rfl`). Surjectivity on `⊤` then uses `holomorphicTopToLocallyConstant` (S1), the only place `[CompactSpace (ComplexPoint X)]` is consumed. The preimage is `constantSheafIsoLocallyConstantSheaf.inv` applied to the locally constant function, and `inv ≫ hom` cancels by `Iso.inv_hom_id_assoc`. Honest.

5. **Hypotheses satisfiable; compactness used (attack 3, items 2 and 3).** ℙ¹ satisfies all four instances (`HodgeLadder.Tests.deRhamToHolomorphicFunctionCohomology_projectiveLine_surjective` elaborates with no extra hypothesis). Compactness is consumed by `complexConstantsToHolomorphicSheaf_app_top_surjective` and nowhere else. Without it the statement is false, by hand: for X = 𝔸¹, ℍ⁰(𝒪[0]) is the group of entire functions on ℂ, while ℍ⁰(Ω•) for a complex in degrees ≥ 0 is the kernel of d on Γ(Ω⁰), so its image in Γ(𝒪) is the d-closed functions, the constants on the connected ℂ; the coordinate z is not hit. Not formalized here; the ladder has no 𝔸¹ instance with `Smooth` and `IsIntegral` named for this purpose, and a Lean counterexample is not required. The test module's docstring cites `projectiveLine_exists_nonconstant_section` as the reason compactness is load-bearing; that lemma is a section on a non-compact open of ℙ¹, which bears on S1's hypothesis and does not exhibit a non-compact scheme X where S2a fails (change 3).

6. **Triviality (item 3).** Surjectivity onto a subsingleton would be trivially true. `nontrivial_holomorphicFunctionCohomology_zero` rules this out on any nonempty X(ℂ), from the constants 0 and 1 in `holomorphicAdditiveSheaf X d` over `⊤`, carried through the equivalence (a `Nontrivial` transfer, insensitive to additivity) and the injective `hypercohomologyMap` of the isomorphism `analyticSheafComplexIntIsoSingle`. On ℙ¹ the instance `complexPoint_projectiveLine_nonempty` comes from upstream's `ComplexPoint.connectedSpace` (a `ConnectedSpace` is nonempty). I tried a ten-line proof of the main theorem without compactness and found none; the hypothesis-free form has no proof route through the posted lemmas. Probe: `Nontrivial (DeRhamHypercohomology X 0)` follows on compact nonempty X(ℂ) by `Function.Surjective.nontrivial` (compiled), so the source is nonzero too.

7. **Item 4.** Not an interface rung; no structure axioms.

8. **Checker (item 5).** `python3 tools/check.py --no-build` after `lake build HodgeLadder.Tests.FunctionsSurjectiveP1` (no-op, 4688 jobs): `ACCEPTED: all checks passed`. All 17 declarations the ledger names print `[Classical.choice, Quot.sound, propext]`. Each is the declaration the ledger means: the 13 general ones in `HodgeLadder.Hodge.FunctionsSurjectiveZero`, the four `HodgeLadder.Tests.*` in `HodgeLadder.Tests.FunctionsSurjectiveP1`.

9. **Ledger module choice (attack 4).** `module` is `HodgeLadder.Tests.FunctionsSurjectiveP1`, the test module, which imports the general module; the checker builds one import line per distinct module and runs `#print axioms` on each name, so all 17 names resolve. Precedent: `compact-holomorphic-locally-constant` (`HodgeLadder.Tests.CompactHolomorphicP1`, general lemmas in `HodgeLadder.Hodge.CompactHolomorphic`), `elliptic-square-witness` and `elliptic-coordinate-functions` (Tests modules). The note and the roadmap row name the general module. Consistent; no change.

10. **Stale notes (attack 5).** `HodgeLadder/Hodge/FilteredOneInjective.lean` lines 15 to 17 and the `filtered-one-injective` ledger note both call S2a open. `python3 tools/pinwalk.py --hubs` lists no `HodgeLadder.Hodge.FilteredOneInjective` (frozen threshold 83 downstream); its downstream is `HodgeLadder.Tests.PointFunctionsSurjective`, `HodgeLadder.Hodge.FunctionsSurjectiveZero` and the P1 test. A docstring edit is allowed (changes 1 and 2).

11. **Gaps row (attack 6).** Category "De Rham complex and holomorphic forms", layer 7, matching `python3 tools/pinwalk.py` (7 for `HodgeLadder.Hodge.FunctionsSurjectiveZero`), placed between the layer-6 and layer-17 rows. The bump note names the right files (upstream `Definitions/AlgebraicGeometry/Cohomology/GlobalSections.lean`, the port's `AnalyticSheafCohomologyExt.lean` and `HolomorphicHodgeProjection.lean`). The row omits `hypercohomologyZeroEquivGlobalSections_apply` (an `rfl` unfolding); harmless.

12. **Conventions and signs (item 6, attack 7).** No sign or normalization enters. The conventions the proof touches: (a) evaluation at the constant section `1` in upstream's `integerConstantHomAddEquivGlobalSections` (Hom(ℤ_X, F) ≃+ Γ(F)); (b) the port's ℍⁿ(F[0]) ≃ Extⁿ(ℤ, F), composition with the canonical `extendSingleIso` on both sides; (c) the degree-zero placement `singleFunctor _ 0` and `embeddingUpNat`. A choice of generator −1 in (a) would compose the equivalence with negation on Γ(F), which commutes with every sheaf map and so leaves the naturality square and the surjectivity unchanged; the rung is a surjectivity statement and insensitive to it. No row in `docs/conventions.md` is needed; the first-filtration triangle row (line 88) covers the corollary through `filtered-one-injective`, which uses only δ = 0.

13. **Equality first (item 7).** The rung is a surjectivity, a step toward the identity F¹H¹_dR = Γ(Ω¹) on a compact curve (S6 `curve-hodge-filtration-section` via S3 `curve-one-form-class`, both open). The one equality in the file, `constantsToHolomorphicDeRhamComplexInt_comp_toFunctionsComplexInt`, is exact, with no scalar.

14. **Non-vacuity (item 7b).** Smallest test that fails if the statement were trivially true: `HodgeLadder.Tests.nontrivial_holomorphicFunctionCohomology_projectiveLine : Nontrivial (Hypercohomology projectiveLine (holomorphicFunctionComplexInt projectiveLine (dim projectiveLine.left)) 0)`. It exists and is checked.

15. **Pin drift (item 8).** Checked at the current pin; no drift to diff.

## Required changes

1. `HodgeLadder/Hodge/FilteredOneInjective.lean`, module docstring, replace

   ```
   compact `X(ℂ)` of positive dimension, sub-rung S2a of `elliptic-curve-holomorphic-form`
   (`de-rham-functions-surjective-zero`, open) is to supply it.
   ```

   with

   ```
   compact `X(ℂ)`, sub-rung S2a of `elliptic-curve-holomorphic-form`
   (`de-rham-functions-surjective-zero`, checked) supplies it:
   `HodgeLadder.filteredToDeRhamCohomology_one_one_injective_of_compact` in
   `HodgeLadder.Hodge.FunctionsSurjectiveZero`.
   ```

   The preceding line ends "On a"; keep it. The sentence then reads "On a compact `X(ℂ)`, sub-rung S2a ... supplies it: ...".

2. `ledger/ladder.json`, rung `filtered-one-injective`, `note`: replace `In positive dimension S2a de-rham-functions-surjective-zero (open) supplies it on compact X(ℂ).` with `On compact X(ℂ) S2a de-rham-functions-surjective-zero (checked) supplies it: filteredToDeRhamCohomology_one_one_injective_of_compact (HodgeLadder.Hodge.FunctionsSurjectiveZero).`

3. `HodgeLadder/Tests/FunctionsSurjectiveP1.lean`, module docstring, replace

   ```
   projection is an isomorphism of complexes. Compactness is load-bearing for the general result:
   `projectiveLine_exists_nonconstant_section` gives a nonconstant holomorphic function on a
   non-compact open of `ℙ¹`.
   ```

   with

   ```
   projection is an isomorphism of complexes. Compactness is load-bearing for the general result:
   on `𝔸¹`, `ℍ⁰(𝒪[0])` is the group of entire functions and the image of `H_dR^0` is the
   constants, so the coordinate is not hit (by hand, not formalized). For sub-rung S1,
   `projectiveLine_exists_nonconstant_section` gives a nonconstant holomorphic function on a
   non-compact open of `ℙ¹`.
   ```

## Optional

O1. Additive form of the identification, for consumers. Compiled in a scratch file against the branch (after `import HodgeLadder.Hodge.FunctionsSurjectiveZero`, same `open`s as the module):

```lean
/-- `ℍ⁰(X; F[0]) ≃+ Γ(X(ℂ), F)`: `hypercohomologyZeroEquivGlobalSections` as an isomorphism of
abelian groups (the port's `analyticSheafCohomologyAddEquivExt`, Mathlib's
`Abelian.Ext.addEquiv₀`, upstream's `integerConstantHomAddEquivGlobalSections`). -/
def hypercohomologyZeroAddEquivGlobalSections (F : AnalyticAdditiveSheaf X) :
    Hypercohomology X (analyticSheafComplexInt X F) 0 ≃+ F.presheaf.obj (op ⊤) :=
  letI : AddCommGroup ((TopCat.Sheaf.constantFunctor ↧(ComplexPoint X)).obj
      (AddCommGrpCat.of ℤ) ⟶ F) :=
    (inferInstance : Preadditive (TopCat.Sheaf AddCommGrpCat ↧(ComplexPoint X))).homGroup _ _
  (analyticSheafCohomologyAddEquivExt X F 0).trans <| Abelian.Ext.addEquiv₀.trans
    (TopCat.Sheaf.integerConstantHomAddEquivGlobalSections F)

/-- The additive form has the posted equivalence as its underlying bijection. -/
theorem hypercohomologyZeroAddEquivGlobalSections_toEquiv (F : AnalyticAdditiveSheaf X) :
    (hypercohomologyZeroAddEquivGlobalSections X F).toEquiv =
      hypercohomologyZeroEquivGlobalSections X F := rfl
```

O2. Add to the P1 test, inside `namespace HodgeLadder.Tests` (where the `IsIntegral projectiveLine.left` instance resolves; outside it the instance search fails), compiled:

```lean
/-- `H_dR^0(ℙ¹)` has two distinct classes, the preimages of the constants `0` and `1`. -/
theorem nontrivial_deRhamHypercohomology_projectiveLine :
    Nontrivial (DeRhamHypercohomology projectiveLine 0) := by
  have := nontrivial_holomorphicFunctionCohomology_projectiveLine
  exact deRhamToHolomorphicFunctionCohomology_projectiveLine_surjective.nontrivial
```

## What was tried

- Ten-line proof of the main theorem with `[CompactSpace (ComplexPoint X)]` dropped: no route; the only surjectivity on `⊤` in the file needs S1.
- Searched for a non-canonical isomorphism in the factorization: the only one is `extendSingleIso` and it is the one inside the port's definition.
- Additivity of the equivalence: compiled O1 with `toEquiv` equal to the posted definition by `rfl`, and `map_add` of the posted equivalence through it.
- `Nontrivial (DeRhamHypercohomology X 0)` on compact nonempty X(ℂ), and the ℙ¹ form of O2: compiled. The ℙ¹ form outside `namespace HodgeLadder.Tests` fails with `failed to synthesize IsIntegral projectiveLine.left`, a scoping fact about the test instances.
- `python3 tools/pinwalk.py --hubs`: `FilteredOneInjective` is a leaf.
- Scratch probe directory deleted after the pass.
