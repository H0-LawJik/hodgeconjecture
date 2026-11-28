module

public import HodgeLadder.General.SingleComplex
public import HodgeLadder.Hodge.FunctionsSurjectiveZero
public import HodgeLadder.Hodge.RationalHypercohomology

/-!
# On a curve, global holomorphic one-forms are `ℍ¹(X; F¹Ω^•)`

Sub-rung S3 of `elliptic-curve-holomorphic-form` (rung `curve-one-form-class`). Let `X` be a
smooth integral complex scheme with `dim X.left = 1`, taken as a hypothesis `hX` so that
upstream's sheaves keep the dimension `dim X.left` and no cast enters. Upstream's
`F¹Ω^• = Ω^•.stupidTrunc (embeddingUpIntGE 1)` has terms `Ω^q` for `q ≥ 1` and zero below; on a
curve `Ω^q = 0` for `q ≥ 2` (upstream's `holomorphicDeRhamComplexInt_isZero_X_of_lt`). So
`F¹Ω^•` is `Ω¹` placed in degree one, and
`ℍ¹(X; F¹Ω^•) = ℍ¹(X; Ω¹[-1]) = ℍ⁰(X; Ω¹[0]) = Γ(X(ℂ), Ω¹)`.

The construction has four steps, each an additive bijection.

1. `hypercohomologyZeroAddEquivGlobalSections` (rung `de-rham-functions-surjective-zero`):
   `ℍ⁰(X; F[0]) ≃+ Γ(X(ℂ), F)` for the port's extended degree-zero complex, then the port's
   `analyticSheafComplexIntIsoSingle` to Mathlib's single complex.
2. `hypercohomologySingleShiftAddEquiv`: `ℍ⁰(X; F[0]) ≃+ ℍ¹(X; F[-1])`, postcomposition in the
   derived category with Mathlib's shift isomorphism of single functors.
3. `hodgeFilteredDeRhamComplexOneIsoSingle`: `F¹Ω^• ≅ Ω¹[-1]` on a curve, from
   `cochainIsoSingleOfIsZero` and the identification of the degree-one term.
4. `curveOneFormAddEquiv`: the composite `Γ(X(ℂ), Ω¹) ≃+ ℍ¹(X; F¹Ω^•)`; `curveOneFormClass` is
   its additive map, injective (`curveOneFormClass_injective`) and onto.

**Signs.** None. Every step is an identity in components: the isomorphism to the single complex
is `mkHomToSingle (𝟙 _)`, the degree-one term is `stupidTruncXIso` then `extendXIso`, and Mathlib's
shift `(single 1 A)[1] ≅ single 0 A` is `eqToHom` in degree zero
(`singleFunctors_shiftIso_one_zero_hom_f_zero`, by `rfl`). The derived-category form of the shift
is `Q` of that isomorphism followed by `Q.commShiftIso 1` (`singleShiftZeroOneIso_hom`). The sign
`(−1)^n` of Mathlib's shifted differentials does not enter, since single complexes have zero
differential.

## Main definitions

* `HodgeLadder.singleShiftZeroOneIso`, `HodgeLadder.hypercohomologySingleShiftAddEquiv`
* `HodgeLadder.hodgeFilteredDeRhamComplexOneXOneIso`,
  `HodgeLadder.hodgeFilteredDeRhamComplexOneIsoSingle`
* `HodgeLadder.curveOneFormAddEquiv`, `HodgeLadder.curveOneFormClass`

## Main results

* `HodgeLadder.singleShiftZeroOneIso_hom`
* `HodgeLadder.isZero_hodgeFilteredDeRhamComplex_one_X`
* `HodgeLadder.curveOneFormClass_apply`, `HodgeLadder.curveOneFormClass_injective`,
  `HodgeLadder.curveOneFormClass_surjective`, `HodgeLadder.curveOneFormClass_ne_zero`
* the general steps `HodgeLadder.cochainIsoSingleOfIsZero` and
  `HodgeLadder.singleFunctors_shiftIso_one_zero_hom_f_zero` are in
  `HodgeLadder.General.SingleComplex`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry ComplexPoint Opposite

namespace HodgeLadder

variable (X : Over (Spec ↧ℂ))

attribute [local instance] HodgeLadder.rhHasDerivedCategory

section Shift

/-- The shift isomorphism `F[0][0] ≅ F[-1][1]` in the derived category, for a sheaf `F`, in the
form used on shifted homs: the zero shift, then the inverse of Mathlib's shift of single
functors `singleFunctors.shiftIso 1 0 1 : (single 1 F)[1] ≅ single 0 F`. -/
def singleShiftZeroOneIso (F : AnalyticAdditiveSheaf X) :
    (DerivedCategory.Q.obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F))⟦(0 : ℤ)⟧ ≅
      (DerivedCategory.Q.obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj F))⟦(1 : ℤ)⟧ :=
  (shiftFunctorZero _ ℤ).app _ ≪≫
    (((DerivedCategory.singleFunctors (AnalyticAdditiveSheaf X)).shiftIso 1 0 1
      (by norm_num)).app F).symm

/-- `singleShiftZeroOneIso` unfolded: the zero shift, then the image under `Q` of the cochain-level
isomorphism `single 0 F ≅ (single 1 F)[1]` (identity in degree zero,
`singleFunctors_shiftIso_one_zero_hom_f_zero`), then the commutation of `Q` with the shift. -/
theorem singleShiftZeroOneIso_hom (F : AnalyticAdditiveSheaf X) :
    (singleShiftZeroOneIso X F).hom =
      (shiftFunctorZero _ ℤ).hom.app _ ≫
        DerivedCategory.Q.map
          (((CochainComplex.singleFunctors (AnalyticAdditiveSheaf X)).shiftIso 1 0 1
            (by norm_num)).inv.app F) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj F) := by
  simp [singleShiftZeroOneIso, DerivedCategory.singleFunctors, SingleFunctors.postcomp]

/-- **The shift `ℍ⁰(X; F[0]) ≃+ ℍ¹(X; F[-1])`** for a sheaf `F`: a class `ℤ[0] → F[0]` in the
derived category is composed with the shift isomorphism `singleShiftZeroOneIso`. -/
def hypercohomologySingleShiftAddEquiv (F : AnalyticAdditiveSheaf X) :
    ℍ^0(X; (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F) ≃+
      ℍ^1(X; (HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj F) :=
  (hyperAddEquiv X _ 0).trans <|
    (isoPostcompAddEquiv (singleShiftZeroOneIso X F)).trans
      (hyperAddEquiv X _ 1).symm

end Shift

variable [IsIntegral X.left] [Smooth X.hom]

/-- On a curve, the terms of `F¹Ω^•` vanish outside degree one. -/
theorem isZero_hodgeFilteredDeRhamComplex_one_X (hX : dim X.left = 1) (i : ℤ) (hi : i ≠ 1) :
    IsZero ((hodgeFilteredDeRhamComplex X 1).X i) := by
  by_cases h : i < 1
  · exact HomologicalComplex.isZero_stupidTrunc_X _ _ _ (fun n => by
      change 1 + (n : ℤ) ≠ i
      omega)
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, (ComplexShape.embeddingUpIntGE 1).f n = i :=
      ⟨(i - 1).toNat, by change 1 + ((i - 1).toNat : ℤ) = i; omega⟩
    exact (holomorphicDeRhamComplexInt_isZero_X_of_lt X i (by rw [hX]; push_cast; omega)).of_iso
      (HomologicalComplex.stupidTruncXIso _ _ hn)

/-- The degree-one term of `F¹Ω^•` is upstream's sheaf of holomorphic one-forms. -/
def hodgeFilteredDeRhamComplexOneXOneIso :
    (hodgeFilteredDeRhamComplex X 1).X 1 ≅ holomorphicDeRhamSheaf X (dim X.left) 1 :=
  HomologicalComplex.stupidTruncXIso _ _ (i := 0) rfl ≪≫
    (holomorphicDeRhamComplex X (dim X.left)).extendXIso ComplexShape.embeddingUpNat (i := 1) rfl

/-- **On a curve, `F¹Ω^•` is `Ω¹` placed in degree one.** -/
def hodgeFilteredDeRhamComplexOneIsoSingle (hX : dim X.left = 1) :
    hodgeFilteredDeRhamComplex X 1 ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj
        (holomorphicDeRhamSheaf X (dim X.left) 1) :=
  cochainIsoSingleOfIsZero _ 1 (isZero_hodgeFilteredDeRhamComplex_one_X X hX) ≪≫
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 1).mapIso
      (hodgeFilteredDeRhamComplexOneXOneIso X)

/-- **On a curve, `Γ(X(ℂ), Ω¹) ≃+ ℍ¹(X; F¹Ω^•)`**: upstream's global sections of `Ω¹` are
`ℍ⁰(X; Ω¹[0])` (`hypercohomologyZeroAddEquivGlobalSections`), which the
shift identifies with `ℍ¹(X; Ω¹[-1])` (`hypercohomologySingleShiftAddEquiv`), and on a curve
`F¹Ω^• ≅ Ω¹[-1]` (`hodgeFilteredDeRhamComplexOneIsoSingle`). -/
def curveOneFormAddEquiv (hX : dim X.left = 1) :
    (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤) ≃+
      FilteredDeRhamHypercohomology X 1 1 :=
  (hypercohomologyZeroAddEquivGlobalSections X _).symm.trans <|
    (hypercohomologyMapIso X (analyticSheafComplexIntIsoSingle X _) 0).trans <|
      (hypercohomologySingleShiftAddEquiv X _).trans
        (hypercohomologyMapIso X (hodgeFilteredDeRhamComplexOneIsoSingle X hX).symm 1)

/-- **The class of a global holomorphic one-form on a curve** in `ℍ¹(X; F¹Ω^•)` (sub-rung S3 of
`elliptic-curve-holomorphic-form`): the additive map underlying `curveOneFormAddEquiv`. The
dimension enters as the hypothesis `hX : dim X.left = 1`, so the source is upstream's
`Γ(X(ℂ), Ω¹)` for the dimension `dim X.left` without a cast. -/
def curveOneFormClass (hX : dim X.left = 1) :
    (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤) →+
      FilteredDeRhamHypercohomology X 1 1 :=
  (curveOneFormAddEquiv X hX).toAddMonoidHom

/-- `curveOneFormClass` is the additive bijection `curveOneFormAddEquiv`. -/
theorem curveOneFormClass_apply (hX : dim X.left = 1)
    (s : (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤)) :
    curveOneFormClass X hX s = curveOneFormAddEquiv X hX s := rfl

/-- **`Γ(X(ℂ), Ω¹) → ℍ¹(X; F¹Ω^•)` is injective on a curve.** -/
theorem curveOneFormClass_injective (hX : dim X.left = 1) :
    Function.Injective (curveOneFormClass X hX) :=
  (curveOneFormAddEquiv X hX).injective

/-- `Γ(X(ℂ), Ω¹) → ℍ¹(X; F¹Ω^•)` is onto on a curve: every class of `ℍ¹(X; F¹Ω^•)` comes from a
global holomorphic one-form. -/
theorem curveOneFormClass_surjective (hX : dim X.left = 1) :
    Function.Surjective (curveOneFormClass X hX) :=
  (curveOneFormAddEquiv X hX).surjective

/-- A nonzero global one-form on a curve has a nonzero class in `ℍ¹(X; F¹Ω^•)`. -/
theorem curveOneFormClass_ne_zero (hX : dim X.left = 1)
    {s : (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤)} (hs : s ≠ 0) :
    curveOneFormClass X hX s ≠ 0 :=
  fun h => hs ((curveOneFormClass_injective X hX) (h.trans (map_zero _).symm))

end HodgeLadder
