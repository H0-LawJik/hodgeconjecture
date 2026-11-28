module

public import HodgeLadder.General.SmoothRelativeDimension
public import HodgeLadder.Tests.P1p1Witness

/-!
# Relative dimension of the projection ℙ¹ × ℙ¹ ⟶ ℙ¹

Non-vacuity test of rung `smooth-relative-dimension`: `smoothOfRelativeDimension_sub` at
`pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹` (base change of `ℙ¹ ⟶ Spec ℂ`, hence smooth) gives relative dimension
`2 - 1 = 1`, and at the identity of ℙ¹ relative dimension `1 - 1 = 0`. The negative test
`not_smoothOfRelativeDimension_zero_prodFst_p1p1` shows the value `2 - 1` is the only one, so the
class in the positive test carries content.

## Main results

* `HodgeLadder.Tests.smooth_prodFst_p1p1`
* `HodgeLadder.Tests.smoothOfRelativeDimension_prodFst_p1p1`,
  `HodgeLadder.Tests.smoothOfRelativeDimension_id_projectiveLine`
* `HodgeLadder.Tests.not_smoothOfRelativeDimension_zero_prodFst_p1p1`
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeLadder.Tests

/-- The first projection `ℙ¹ × ℙ¹ ⟶ ℙ¹` is smooth: a base change of `ℙ¹ ⟶ Spec ℂ`. -/
theorem smooth_prodFst_p1p1 : Smooth (prod.fst : p1p1 ⟶ projectiveLine).left :=
  MorphismProperty.of_isPullback (P := @Smooth)
    (ComplexPointProd.isPullback_prod projectiveLine projectiveLine).flip inferInstance

/-- `smoothOfRelativeDimension_sub` at `pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹`: `1 ≤ 2` and the projection is smooth
of relative dimension `2 - 1`. -/
theorem smoothOfRelativeDimension_prodFst_p1p1 :
    1 ≤ 2 ∧ SmoothOfRelativeDimension (2 - 1) (prod.fst : p1p1 ⟶ projectiveLine).left :=
  have := smooth_prodFst_p1p1
  smoothOfRelativeDimension_sub (d := 1) (d' := 2) (prod.fst : p1p1 ⟶ projectiveLine)

/-- `smoothOfRelativeDimension_sub` at the identity of ℙ¹: relative dimension `1 - 1`. -/
theorem smoothOfRelativeDimension_id_projectiveLine :
    1 ≤ 1 ∧ SmoothOfRelativeDimension (1 - 1) (𝟙 projectiveLine : projectiveLine ⟶ _).left :=
  smoothOfRelativeDimension_sub (d := 1) (d' := 1) (𝟙 projectiveLine)

/-- The projection `ℙ¹ × ℙ¹ ⟶ ℙ¹` is not smooth of relative dimension `0`: the value `2 - 1` of
`smoothOfRelativeDimension_prodFst_p1p1` is the only one. -/
theorem not_smoothOfRelativeDimension_zero_prodFst_p1p1 :
    ¬ SmoothOfRelativeDimension 0 (prod.fst : p1p1 ⟶ projectiveLine).left := by
  intro h
  have hc : SmoothOfRelativeDimension (0 + 1)
      ((prod.fst : p1p1 ⟶ projectiveLine).left ≫ projectiveLine.hom) := inferInstance
  rw [Over.w] at hc
  have e₁ := SmoothOfRelativeDimension.dim_eq p1p1.hom (0 + 1)
  have e₂ := SmoothOfRelativeDimension.dim_eq p1p1.hom 2
  omega

end HodgeLadder.Tests
