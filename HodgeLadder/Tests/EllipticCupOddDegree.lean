module

public import HodgeLadder.Tests.EllipticCurveTorusData
public import HodgeLadder.Tests.EllipticCurveWitness
public import HodgeLadder.Cup.OddDegree

/-!
# A nonzero product of two classes in `H¹(E; ℚ)` for `y²z = x³ − xz²`

Rung `cup-odd-degree-test` (test for `cup-singular-comparison-absolute`). On the elliptic curve
`E : y²z = x³ − xz²` in `ℙ²` (rung `elliptic-curve-witness`: integral, smooth, projective, of
dimension one), rung `elliptic-curve-torus-data` supplies a torus `T : ℝ × ℝ → E(ℂ)` of period `1`
in each variable and nowhere vanishing angle functions `g₁ g₂ : E(ℂ) → ℂ` with
`g₁ (T (s, t)) = exp (2πi s)` and `g₂ (T (s, t)) = exp (2πi t)`. Rung `cup-odd-degree-transfer`
then gives sheaf classes `x₁ x₂ ∈ H¹(E; ℚ)`, the preimages under upstream's `Ψ` of the winding
classes of `g₁` and `g₂`, with

  `⟨Ψ (x₁ ∪ x₂), T⟩ = −1`, `⟨Ψ (x₂ ∪ x₁), T⟩ = 1`,

so `x₁ ∪ x₂ ≠ 0` and `x₁ ∪ x₂ ≠ x₂ ∪ x₁`. The cup product is the Yoneda product of rung
`cup-product`. The file mirrors the affine companion `cup-odd-degree-gm2`
(`HodgeLadder/Tests/OddDegreeTorus.lean`) on a smooth projective curve; the Lean text names no
genus, and `H¹(E; ℚ) ≠ 0` on a smooth projective curve is the positive-genus condition.

## Sign

The value `−1` is `(−1)^{1·1}` of `cup_singular_comparison` together with the index order
`g₁ ↔ coordinate 0 ↔ ω₁` of the torus data (row "Torus data on E" of `docs/conventions.md`);
swapping `g₁` and `g₂` gives `+1` (`elliptic_torusEval_cup_swap`). The nonvanishing results depend
on neither.

## Main results

* `HodgeLadder.Tests.elliptic_torusEval_cup`, `HodgeLadder.Tests.elliptic_torusEval_cup_swap`:
  the pairings `−1` and `1`.
* `HodgeLadder.Tests.elliptic_cup_ne_zero`, `HodgeLadder.Tests.elliptic_exists_cup_ne_zero`:
  a nonzero product of two classes in `H¹(E; ℚ)`.
* `HodgeLadder.Tests.elliptic_cup_swap_ne`: `x₂ ∪ x₁ ≠ x₁ ∪ x₂`.
* `HodgeLadder.Tests.elliptic_not_comparison_plus`: the comparison without its sign is false on
  `E`.
* `HodgeLadder.Tests.elliptic_cup_odd_degree`: the rung as one `Prop`, with `E` projective of
  dimension one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry ComplexPoint HodgeLadder.Cup ChernWinding

namespace HodgeLadder.Tests

open HodgeLadder.Weierstrass

/-- Every open subset of `E(ℂ)` is paracompact (`ellipticCurve_openParacompactSpace`), as a local
instance for upstream's comparison `Ψ` and the transfer theorems. -/
local instance : ∀ U : TopologicalSpace.Opens (ComplexPoint ellipticCurve), ParacompactSpace U :=
  ellipticCurve_openParacompactSpace

/-- **On `E`, `⟨Ψ (x₁ ∪ x₂), T⟩ = −1`.** -/
theorem elliptic_torusEval_cup :
    torusEval (Y := TopCat.of (ComplexPoint ellipticCurve)) ellipticTorusMap_one_left
      ellipticTorusMap_one_right
      (AlgebraicGeometry.ComplexPoint.rationalCohomologyAddEquivSingularCohomology ellipticCurve 2
        (cup (sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero)
          (sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero) 2 rfl)) =
      -1 :=
  torusEval_cup_sheafWinding _ _ _ _ _ _ ellipticAngleOne_torusMap ellipticAngleTwo_torusMap

/-- **On `E`, `⟨Ψ (x₂ ∪ x₁), T⟩ = 1`.** -/
theorem elliptic_torusEval_cup_swap :
    torusEval (Y := TopCat.of (ComplexPoint ellipticCurve)) ellipticTorusMap_one_left
      ellipticTorusMap_one_right
      (AlgebraicGeometry.ComplexPoint.rationalCohomologyAddEquivSingularCohomology ellipticCurve 2
        (cup (sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero)
          (sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero) 2 rfl)) =
      1 :=
  torusEval_cup_sheafWinding_swap _ _ _ _ _ _ ellipticAngleOne_torusMap ellipticAngleTwo_torusMap

/-- **On `E`, a nonzero product of two classes in `H¹(X; ℚ)`.** -/
theorem elliptic_cup_ne_zero :
    cup (sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero)
      (sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero) 2 rfl ≠ 0 :=
  cup_sheafWinding_ne_zero ellipticTorusMap_one_left ellipticTorusMap_one_right _ _ _ _
    ellipticAngleOne_torusMap ellipticAngleTwo_torusMap

/-- **`E` has two classes in `H¹(X; ℚ)` with nonzero product**, in the form of the rung. -/
theorem elliptic_exists_cup_ne_zero : ∃ x y : H^1(ellipticCurve; ℚ), cup x y 2 rfl ≠ 0 :=
  ⟨_, _, elliptic_cup_ne_zero⟩

/-- **On `E`, the two orders differ**: `x₂ ∪ x₁ ≠ x₁ ∪ x₂`. -/
theorem elliptic_cup_swap_ne :
    cup (sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero)
        (sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero) 2 rfl ≠
      cup (sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero)
        (sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero) 2 rfl :=
  cup_sheafWinding_swap_ne ellipticTorusMap_one_left ellipticTorusMap_one_right _ _ _ _
    ellipticAngleOne_torusMap ellipticAngleTwo_torusMap

/-- **The comparison without its sign is false on `E`**: no equation
`Ψ (x ∪ y) = cupSing (Ψ x) (Ψ y)` holds for all degree-one classes. With it,
`cup_singular_comparison_swap` would give `Ψ (x₁ ∪ x₂) = Ψ (x₂ ∪ x₁)`, while the torus cycle
takes the values `-1` and `1` on them. -/
theorem elliptic_not_comparison_plus :
    ¬ ∀ x y : H^1(ellipticCurve; ℚ),
      AlgebraicGeometry.ComplexPoint.rationalCohomologyAddEquivSingularCohomology ellipticCurve 2
          (cup x y 2 rfl) =
        cupSing (TopCat.of (ComplexPoint ellipticCurve))
          (AlgebraicGeometry.ComplexPoint.rationalCohomologyAddEquivSingularCohomology
            ellipticCurve 1 x)
          (AlgebraicGeometry.ComplexPoint.rationalCohomologyAddEquivSingularCohomology
            ellipticCurve 1 y)
          2 rfl := by
  intro h
  have e1 := elliptic_torusEval_cup
  have e2 := elliptic_torusEval_cup_swap
  rw [cup_singular_comparison_swap (p := 1) (q := 1) (n := 2) ellipticCurve _ _
    (show 1 + 1 = 2 from rfl), ← h] at e1
  rw [e1] at e2
  norm_num at e2

/-- **Rung `cup-odd-degree-test`** as one `Prop`: `E` is projective over `Spec ℂ` of dimension
one, and two classes in `H¹(E; ℚ)` have nonzero product. -/
theorem elliptic_cup_odd_degree :
    IsProjective ellipticCurve.hom ∧ TopologicalSpace.dim ellipticCurve.left = 1 ∧
      ∃ x y : H^1(ellipticCurve; ℚ), cup x y 2 rfl ≠ 0 :=
  ⟨inferInstance, dim_ellipticCurve, elliptic_exists_cup_ne_zero⟩

end HodgeLadder.Tests
