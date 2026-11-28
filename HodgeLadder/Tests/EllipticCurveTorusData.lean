module

public import HodgeLadder.Tests.EllipticCurveUniformization
public import HodgeLadder.Tests.EllipticQuotientTorus
public import LefschetzPort.AlgebraicGeometry.ChernWindingCochain
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircle
public import HodgeLadder.Cup.OddDegree
public import HodgeLadder.Tests.EllipticCurveWitness

/-!
# Torus data on `E(ℂ)` for `y²z = x³ − xz²`

Rung `elliptic-curve-torus-data` (node C4 of `docs/notes/2026-11-27-t1-plan.md`). Let
`Φ : ℂ ⧸ Λ ≃ₜ E(ℂ)` be the uniformization (rung `elliptic-curve-uniformization`) and
`ψ : ℂ ⧸ Λ ≃ₜ T²` the coordinate homeomorphism `mk z ↦ (Re z / c, Im z / c)` (rung
`elliptic-quotient-torus`), for `Λ = cℤ[i]` with basis `(ω₁, ω₂) = (c, ic)` and `c > 0` real.

* The torus `T : ℝ × ℝ → E(ℂ)` is `(s, t) ↦ Φ (ψ⁻¹ (s, t))`, so `T (s, t) = Φ (mk (sc + t·ic))`
  (`ellipticTorusMap_apply`). Period `1` in each variable holds because `(1 : ℝ / ℤ) = 0`.
* The angle functions are `gₖ = θₖ ∘ ψ ∘ Φ⁻¹` with `θ (x) = exp (2πi x)` on `ℝ / ℤ`
  (Mathlib's `AddCircle.toCircle`); on `Φ (mk z)` they read `exp (2πi Re z / c)` and
  `exp (2πi Im z / c)` (`ellipticAngleOne_mk`, `ellipticAngleTwo_mk`). They take values on the unit
  circle, so they vanish nowhere.
* Along `T`, `g₁ (T (s, t)) = exp (2πi s)` and `g₂ (T (s, t)) = exp (2πi t)` with
  `2πi = twoPiI`, exactly the hypotheses `h₁`, `h₂` of `HodgeLadder.Cup.torusEval_cup_sheafWinding`
  (rung `cup-odd-degree-transfer`).

## Sign

The angle characters carry `exp (+2πi s)`, the orientation `cup-odd-degree-transfer` asks for;
`AddCircle.toCircle` on `ℝ / ℤ` is `x ↦ Circle.exp (2π x)`, and `Circle.exp u = exp (u i)`.
Tests: `g₁ (T (1/2, 0)) = −1` (`ellipticAngleOne_torusMap_half`) and `g₁ (T (1/4, 0)) = i`,
`g₂ (T (0, 1/4)) = i` (`ellipticAngleOne_torusMap_quarter`, `ellipticAngleTwo_torusMap_quarter`);
the conjugate characters give `−i` at the quarter points.

## Main definitions

* `HodgeLadder.Tests.ellipticTorusMap`: `T : C(ℝ × ℝ, E(ℂ))`.
* `HodgeLadder.Tests.ellipticAngleOne`, `HodgeLadder.Tests.ellipticAngleTwo`: `g₁, g₂ : C(E(ℂ), ℂ)`.
* `HodgeLadder.Tests.ellipticTorusHomeo`: `h = ψ ∘ Φ⁻¹ : E(ℂ) ≃ₜ T²`, typed for
  `HodgeLadder.Torus.homeoWinding`.

## Main results

* `HodgeLadder.Tests.ellipticTorusMap_one_left`, `ellipticTorusMap_one_right`: period `1`.
* `HodgeLadder.Tests.ellipticAngleOne_ne_zero`, `ellipticAngleTwo_ne_zero`.
* `HodgeLadder.Tests.ellipticAngleOne_torusMap`, `ellipticAngleTwo_torusMap`: `gₖ ∘ T` are the
  angle characters `exp (2πi s)`, `exp (2πi t)`.
* `HodgeLadder.Tests.elliptic_curve_torus_data`: the rung statement as one `Prop`.
* `HodgeLadder.Tests.unitAngle_eq_fourier_one`: `θ` is Mathlib's `fourier 1`.
* `HodgeLadder.Tests.ellipticAngleOne_eq_coordChar`, `ellipticAngleTwo_eq_coordChar`: `gₖ` is
  `Torus.coordChar k ∘ h`, by `rfl`.
* `HodgeLadder.Tests.rationalCohomology_sheafWindingClass_angleOne`, `..._angleTwo`: `Ψ` sends the
  sheaf winding class of `gₖ` to `Torus.homeoWinding h k`, so the classes of
  `cup-odd-degree-transfer` and of rung `elliptic-curve-cohomology` agree, with `g₁ ↔ index 0`.
* Tests: `ellipticTorusMap_zero` (`T (0, 0) = O`), `ellipticAngleOne_torusMap_half`, and the
  sign tests `ellipticAngleOne_torusMap_quarter`, `ellipticAngleTwo_torusMap_quarter`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry ChernWinding

namespace HodgeLadder.Tests

open HodgeLadder.Weierstrass

/-- The angle character `θ (x) = exp (2πi x)` on `ℝ / ℤ`, as a continuous map to `ℂ`. -/
def unitAngle : C(UnitAddCircle, ℂ) :=
  ⟨fun x => ((AddCircle.toCircle x : Circle) : ℂ),
    continuous_subtype_val.comp AddCircle.continuous_toCircle⟩

/-- `θ (x) = exp (2πi x)` on the class of a real number. -/
theorem unitAngle_coe (x : ℝ) : unitAngle (x : UnitAddCircle) = Complex.exp (twoPiI * (x : ℂ)) := by
  change ((AddCircle.toCircle (x : UnitAddCircle) : Circle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- `θ` vanishes nowhere: its values lie on the unit circle. -/
theorem unitAngle_ne_zero (x : UnitAddCircle) : unitAngle x ≠ 0 :=
  Circle.coe_ne_zero _

/-- `θ` is Mathlib's `fourier 1` on `ℝ / ℤ` (by `fourier_one`; `rfl` fails on `1 • x`). -/
theorem unitAngle_eq_fourier_one : unitAngle = fourier 1 := by
  ext x; exact fourier_one.symm

/-- The map `ψ ∘ Φ⁻¹ : E(ℂ) → T²` to the coordinates in the basis `(c, ic)`. -/
def ellipticCoord : C(ComplexPoint ellipticCurve, UnitAddTorus (Fin 2)) :=
  ⟨fun y => ellipticQuotientTorus (ellipticUniformization.symm y),
    ellipticQuotientTorus.continuous.comp ellipticUniformization.symm.continuous⟩

/-- **The torus** `T : ℝ × ℝ → E(ℂ)`, `(s, t) ↦ Φ (ψ⁻¹ (s, t))`. -/
def ellipticTorusMap : C(ℝ × ℝ, ComplexPoint ellipticCurve) :=
  ⟨fun p => ellipticUniformization
      (ellipticQuotientTorus.symm ![(p.1 : UnitAddCircle), (p.2 : UnitAddCircle)]),
    ellipticUniformization.continuous.comp <| ellipticQuotientTorus.symm.continuous.comp <|
      continuous_pi fun i => by
        fin_cases i
        · exact (AddCircle.continuous_mk' 1).comp continuous_fst
        · exact (AddCircle.continuous_mk' 1).comp continuous_snd⟩

/-- **`T (s, t) = Φ (mk (sc + t·ic))`**, the uniformization on the period parallelogram. -/
theorem ellipticTorusMap_apply (s t : ℝ) :
    ellipticTorusMap (s, t) = ellipticUniformization
      ((s * ellipticScale + t * (Complex.I * ellipticScale) : ℂ) :
        ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) := by
  change ellipticUniformization _ = _
  rw [← ellipticQuotientTorus_mk, Homeomorph.symm_apply_apply]

/-- The coordinates of `T (s, t)` are `(s, t)` in `T²`. -/
theorem ellipticCoord_torusMap (p : ℝ × ℝ) :
    ellipticCoord (ellipticTorusMap p) = ![(p.1 : UnitAddCircle), (p.2 : UnitAddCircle)] := by
  change ellipticQuotientTorus (ellipticUniformization.symm (ellipticUniformization _)) = _
  rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

/-- **`T` has period `1` in the first variable.** -/
theorem ellipticTorusMap_one_left (t : ℝ) : ellipticTorusMap (1, t) = ellipticTorusMap (0, t) := by
  change ellipticUniformization _ = ellipticUniformization _
  congr 2
  ext i; fin_cases i
  · simp [AddCircle.coe_period]
  · rfl

/-- **`T` has period `1` in the second variable.** -/
theorem ellipticTorusMap_one_right (s : ℝ) :
    ellipticTorusMap (s, 1) = ellipticTorusMap (s, 0) := by
  change ellipticUniformization _ = ellipticUniformization _
  congr 2
  ext i; fin_cases i
  · rfl
  · simp [AddCircle.coe_period]

/-- **The first angle function** `g₁ = θ ∘ pr₁ ∘ ψ ∘ Φ⁻¹ : E(ℂ) → ℂ`. -/
def ellipticAngleOne : C(ComplexPoint ellipticCurve, ℂ) :=
  unitAngle.comp ((ContinuousMap.eval (0 : Fin 2)).comp ellipticCoord)

/-- **The second angle function** `g₂ = θ ∘ pr₂ ∘ ψ ∘ Φ⁻¹ : E(ℂ) → ℂ`. -/
def ellipticAngleTwo : C(ComplexPoint ellipticCurve, ℂ) :=
  unitAngle.comp ((ContinuousMap.eval (1 : Fin 2)).comp ellipticCoord)

/-- `g₁` vanishes nowhere. -/
theorem ellipticAngleOne_ne_zero (y : ComplexPoint ellipticCurve) : ellipticAngleOne y ≠ 0 :=
  unitAngle_ne_zero _

/-- `g₂` vanishes nowhere. -/
theorem ellipticAngleTwo_ne_zero (y : ComplexPoint ellipticCurve) : ellipticAngleTwo y ≠ 0 :=
  unitAngle_ne_zero _

/-- `g₁ (Φ (mk z)) = exp (2πi Re z / c)`. -/
theorem ellipticAngleOne_mk (z : ℂ) :
    ellipticAngleOne (ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) =
      Complex.exp (twoPiI * ((z.re / ellipticScale : ℝ) : ℂ)) := by
  change unitAngle (ellipticQuotientTorus (ellipticUniformization.symm
    (ellipticUniformization _)) 0) = _
  rw [Homeomorph.symm_apply_apply, ellipticQuotientTorus_apply_mk, ellipticTorusHom_apply]
  exact unitAngle_coe _

/-- `g₂ (Φ (mk z)) = exp (2πi Im z / c)`. -/
theorem ellipticAngleTwo_mk (z : ℂ) :
    ellipticAngleTwo (ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) =
      Complex.exp (twoPiI * ((z.im / ellipticScale : ℝ) : ℂ)) := by
  change unitAngle (ellipticQuotientTorus (ellipticUniformization.symm
    (ellipticUniformization _)) 1) = _
  rw [Homeomorph.symm_apply_apply, ellipticQuotientTorus_apply_mk, ellipticTorusHom_apply]
  exact unitAngle_coe _

/-- **`g₁ (T (s, t)) = exp (2πi s)`**, hypothesis `h₁` of `torusEval_cup_sheafWinding`. -/
theorem ellipticAngleOne_torusMap (p : ℝ × ℝ) :
    ellipticAngleOne (ellipticTorusMap p) = Complex.exp (twoPiI * (p.1 : ℂ)) := by
  change unitAngle (ellipticCoord (ellipticTorusMap p) 0) = _
  rw [ellipticCoord_torusMap]
  exact unitAngle_coe _

/-- **`g₂ (T (s, t)) = exp (2πi t)`**, hypothesis `h₂` of `torusEval_cup_sheafWinding`. -/
theorem ellipticAngleTwo_torusMap (p : ℝ × ℝ) :
    ellipticAngleTwo (ellipticTorusMap p) = Complex.exp (twoPiI * (p.2 : ℂ)) := by
  change unitAngle (ellipticCoord (ellipticTorusMap p) 1) = _
  rw [ellipticCoord_torusMap]
  exact unitAngle_coe _

/-! ### The bridge to the torus winding classes -/

/-- Every open subset of `E(ℂ)` is paracompact (`ellipticCurve_openParacompactSpace`), as a local
instance for upstream's comparison `Ψ`. -/
local instance : ∀ U : TopologicalSpace.Opens (ComplexPoint ellipticCurve), ParacompactSpace U :=
  ellipticCurve_openParacompactSpace

/-- The homeomorphism `h = ψ ∘ Φ⁻¹ : E(ℂ) ≃ₜ T²`, typed for `HodgeLadder.Torus.homeoWinding`. -/
def ellipticTorusHomeo : TopCat.of (ComplexPoint ellipticCurve) ≃ₜ Torus.torus 2 :=
  ellipticUniformization.symm.trans ellipticQuotientTorus

/-- `g₁` is the coordinate character `Torus.coordChar 0` read through `h = ψ ∘ Φ⁻¹`. -/
theorem ellipticAngleOne_eq_coordChar :
    ellipticAngleOne = (Torus.coordChar 0).comp (ellipticTorusHomeo : C(_, Torus.torus 2)) :=
  rfl

/-- `g₂` is the coordinate character `Torus.coordChar 1` read through `h = ψ ∘ Φ⁻¹`. -/
theorem ellipticAngleTwo_eq_coordChar :
    ellipticAngleTwo = (Torus.coordChar 1).comp (ellipticTorusHomeo : C(_, Torus.torus 2)) :=
  rfl

/-- `Ψ` of the sheaf winding class of `g₁` is `homeoWinding h 0`: the classes of
`cup-odd-degree-transfer` and of `HodgeLadder.Torus.homeoWinding` agree, with `g₁ ↔ index 0`. -/
theorem rationalCohomology_sheafWindingClass_angleOne :
    ComplexPoint.rationalCohomologyAddEquivSingularCohomology ellipticCurve 1
        (Cup.sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero) =
      Torus.homeoWinding ellipticTorusHomeo 0 := by
  simp only [Cup.sheafWindingClass, AddEquiv.apply_symm_apply]
  rfl

/-- `Ψ` of the sheaf winding class of `g₂` is `homeoWinding h 1`. -/
theorem rationalCohomology_sheafWindingClass_angleTwo :
    ComplexPoint.rationalCohomologyAddEquivSingularCohomology ellipticCurve 1
        (Cup.sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero) =
      Torus.homeoWinding ellipticTorusHomeo 1 := by
  simp only [Cup.sheafWindingClass, AddEquiv.apply_symm_apply]
  rfl

/-- **Rung `elliptic-curve-torus-data`** as one `Prop`: a continuous `T : ℝ × ℝ → E(ℂ)` of
period `1` in each variable and continuous nowhere vanishing `g₁ g₂ : E(ℂ) → ℂ` with
`g₁ (T (s, t)) = exp (2πi s)` and `g₂ (T (s, t)) = exp (2πi t)`, the hypotheses
`hT₁ hT₂ hg₁ hg₂ h₁ h₂` of `HodgeLadder.Cup.torusEval_cup_sheafWinding`. -/
theorem elliptic_curve_torus_data :
    ∃ (T : C(ℝ × ℝ, ComplexPoint ellipticCurve)) (g₁ g₂ : C(ComplexPoint ellipticCurve, ℂ)),
      (∀ t, T (1, t) = T (0, t)) ∧ (∀ s, T (s, 1) = T (s, 0)) ∧
      (∀ y, g₁ y ≠ 0) ∧ (∀ y, g₂ y ≠ 0) ∧
      (∀ p, g₁ (T p) = Complex.exp (twoPiI * (p.1 : ℂ))) ∧
      (∀ p, g₂ (T p) = Complex.exp (twoPiI * (p.2 : ℂ))) :=
  ⟨ellipticTorusMap, ellipticAngleOne, ellipticAngleTwo, ellipticTorusMap_one_left,
    ellipticTorusMap_one_right, ellipticAngleOne_ne_zero, ellipticAngleTwo_ne_zero,
    ellipticAngleOne_torusMap, ellipticAngleTwo_torusMap⟩

/-! ### Tests -/

/-- Test: `T (0, 0) = Φ 0 = O`, the point at infinity. -/
theorem ellipticTorusMap_zero : ellipticTorusMap (0, 0) = ellipticCurveInfinity := by
  rw [ellipticTorusMap_apply, ← ellipticUniformization_zero]
  congr 1
  simp

/-- Test: `g₁ (T (1/2, 0)) = exp (πi) = −1`, the normalization `2π` of the angle (with `π` in
place of `2π` the value would be `i`). -/
theorem ellipticAngleOne_torusMap_half : ellipticAngleOne (ellipticTorusMap (1 / 2, 0)) = -1 := by
  rw [ellipticAngleOne_torusMap]
  have : twoPiI * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

/-- Sign test: `g₁ (T (1/4, 0)) = exp (πi/2) = i`. The conjugate character `exp (−2πi s)` gives
`−i` here, so this pins the orientation `exp (+2πi s)` that `cup-odd-degree-transfer` asks for. -/
theorem ellipticAngleOne_torusMap_quarter :
    ellipticAngleOne (ellipticTorusMap (1 / 4, 0)) = Complex.I := by
  rw [ellipticAngleOne_torusMap]
  have : twoPiI * ((1 / 4 : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]

/-- Sign test: `g₂ (T (0, 1/4)) = i`, the orientation of the second character. -/
theorem ellipticAngleTwo_torusMap_quarter :
    ellipticAngleTwo (ellipticTorusMap (0, 1 / 4)) = Complex.I := by
  rw [ellipticAngleTwo_torusMap]
  have : twoPiI * ((1 / 4 : ℝ) : ℂ) = Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]

end HodgeLadder.Tests
