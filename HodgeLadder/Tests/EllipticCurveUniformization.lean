module

public import HodgeLadder.Period.Quotient
public import HodgeLadder.Tests.EllipticCurveCMPoints
public import HodgeLadder.Tests.EllipticCurveWitness
public import HodgeLadder.Tests.EllipticUniformizationBijective
public import HodgeLadder.Tests.EllipticUniformizationContinuous

/-!
# The uniformization `ℂ ⧸ Λ ≃ₜ E(ℂ)` of `y²z = x³ − xz²`

Let `c > 0` be `HodgeLadder.Weierstrass.ellipticScale` and `Λ = cℤ[i]` the lattice of the period
pair `(c, ic)` of `HodgeLadder.Weierstrass.ellipticPeriods`, on which `g₂ = 4` and `g₃ = 0`. The
descended uniformization `Φ̄ = HodgeLadder.Tests.uniformizationQuot : ℂ ⧸ Λ → E(ℂ)` (the point at
infinity `O = [0 : 1 : 0]` on `Λ`, `[℘ z : ℘′ z / 2 : 1]` off `Λ`) is a continuous bijection from
a compact space to a Hausdorff space, hence a homeomorphism, and it intertwines multiplication by
`i` on `ℂ ⧸ Λ` with the automorphism `[i] = ellipticI`, `(x, y) ↦ (−x, iy)`. This is rung
`elliptic-curve-uniformization` (`docs/sketches/elliptic-curve-uniformization.md`), assembled
from its seven sub-rungs.

* Homeomorphism: `Continuous.homeoOfEquivCompactToT2` on `Φ̄`, with compactness of `ℂ ⧸ Λ` from
  `HodgeLadder.Period.compactSpace_quotient`, `T2Space` of `E(ℂ)` from
  `HodgeLadder.Tests.ellipticCurve_t2Space`, bijectivity from `uniformizationQuot_injective` and
  `uniformizationQuot_surjective`, continuity from `continuous_uniformizationQuot`.
* CM identity `Φ (i z) = [i] (Φ z)`: on `Λ` both sides are `O` (`Λ` is stable under `i`, and
  `[i]` fixes `O`); off `Λ`, `℘ (i z) = −℘ z` and `℘′ (i z) = i ℘′ z` (weights `−2` and `−3` at
  `i`) against `[i] (x, y) = (−x, iy)` (`affinePoint_comp_ellipticI`).

## Sign

The CM identity holds for the pinned `[i]` and fails for `[i]³ = [i]⁻¹`, which sends `(x, y)` to
`(−x, −iy)`: at `z = c / 4`, `℘′ z ≠ 0` and the two `y`-coordinates `i ℘′ z / 2` and
`−i ℘′ z / 2` differ (`ellipticUniformization_I_mul_ne_inv`). Conventions rows "Complex
multiplication on E" and "Uniformization Φ of E" in `docs/conventions.md`. The junk-value test
`HodgeLadder.Tests.uniformizationFun_half_ne_infinityPoint` (rung `elliptic-uniformization-map`)
shows that the infinity-chart form of `Φ` needs its hypothesis.

## Main definitions

* `HodgeLadder.Tests.ellipticUniformization`: `Φ : ℂ ⧸ Λ ≃ₜ E(ℂ)`.

## Main results

* `HodgeLadder.Tests.ellipticUniformization_apply_of_not_mem`: `Φ [z] = [℘ z : ℘′ z / 2 : 1]`
  for `z ∉ Λ`.
* `HodgeLadder.Tests.ellipticUniformization_zero`: `Φ 0 = O`.
* `HodgeLadder.Tests.ellipticUniformization_I_mul`: `Φ [i z] = [i] (Φ [z])`.
* `HodgeLadder.Tests.elliptic_curve_uniformization`: the rung statement as one `Prop`.
* `HodgeLadder.Tests.ellipticUniformization_I_mul_ne_inv`: sign test, the identity fails for
  `[i]³`.
* `HodgeLadder.Tests.ellipticUniformization_half`, `ellipticUniformization_half_ne_zero`,
  `ellipticI_swap_half`: tests on two-torsion, `Φ [c/2] = (e, 0)` and `Φ [ic/2] = (−e, 0)` with
  `e² = 1`, both different from `O`, swapped by `[i]`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeLadder.Tests

open HodgeLadder.Weierstrass

local notation "Λ" => ellipticPeriods.lattice
local notation "℘" => ellipticPeriods.weierstrassP
local notation "℘'" => ellipticPeriods.derivWeierstrassP

/-- **The uniformization** `Φ : ℂ ⧸ Λ ≃ₜ E(ℂ)` of `y²z = x³ − xz²` by the lattice `Λ = cℤ[i]` of
`ellipticPeriods`: the continuous bijection `uniformizationQuot` from the compact space `ℂ ⧸ Λ`
to the Hausdorff space `E(ℂ)`, by `Continuous.homeoOfEquivCompactToT2`. -/
def ellipticUniformization :
    (ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≃ₜ ComplexPoint ellipticCurve :=
  haveI := ellipticCurve_t2Space
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective uniformizationQuot
      ⟨uniformizationQuot_injective, uniformizationQuot_surjective⟩)
    continuous_uniformizationQuot

/-- The homeomorphism `Φ` is the descended map `uniformizationQuot`, by `rfl`. -/
theorem ellipticUniformization_apply (p : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) :
    ellipticUniformization p = uniformizationQuot p := rfl

/-- Off `Λ`, `Φ [z]` is the affine point `[℘ z : ℘′ z / 2 : 1]`. -/
theorem ellipticUniformization_apply_of_not_mem {z : ℂ} (hz : z ∉ ellipticPeriods.lattice) :
    ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
      affinePoint ⟨(ellipticPeriods.weierstrassP z, ellipticPeriods.derivWeierstrassP z / 2),
        affineCoord_mem z⟩ :=
  uniformizationFun_of_not_mem hz

/-- `Φ 0` is the point at infinity `O = [0 : 1 : 0]`. -/
theorem ellipticUniformization_zero :
    ellipticUniformization 0 = ellipticCurveInfinity :=
  uniformizationFun_of_mem (zero_mem _)

/-- **Complex multiplication**: `Φ [i z] = [i] (Φ [z])` for the pinned `[i] = ellipticI`,
`(x, y) ↦ (−x, iy)`. On `Λ` both sides are `O`; off `Λ`, `℘ (i z) = −℘ z` and
`℘′ (i z) / 2 = i (℘′ z / 2)`. -/
theorem ellipticUniformization_I_mul (z : ℂ) :
    ellipticUniformization ((Complex.I * z : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
      Point.continuousMap ellipticI
        (ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) := by
  rw [continuousMap_ellipticI_apply]
  change uniformizationFun _ = uniformizationFun _ ≫ _
  by_cases hz : z ∈ ellipticPeriods.lattice
  · have hiz := (I_mul_mem_ellipticPeriods_iff z).2 hz
    rw [uniformizationFun_of_mem hiz, uniformizationFun_of_mem hz,
      ellipticCurveInfinity_comp_ellipticI]
  · have hiz : Complex.I * z ∉ ellipticPeriods.lattice :=
      fun h => hz ((I_mul_mem_ellipticPeriods_iff z).1 h)
    rw [uniformizationFun_of_not_mem hiz, uniformizationFun_of_not_mem hz,
      affinePoint_comp_ellipticI]
    congr 2
    simp only [ellipticPeriods_weierstrassP_I_mul, ellipticPeriods_derivWeierstrassP_I_mul]
    ring_nf

/-- **Rung `elliptic-curve-uniformization`** as one `Prop`: the basis is `(c, ic)` with `c > 0`,
`g₂ = 4`, `g₃ = 0`, and the homeomorphism `Φ : ℂ ⧸ Λ ≃ₜ E(ℂ)` sends `0` to `O`, `[z]` to
`[℘ z : ℘′ z / 2 : 1]` for `z ∉ Λ`, and intertwines `i` with `[i] = ellipticI`. -/
theorem elliptic_curve_uniformization :
    ellipticPeriods.ω₁ = (ellipticScale : ℂ) ∧ ellipticPeriods.ω₂ = Complex.I * ellipticScale ∧
    0 < ellipticScale ∧ ellipticPeriods.g₂ = 4 ∧ ellipticPeriods.g₃ = 0 ∧
    ellipticUniformization 0 = ellipticCurveInfinity ∧
    (∀ z ∉ ellipticPeriods.lattice,
      ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
        affinePoint ⟨(ellipticPeriods.weierstrassP z, ellipticPeriods.derivWeierstrassP z / 2),
          affineCoord_mem z⟩) ∧
    ∀ z : ℂ,
      ellipticUniformization ((Complex.I * z : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
        Point.continuousMap ellipticI
          (ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) :=
  ⟨ellipticPeriods_ω₁, ellipticPeriods_ω₂, ellipticScale_pos, ellipticPeriods_g₂,
    ellipticPeriods_g₃, ellipticUniformization_zero,
    fun _ hz => ellipticUniformization_apply_of_not_mem hz, ellipticUniformization_I_mul⟩

/-- **Sign test**: the CM identity fails for `[i]³ = [i]⁻¹`, `(x, y) ↦ (−x, −iy)`. At
`z = c / 4`, `℘′ z ≠ 0`, and the `y`-coordinates `i ℘′ z / 2` of `Φ [i z]` and `−i ℘′ z / 2` of
`[i]³ (Φ [z])` differ. -/
theorem ellipticUniformization_I_mul_ne_inv :
    ∃ z : ℂ,
      ellipticUniformization ((Complex.I * z : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≠
        Point.continuousMap (ellipticI ≫ ellipticI ≫ ellipticI)
          (ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) := by
  refine ⟨(ellipticScale : ℂ) / 4, fun h => ?_⟩
  have hq : ℘' ((ellipticScale : ℂ) / 4) ≠ 0 := by
    have := HodgeLadder.derivWeierstrassP_quarter_ne_zero ellipticPeriods
    rwa [ellipticPeriods_ω₁] at this
  have hz : (ellipticScale : ℂ) / 4 ∉ Λ := by
    intro hm
    exact hq (ellipticPeriods.derivWeierstrassP_coe ⟨_, hm⟩)
  have hiz : Complex.I * ((ellipticScale : ℂ) / 4) ∉ Λ :=
    fun h => hz ((I_mul_mem_ellipticPeriods_iff _).1 h)
  change _ = ellipticUniformization _ ≫ ellipticI ≫ ellipticI ≫ ellipticI at h
  rw [ellipticUniformization_apply_of_not_mem hiz,
    ellipticUniformization_apply_of_not_mem hz, ← Category.assoc, ← Category.assoc,
    affinePoint_comp_ellipticI, affinePoint_comp_ellipticI, affinePoint_comp_ellipticI] at h
  have h2 := congrArg (fun p : affineCurve => p.1.2) (isOpenEmbedding_affinePoint.injective h)
  simp only [ellipticPeriods_derivWeierstrassP_I_mul] at h2
  apply hq
  have h3 : (2 * Complex.I) * ℘' ((ellipticScale : ℂ) / 4) = 0 := by
    linear_combination 2 * h2 + ℘' ((ellipticScale : ℂ) / 4) * Complex.I * Complex.I_sq
  simpa [Complex.I_ne_zero] using h3

/-- **Two-torsion test**: `Φ [c/2] = (e, 0)` and `Φ [ic/2] = (−e, 0)` for some `e` with
`e² = 1`. Here `e = ℘ (c/2)`: `℘′ (c/2) = 0` since `c ∈ Λ`, so `e³ − e = 0`, and `e ≠ 0` since
`℘ (c/2) ≠ ℘ (ic/2) = −℘ (c/2)` (`weierstrassP_half_ne`). The sign of `e` is the unknown sign of
`℘_Λ (c/2)` and is left open. -/
theorem ellipticUniformization_half :
    ∃ e : ℂ, e ^ 2 = 1 ∧ ∃ (h₁ : (e, (0 : ℂ)) ∈ affineCurve) (h₂ : (-e, (0 : ℂ)) ∈ affineCurve),
      ellipticUniformization
          (((ellipticScale : ℂ) / 2 : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
        affinePoint ⟨_, h₁⟩ ∧
      ellipticUniformization
          ((Complex.I * ((ellipticScale : ℂ) / 2) : ℂ) :
            ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
        affinePoint ⟨_, h₂⟩ := by
  set w : ℂ := (ellipticScale : ℂ) / 2 with hw_def
  have hw : w ∉ Λ := by
    rw [hw_def, ← ellipticPeriods_ω₁]; exact ellipticPeriods.ω₁_div_two_notMem_lattice
  have hiw : Complex.I * w ∉ Λ := fun h => hw ((I_mul_mem_ellipticPeriods_iff w).1 h)
  have hd : ℘' w = 0 := by
    apply HodgeLadder.derivWeierstrassP_eq_zero_of_two_mul_mem
    rw [hw_def, mul_div_cancel₀ _ two_ne_zero, ← ellipticPeriods_ω₁]
    exact ellipticPeriods.ω₁_mem_lattice
  have hid : ℘' (Complex.I * w) = 0 := by
    rw [ellipticPeriods_derivWeierstrassP_I_mul, hd, mul_zero]
  have hne : ℘ w ≠ 0 := by
    intro h0
    apply HodgeLadder.weierstrassP_half_ne ellipticPeriods
    rw [ellipticPeriods_ω₁, ellipticPeriods_ω₂, mul_div_assoc, ← hw_def,
      ellipticPeriods_weierstrassP_I_mul, h0, neg_zero]
  have he : ℘ w ^ 2 = 1 := by
    have hc := ellipticPeriods_curve w hw
    rw [hd, zero_div] at hc
    have : ℘ w * (℘ w ^ 2 - 1) = 0 := by linear_combination -hc
    have := (mul_eq_zero.mp this).resolve_left hne
    linear_combination this
  have h₁ : (℘ w, (0 : ℂ)) ∈ affineCurve := by
    have := affineCoord_mem w
    rwa [hd, zero_div] at this
  have h₂ : (-℘ w, (0 : ℂ)) ∈ affineCurve := by
    have := affineCoord_mem (Complex.I * w)
    rwa [hid, zero_div, ellipticPeriods_weierstrassP_I_mul] at this
  refine ⟨℘ w, he, h₁, h₂, ?_, ?_⟩
  · rw [ellipticUniformization_apply_of_not_mem hw]
    congr 1
    exact Subtype.ext (Prod.ext rfl (by simp [hd]))
  · rw [ellipticUniformization_apply_of_not_mem hiw]
    congr 1
    exact Subtype.ext (Prod.ext (ellipticPeriods_weierstrassP_I_mul w) (by simp [hid]))

/-- **Two-torsion test**: `Φ [c/2]` and `Φ [ic/2]` differ from `Φ 0 = O`, since `c/2` and
`ic/2` lie off `Λ` and `Φ` is injective. -/
theorem ellipticUniformization_half_ne_zero :
    ellipticUniformization
        (((ellipticScale : ℂ) / 2 : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≠
      ellipticUniformization 0 ∧
    ellipticUniformization
        ((Complex.I * ((ellipticScale : ℂ) / 2) : ℂ) :
          ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≠
      ellipticUniformization 0 := by
  have hw : (ellipticScale : ℂ) / 2 ∉ Λ := by
    rw [← ellipticPeriods_ω₁]; exact ellipticPeriods.ω₁_div_two_notMem_lattice
  have hiw : Complex.I * ((ellipticScale : ℂ) / 2) ∉ Λ :=
    fun h => hw ((I_mul_mem_ellipticPeriods_iff _).1 h)
  exact ⟨fun h => hw ((QuotientAddGroup.eq_zero_iff _).1 (ellipticUniformization.injective h)),
    fun h => hiw ((QuotientAddGroup.eq_zero_iff _).1 (ellipticUniformization.injective h))⟩

/-- **Two-torsion test**: `[i]` swaps `Φ [c/2]` and `Φ [ic/2]`, and they are distinct points
(`(e, 0)` and `(−e, 0)` with `e ≠ 0`). -/
theorem ellipticI_swap_half :
    Point.continuousMap ellipticI
        (ellipticUniformization
          (((ellipticScale : ℂ) / 2 : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) =
      ellipticUniformization
        ((Complex.I * ((ellipticScale : ℂ) / 2) : ℂ) :
          ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ∧
    Point.continuousMap ellipticI
        (ellipticUniformization
          ((Complex.I * ((ellipticScale : ℂ) / 2) : ℂ) :
            ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) =
      ellipticUniformization
        (((ellipticScale : ℂ) / 2 : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ∧
    ellipticUniformization
        ((Complex.I * ((ellipticScale : ℂ) / 2) : ℂ) :
          ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≠
      ellipticUniformization
        (((ellipticScale : ℂ) / 2 : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) := by
  refine ⟨(ellipticUniformization_I_mul _).symm, ?_, ?_⟩
  · rw [← ellipticUniformization_I_mul]
    congr 1
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have hc : (ellipticScale : ℂ) ∈ Λ := by
      rw [← ellipticPeriods_ω₁]; exact ellipticPeriods.ω₁_mem_lattice
    have : Complex.I * (Complex.I * ((ellipticScale : ℂ) / 2)) - (ellipticScale : ℂ) / 2 =
        -(ellipticScale : ℂ) := by
      linear_combination ((ellipticScale : ℂ) / 2) * Complex.I_sq
    rw [this]
    exact neg_mem hc
  · obtain ⟨e, he, h₁, h₂, hw, hiw⟩ := ellipticUniformization_half
    rw [hw, hiw]
    intro h
    have h' := congrArg (fun p : affineCurve => p.1.1) (isOpenEmbedding_affinePoint.injective h)
    simp only at h'
    have : e = 0 := by linear_combination -h' / 2
    rw [this] at he
    norm_num at he

end HodgeLadder.Tests
