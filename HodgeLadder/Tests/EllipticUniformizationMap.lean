module

public import HodgeLadder.Weierstrass.LatticeScaled
public import HodgeLadder.Tests.EllipticCurvePoints

/-!
# The uniformization map `ℂ → E(ℂ)` of `y²z = x³ − xz²`

Let `Λ = cℤ[i]` be the lattice of the period pair `(c, ic)` of
`HodgeLadder.Weierstrass.ellipticPeriods`, on which `g₂ = 4` and `g₃ = 0`. The map
`Φ : ℂ → E(ℂ)` sends `z ∈ Λ` to the point at infinity `O = [0 : 1 : 0]` and `z ∉ Λ` to the
affine point `[℘ z : ℘′ z / 2 : 1]` of the chart `z ≠ 0`. It is `Λ`-periodic and descends to
`ℂ ⧸ Λ`. This is rung `elliptic-uniformization-map`, sub-rung U5 of
`elliptic-curve-uniformization` (`docs/sketches/elliptic-curve-uniformization.md`).

## Junk values

Mathlib's `℘` and `℘′` are `0` on `Λ`. So the affine coordinate `(℘ z, ℘′ z / 2)` is `(0, 0)` on
`Λ`, the origin `[0 : 0 : 1]` of `E`, a point other than `O`; the map therefore branches on `Λ`.
In the chart `y ≠ 0` the coordinate `(℘ z / (℘′ z / 2), 1 / (℘′ z / 2))` is `(0, 0) = O` wherever
`℘′ z = 0`, by `x / 0 = 0`. Hence `Φ z` equals the infinity-chart point exactly on
`Λ ∪ {℘′ ≠ 0}` (`uniformizationFun_eq_infinityPoint`), and the identity fails at the half period
`c / 2` (`uniformizationFun_half_ne_infinityPoint`). Conventions row "Uniformization Φ of E" in
`docs/conventions.md`.

## Main definitions

* `HodgeLadder.Tests.uniformizationFun`: `Φ : ℂ → E(ℂ)`.
* `HodgeLadder.Tests.uniformizationQuot`: its descent `ℂ ⧸ Λ → E(ℂ)`, by `Quotient.lift`.

## Main results

* `HodgeLadder.Tests.affineCoord_mem`: `(℘ z, ℘′ z / 2)` lies on `y² = x³ − x` for every `z`.
* `HodgeLadder.Tests.infinityCoord_mem`: `(℘ z / (℘′ z / 2), 1 / (℘′ z / 2))` lies on
  `w = u³ − u w²` for every `z`.
* `HodgeLadder.Tests.uniformizationFun_of_mem`, `HodgeLadder.Tests.uniformizationFun_of_not_mem`:
  the two branches.
* `HodgeLadder.Tests.uniformizationFun_eq_infinityPoint`: the infinity-chart form on
  `Λ ∪ {℘′ ≠ 0}`.
* `HodgeLadder.Tests.uniformizationFun_add_mem`: `Φ (z + l) = Φ z` for `l ∈ Λ`.
* `HodgeLadder.Tests.uniformizationQuot_mk`: `Φ̄ [z] = Φ z`, by `rfl`.
* `HodgeLadder.Tests.uniformizationFun_half_ne_infinityPoint`: test, the infinity-chart form
  differs from `Φ` at `c / 2`.
-/

@[expose] public noncomputable section

namespace HodgeLadder.Tests

open AlgebraicGeometry HodgeLadder.Weierstrass

local notation "Λ" => ellipticPeriods.lattice
local notation "℘" => ellipticPeriods.weierstrassP
local notation "℘'" => ellipticPeriods.derivWeierstrassP

/-- The affine coordinate `(℘ z, ℘′ z / 2)` lies on `y² = x³ − x` for every `z`: off `Λ` by
`ellipticPeriods_curve`, on `Λ` because both junk values are `0` and `(0, 0)` is on the curve. -/
theorem affineCoord_mem (z : ℂ) :
    (℘ z, ℘' z / 2) ∈ affineCurve := by
  by_cases hz : z ∈ Λ
  · have h1 := ellipticPeriods.weierstrassP_coe ⟨z, hz⟩
    have h2 := ellipticPeriods.derivWeierstrassP_coe ⟨z, hz⟩
    simp only at h1 h2
    simp [affineCurve, h1, h2]
  · exact ellipticPeriods_curve z hz

/-- The infinity-chart coordinate `(℘ z / (℘′ z / 2), 1 / (℘′ z / 2))` lies on
`w = u³ − u w²` for every `z`: where `℘′ z ≠ 0` by the chart transition, elsewhere it is the junk
value `(0, 0)` by `x / 0 = 0`. -/
theorem infinityCoord_mem (z : ℂ) :
    (℘ z / (℘' z / 2), 1 / (℘' z / 2)) ∈ infinityCurve := by
  by_cases h : ℘' z = 0
  · simp [infinityCurve, h]
  · exact affineToInfinity_mem ⟨_, affineCoord_mem z⟩ (by simpa using h)

/-- The uniformization `Φ : ℂ → E(ℂ)`: the point at infinity `[0 : 1 : 0]` on `Λ`, the affine
point `[℘ z : ℘′ z / 2 : 1]` off `Λ`. -/
def uniformizationFun (z : ℂ) : ComplexPoint ellipticCurve := by
  classical
  exact if z ∈ Λ then ellipticCurveInfinity else affinePoint ⟨_, affineCoord_mem z⟩

/-- On `Λ`, `Φ` is the point at infinity. -/
theorem uniformizationFun_of_mem {z : ℂ} (hz : z ∈ Λ) :
    uniformizationFun z = ellipticCurveInfinity := by
  simp [uniformizationFun, hz]

/-- Off `Λ`, `Φ z` is the affine point `(℘ z, ℘′ z / 2)`. -/
theorem uniformizationFun_of_not_mem {z : ℂ} (hz : z ∉ Λ) :
    uniformizationFun z = affinePoint ⟨_, affineCoord_mem z⟩ := by
  simp [uniformizationFun, hz]

/-- On `Λ ∪ {℘′ ≠ 0}`, `Φ z` is the point `(℘ z / (℘′ z / 2), 1 / (℘′ z / 2))` of the chart
`y ≠ 0`. The hypothesis is needed: see `uniformizationFun_half_ne_infinityPoint`. -/
theorem uniformizationFun_eq_infinityPoint {z : ℂ} (hz : z ∈ Λ ∨ ℘' z ≠ 0) :
    uniformizationFun z = infinityPoint ⟨_, infinityCoord_mem z⟩ := by
  by_cases hl : z ∈ Λ
  · rw [uniformizationFun_of_mem hl, ellipticCurveInfinity_eq]
    have h1 := ellipticPeriods.weierstrassP_coe ⟨z, hl⟩
    have h2 := ellipticPeriods.derivWeierstrassP_coe ⟨z, hl⟩
    simp only at h1 h2
    congr 2; simp [h1, h2]
  · have hd : ℘' z ≠ 0 := hz.resolve_left hl
    rw [uniformizationFun_of_not_mem hl,
      affinePoint_eq_infinityPoint ⟨_, affineCoord_mem z⟩ (by simpa using hd)]

/-- `Φ` is `Λ`-periodic: `Φ (z + l) = Φ z` for `l ∈ Λ`. -/
theorem uniformizationFun_add_mem (z l : ℂ) (hl : l ∈ Λ) :
    uniformizationFun (z + l) = uniformizationFun z := by
  by_cases hz : z ∈ Λ
  · rw [uniformizationFun_of_mem hz, uniformizationFun_of_mem (add_mem hz hl)]
  · have hzl : z + l ∉ Λ := fun h => hz (by simpa using sub_mem h hl)
    rw [uniformizationFun_of_not_mem hzl, uniformizationFun_of_not_mem hz]
    congr 3
    · exact ellipticPeriods.weierstrassP_add_coe z ⟨l, hl⟩
    · exact congrArg (· / 2) (ellipticPeriods.derivWeierstrassP_add_coe z ⟨l, hl⟩)

/-- The descent `ℂ ⧸ Λ → E(ℂ)` of `Φ`, by `Quotient.lift` and `uniformizationFun_add_mem`. -/
def uniformizationQuot :
    ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup → ComplexPoint ellipticCurve :=
  Quotient.lift uniformizationFun (by
    intro a b hab
    change QuotientAddGroup.leftRel _ a b at hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    have := uniformizationFun_add_mem a (-a + b) hab
    rwa [add_neg_cancel_left, eq_comm] at this)

/-- The descended map on the class of `z` is `Φ z`, by `rfl`. -/
theorem uniformizationQuot_mk (z : ℂ) :
    uniformizationQuot (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) = uniformizationFun z :=
  rfl

/-- Test: `uniformizationFun_eq_infinityPoint` needs its hypothesis. At the half period `c / 2`,
`z ∉ Λ` and `℘′ z = 0` (`℘′` is odd and `Λ`-periodic), so `infinityPoint (infinityCoord (c/2))`
is `O` by `x / 0 = 0`, while `Φ (c/2)` is an affine point. -/
theorem uniformizationFun_half_ne_infinityPoint :
    uniformizationFun ((ellipticScale : ℂ) / 2) ≠
      infinityPoint ⟨_, infinityCoord_mem ((ellipticScale : ℂ) / 2)⟩ := by
  have hz : (ellipticScale : ℂ) / 2 ∉ Λ := by
    rw [← ellipticPeriods_ω₁]; exact ellipticPeriods.ω₁_div_two_notMem_lattice
  have hd : ℘' ((ellipticScale : ℂ) / 2) = 0 := by
    have hm : (ellipticScale : ℂ) ∈ Λ := by
      rw [← ellipticPeriods_ω₁]; exact ellipticPeriods.ω₁_mem_lattice
    have h := ellipticPeriods.derivWeierstrassP_add_coe (-((ellipticScale : ℂ) / 2)) ⟨_, hm⟩
    rw [ellipticPeriods.derivWeierstrassP_neg,
      show -((ellipticScale : ℂ) / 2) + ellipticScale = (ellipticScale : ℂ) / 2 by ring] at h
    linear_combination h / 2
  rw [uniformizationFun_of_not_mem hz]
  have hO : infinityPoint ⟨_, infinityCoord_mem ((ellipticScale : ℂ) / 2)⟩ =
      ellipticCurveInfinity := by
    rw [ellipticCurveInfinity_eq]; congr 2; simp [hd]
  rw [hO]
  intro h
  exact ellipticCurveInfinity_not_mem_ellipticAffineOpen (h ▸ affinePoint_mem _)

end HodgeLadder.Tests
