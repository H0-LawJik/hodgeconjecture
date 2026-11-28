module

public import HodgeLadder.Tests.EllipticUniformizationMap
public import HodgeLadder.Weierstrass.TwoToOne

/-!
# The uniformization `ℂ ⧸ Λ → E(ℂ)` of `y²z = x³ − xz²` is bijective

Let `Λ = cℤ[i]` be the lattice of `HodgeLadder.Weierstrass.ellipticPeriods` and
`Φ̄ = HodgeLadder.Tests.uniformizationQuot : ℂ ⧸ Λ → E(ℂ)` the descended uniformization, the
point at infinity `O` on `Λ` and `[℘ z : ℘′ z / 2 : 1]` off `Λ`. This file proves that `Φ̄` is
injective and surjective. This is rung `elliptic-uniformization-bijective`, sub-rung U6 of
`elliptic-curve-uniformization` (`docs/sketches/elliptic-curve-uniformization.md`, steps 4
and 5).

* Injective: `O` lies off the chart `z ≠ 0` and every affine point lies in it, so `Λ` and its
  complement have disjoint images. Off `Λ`, `affinePoint` is injective (an open embedding), and
  `HodgeLadder.weierstrassP_derivWeierstrassP_eq_iff` turns `℘ z = ℘ w`, `℘′ z / 2 = ℘′ w / 2`
  into `z − w ∈ Λ`.
* Surjective: the complement of the chart `z ≠ 0` is `{O} = {Φ̄ 0}`. An affine point `(x, y)`
  has `x = ℘ z` for some `z ∉ Λ` (`HodgeLadder.weierstrassP_surjOn`); then
  `(℘′ z / 2)² = y²`, so `℘′ z / 2 = ±y`, and `−z` handles the sign `−y` (`℘` even, `℘′` odd).

No sign convention enters: the statements are the bijectivity of the map of record.

## Main results

* `HodgeLadder.Tests.uniformizationQuot_injective`: `Φ̄` is injective.
* `HodgeLadder.Tests.uniformizationQuot_surjective`: `Φ̄` is surjective.
-/

public section

namespace HodgeLadder.Tests

open AlgebraicGeometry HodgeLadder.Weierstrass

local notation "Λ" => ellipticPeriods.lattice
local notation "℘" => ellipticPeriods.weierstrassP
local notation "℘'" => ellipticPeriods.derivWeierstrassP

/-- The uniformization `ℂ ⧸ Λ → E(ℂ)` is injective: points of `Λ` go to `O`, off the chart
`z ≠ 0`, points off `Λ` into the chart, and off `Λ` equal affine coordinates
`(℘ z, ℘′ z / 2) = (℘ w, ℘′ w / 2)` force `z − w ∈ Λ`. -/
theorem uniformizationQuot_injective : Function.Injective uniformizationQuot := by
  intro p q
  induction p using QuotientAddGroup.induction_on with | H z => ?_
  induction q using QuotientAddGroup.induction_on with | H w => ?_
  rw [uniformizationQuot_mk, uniformizationQuot_mk, QuotientAddGroup.eq_iff_sub_mem]
  intro h
  change _ ∈ ellipticPeriods.lattice
  by_cases hz : z ∈ Λ <;> by_cases hw : w ∈ Λ
  · exact sub_mem hz hw
  · rw [uniformizationFun_of_mem hz, uniformizationFun_of_not_mem hw] at h
    exact absurd (h ▸ affinePoint_mem _) ellipticCurveInfinity_not_mem_ellipticAffineOpen
  · rw [uniformizationFun_of_mem hw, uniformizationFun_of_not_mem hz] at h
    exact absurd (h.symm ▸ affinePoint_mem _) ellipticCurveInfinity_not_mem_ellipticAffineOpen
  · rw [uniformizationFun_of_not_mem hz, uniformizationFun_of_not_mem hw] at h
    have h' := congrArg Subtype.val (isOpenEmbedding_affinePoint.injective h)
    simp only [Prod.mk.injEq] at h'
    exact (HodgeLadder.weierstrassP_derivWeierstrassP_eq_iff _ hz hw).1
      ⟨h'.1, by linear_combination 2 * h'.2⟩

/-- The uniformization `ℂ ⧸ Λ → E(ℂ)` is surjective: `O = Φ̄ 0`, and an affine point `(x, y)`
is `Φ̄ z` or `Φ̄ (−z)` for any `z ∉ Λ` with `℘ z = x`. -/
theorem uniformizationQuot_surjective : Function.Surjective uniformizationQuot := by
  intro p
  by_cases hp : p ∈ ellipticAffineOpen
  · obtain ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩ : ∃ q, p = affinePoint q := ⟨_, eq_affinePoint ⟨p, hp⟩⟩
    obtain ⟨z, hz, hzx⟩ := HodgeLadder.weierstrassP_surjOn ellipticPeriods x
    have hc := ellipticPeriods_curve z hz
    have hxy' : y ^ 2 = x ^ 3 - x := hxy
    have hsq : (℘' z / 2 - y) * (℘' z / 2 + y) = 0 := by
      rw [← hzx] at hxy'; linear_combination hc - hxy'
    rcases mul_eq_zero.1 hsq with h | h
    · refine ⟨(z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup), ?_⟩
      rw [uniformizationQuot_mk, uniformizationFun_of_not_mem hz]
      congr 2; ext <;> simp [hzx]; linear_combination h
    · have hz' : -z ∉ Λ := fun h => hz (by simpa using neg_mem h)
      refine ⟨((-z : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup), ?_⟩
      rw [uniformizationQuot_mk, uniformizationFun_of_not_mem hz']
      congr 2; ext
      · simp [ellipticPeriods.weierstrassP_neg, hzx]
      · simp only [ellipticPeriods.derivWeierstrassP_neg]; linear_combination -h
  · have : p ∈ (↑ellipticAffineOpen : Set _)ᶜ := hp
    rw [compl_ellipticAffineOpen, Set.mem_singleton_iff] at this
    exact ⟨0, this ▸ uniformizationFun_of_mem (zero_mem _)⟩

end HodgeLadder.Tests
