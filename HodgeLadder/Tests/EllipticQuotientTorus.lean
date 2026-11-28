module

public import HodgeLadder.Weierstrass.LatticeScaled
public import HodgeLadder.Period.Quotient
public import HodgeLadder.Torus.Singular.Pullback

/-!
# The quotient `ℂ ⧸ cℤ[i]` as the torus `T²`, with `i` acting as `rot`

Rung `elliptic-quotient-torus` (issue #358, observation O1 of
`docs/sketches/elliptic-curve-uniformization.redteam.md`). Let `Λ = cℤ[i]` be the lattice of
`HodgeLadder.Weierstrass.ellipticPeriods`, with basis `(ω₁, ω₂) = (c, ic)` and `c > 0` real. The
coordinate map `z ↦ (Re z / c, Im z / c)` from `ℂ` to `T² = UnitAddTorus (Fin 2)` is additive and
continuous, and its kernel is `Λ` (`PeriodPair.mem_lattice`: `z = mc + n·ic` iff `Re z = mc` and
`Im z = nc`). It descends to a continuous bijection `ℂ ⧸ Λ → T²`, which is a homeomorphism
`ψ` because `ℂ ⧸ Λ` is compact (rung `period-quotient-compact`) and `T²` is Hausdorff. It sends
the class of `sc + t·ic` to `(s, t)` (`ellipticQuotientTorus_mk`).

Multiplication by `i` sends `sc + t·ic` to `−tc + s·ic`, so `ψ(iz) = (−t, s) = rot(ψ z)` with
`HodgeLadder.Torus.rot x = ![-x 1, x 0]` (rung `winding-class-pullback`). The sign comes from
`ω₂ = iω₁`; the inverse rotation `x ↦ ![x 1, -x 0]` fails at `z = c/4`
(`ellipticQuotientTorus_I_mul_quarter_ne`). The consumer is C7 `elliptic-curve-cohomology`, which
applies `HodgeLadder.Torus.homeoWinding_pullback_of_comm_rot` to `h = ψ ∘ Φ.symm`; since
`torus 2` is `TopCat.of (UnitAddTorus (Fin 2))`, `ψ` has type `ℂ ⧸ Λ ≃ₜ torus 2` as well.

## Main definitions

* `HodgeLadder.Tests.ellipticTorusHom`: the coordinate map `ℂ →+ T²`, `z ↦ (Re z / c, Im z / c)`.
* `HodgeLadder.Tests.ellipticQuotientTorusHom`: its lift `ℂ ⧸ Λ →+ T²`.
* `HodgeLadder.Tests.ellipticQuotientTorus`: the homeomorphism `ψ : ℂ ⧸ Λ ≃ₜ T²`.

## Main results

* `HodgeLadder.Tests.ellipticTorusHom_eq_zero_iff`: the kernel of the coordinate map is `Λ`.
* `HodgeLadder.Tests.ellipticQuotientTorus_mk`: `ψ(mk(sc + t·ic)) = (s, t)`.
* `HodgeLadder.Tests.ellipticQuotientTorus_I_mul`: `ψ(mk(iz)) = rot(ψ(mk z))`.
* Tests: `ψ(mk 0) = 0`, `ψ(mk(c/2)) = (1/2, 0)`, and the sign test against `rot⁻¹` at `c/4`.
-/

@[expose] public noncomputable section

namespace HodgeLadder.Tests

open HodgeLadder.Weierstrass HodgeLadder.Torus

/-- **The coordinate map** `z ↦ (Re z / c, Im z / c)` from `ℂ` to `T²`, additive; in the basis
`(ω₁, ω₂) = (c, ic)` it reads `sc + t·ic ↦ (s, t)`. -/
def ellipticTorusHom : ℂ →+ UnitAddTorus (Fin 2) where
  toFun z := ![((z.re / ellipticScale : ℝ) : UnitAddCircle),
    ((z.im / ellipticScale : ℝ) : UnitAddCircle)]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' z w := by ext i; fin_cases i <;> simp [add_div]

/-- The coordinate map on `z`, by definition. -/
theorem ellipticTorusHom_apply (z : ℂ) : ellipticTorusHom z =
    ![((z.re / ellipticScale : ℝ) : UnitAddCircle),
      ((z.im / ellipticScale : ℝ) : UnitAddCircle)] :=
  rfl

/-- The coordinate map is continuous. -/
theorem continuous_ellipticTorusHom : Continuous ellipticTorusHom := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (AddCircle.continuous_mk' 1).comp (Complex.continuous_re.div_const _)
  · exact (AddCircle.continuous_mk' 1).comp (Complex.continuous_im.div_const _)

/-- The coordinate map sends `sc + t·ic` to `(s, t)`. -/
theorem ellipticTorusHom_smul_add (s t : ℝ) :
    ellipticTorusHom (s * ellipticScale + t * (Complex.I * ellipticScale) : ℂ) =
      ![(s : UnitAddCircle), (t : UnitAddCircle)] := by
  have hc := ellipticScale_pos.ne'
  rw [ellipticTorusHom_apply]
  ext i; fin_cases i <;> simp [hc]

/-- **The kernel of the coordinate map is `Λ`**: `(Re z / c, Im z / c) = 0` in `T²` iff
`z = mc + n·ic` for integers `m, n` (`PeriodPair.mem_lattice`). -/
theorem ellipticTorusHom_eq_zero_iff (z : ℂ) :
    ellipticTorusHom z = 0 ↔ z ∈ ellipticPeriods.lattice := by
  have hc := ellipticScale_pos.ne'
  rw [PeriodPair.mem_lattice, ellipticPeriods_ω₁, ellipticPeriods_ω₂, ellipticTorusHom_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one] at h0 h1
    obtain ⟨m, hm⟩ := h0
    obtain ⟨n, hn⟩ := h1
    refine ⟨m, n, ?_⟩
    apply Complex.ext <;> simp <;> field_simp at hm hn <;> linarith
  · rintro ⟨m, n, rfl⟩
    ext i; fin_cases i
    · simp [hc]
    · simp [hc]

/-- The lift `ℂ ⧸ Λ →+ T²` of the coordinate map, which vanishes on `Λ`. -/
def ellipticQuotientTorusHom :
    ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup →+ UnitAddTorus (Fin 2) :=
  QuotientAddGroup.lift _ ellipticTorusHom fun z hz =>
    (AddMonoidHom.mem_ker).2 ((ellipticTorusHom_eq_zero_iff z).2 hz)

/-- The lift on the class of `z` is the coordinate map at `z`. -/
theorem ellipticQuotientTorusHom_mk (z : ℂ) :
    ellipticQuotientTorusHom (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
      ellipticTorusHom z := rfl

/-- The lift is continuous, by the quotient topology. -/
theorem continuous_ellipticQuotientTorusHom : Continuous ellipticQuotientTorusHom :=
  continuous_coinduced_dom.2 continuous_ellipticTorusHom

/-- The lift is bijective: injective since the kernel is `Λ`, surjective by choosing
representatives `s, t` of the two coordinates and taking `sc + t·ic`. -/
theorem bijective_ellipticQuotientTorusHom : Function.Bijective ellipticQuotientTorusHom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · induction x using QuotientAddGroup.induction_on with
    | H z =>
      rw [ellipticQuotientTorusHom_mk, ellipticTorusHom_eq_zero_iff] at hx
      exact (QuotientAddGroup.eq_zero_iff z).2 hx
  · obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (y 0)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (y 1)
    refine ⟨((s * ellipticScale + t * (Complex.I * ellipticScale) : ℂ) :
      ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup), ?_⟩
    rw [ellipticQuotientTorusHom_mk, ellipticTorusHom_smul_add]
    ext i; fin_cases i
    · exact hs
    · exact ht

/-- **The homeomorphism `ψ : ℂ ⧸ Λ ≃ₜ T²`** for `Λ = cℤ[i]`: the continuous bijection
`mk z ↦ (Re z / c, Im z / c)` from the compact space `ℂ ⧸ Λ` (rung `period-quotient-compact`)
to the Hausdorff space `T²`. -/
def ellipticQuotientTorus :
    ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup ≃ₜ UnitAddTorus (Fin 2) :=
  continuous_ellipticQuotientTorusHom.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ bijective_ellipticQuotientTorusHom)

/-- `ψ(mk z) = (Re z / c, Im z / c)`, by definition. -/
theorem ellipticQuotientTorus_apply_mk (z : ℂ) :
    ellipticQuotientTorus (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
      ellipticTorusHom z := rfl

/-- **`ψ(mk(sc + t·ic)) = (s, t)`**, exact, for all real `s, t`. -/
theorem ellipticQuotientTorus_mk (s t : ℝ) :
    ellipticQuotientTorus ((s * ellipticScale + t * (Complex.I * ellipticScale) : ℂ) :
      ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
      ![(s : UnitAddCircle), (t : UnitAddCircle)] := by
  rw [ellipticQuotientTorus_apply_mk, ellipticTorusHom_smul_add]

/-- **`ψ(mk(iz)) = rot(ψ(mk z))`** with `rot x = ![-x 1, x 0]`: `i(sc + t·ic) = −tc + s·ic`, so
`(s, t) ↦ (−t, s)`. The sign is `rot` and not `rot⁻¹` because `ω₂ = iω₁`. -/
theorem ellipticQuotientTorus_I_mul (z : ℂ) :
    ellipticQuotientTorus ((Complex.I * z : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
      rot (ellipticQuotientTorus (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) := by
  rw [ellipticQuotientTorus_apply_mk, ellipticQuotientTorus_apply_mk]
  change _ = ![-(ellipticTorusHom z 1), ellipticTorusHom z 0]
  rw [ellipticTorusHom_apply, ellipticTorusHom_apply]
  ext i; fin_cases i <;> simp [neg_div]

/-! ### Tests -/

/-- Test: `ψ(mk 0) = 0`. -/
theorem ellipticQuotientTorus_zero :
    ellipticQuotientTorus ((0 : ℂ) : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) = 0 := by
  rw [ellipticQuotientTorus_apply_mk, map_zero]

/-- Test: `ψ(mk(c/2)) = (1/2, 0)`, the half period `ω₁/2`. -/
theorem ellipticQuotientTorus_half :
    ellipticQuotientTorus (((ellipticScale / 2 : ℝ) : ℂ) :
      ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) =
      ![((1 / 2 : ℝ) : UnitAddCircle), 0] := by
  have hc := ellipticScale_pos.ne'
  rw [ellipticQuotientTorus_apply_mk, ellipticTorusHom_apply]
  funext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Complex.ofReal_re]
    congr 1
    field_simp
  · simp

/-- Sign test: `ψ(mk(i·c/4)) = (0, 1/4)` is not `rot⁻¹(ψ(mk(c/4))) = (0, −1/4)`, so the
rotation in `ellipticQuotientTorus_I_mul` is `rot` and not its inverse. -/
theorem ellipticQuotientTorus_I_mul_quarter_ne :
    ellipticQuotientTorus ((Complex.I * ((ellipticScale / 4 : ℝ) : ℂ) : ℂ) :
      ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≠
      ![(ellipticQuotientTorus (((ellipticScale / 4 : ℝ) : ℂ) :
          ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) 1,
        -(ellipticQuotientTorus (((ellipticScale / 4 : ℝ) : ℂ) :
          ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup)) 0] := by
  have hc := ellipticScale_pos.ne'
  rw [ellipticQuotientTorus_apply_mk, ellipticQuotientTorus_apply_mk, ellipticTorusHom_apply,
    ellipticTorusHom_apply]
  intro h
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    Complex.mul_re, mul_zero, zero_sub, neg_zero, zero_div, AddCircle.coe_zero] at h1
  rw [← sub_eq_zero, sub_neg_eq_add, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  field_simp at hn
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * (n : ℝ) - 1) * ellipticScale = 0 := by linear_combination hn / 2
  have h3 : (2 * n - 1 : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.mp h2).resolve_right hc
  omega

/-- Test: `ψ` has the type `ℂ ⧸ Λ ≃ₜ torus 2` that `homeoWinding_pullback_of_comm_rot` reads. -/
example : TopCat.of (ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≃ₜ torus 2 :=
  ellipticQuotientTorus

end HodgeLadder.Tests
