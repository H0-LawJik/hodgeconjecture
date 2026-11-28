module

public import HodgeLadder.Weierstrass.LatticeI

/-!
# The period pair `(c, ic)` of `y² = x³ − x`

Let `c > 0` be the real scale of `HodgeLadder.Weierstrass.exists_real_scale`, so that
`c⁴ = g₂(ℤ[i]) / 4`, and let `Λ = cℤ[i]` be the lattice of the period pair `(c, ic)`
(`HodgeLadder.Period.Period.smul c gaussianPair`). Then `g₂(Λ) = c⁻⁴ g₂(ℤ[i]) = 4` and
`g₃(Λ) = c⁻⁶ g₃(ℤ[i]) = 0`, so Mathlib's relation `℘′² = 4℘³ − g₂℘ − g₃` reads
`(℘′/2)² = ℘³ − ℘` off `Λ`: the pair `(℘, ℘′/2)` lies on the affine curve `y² = x³ − x`.
Multiplication by `i` preserves `Λ`, and `℘` and `℘′` have weights `−2` and `−3` at `i`:
`℘(iz) = i⁻²℘(z) = −℘(z)` and `℘′(iz) = i⁻³℘′(z) = i℘′(z)`. This is rung
`elliptic-lattice-scaled`, sub-rung U3 of `elliptic-curve-uniformization`.

The scale is the real positive root among the four roots `c · iᵏ`; all four give the same
lattice, so the root enters neither `℘` nor `℘′` (conventions rows "Period-pair normalization and
homogeneity of ℘" and "Uniformization Φ of E").

## Main definitions

* `HodgeLadder.Weierstrass.ellipticScale`: the real scale `c`.
* `HodgeLadder.Weierstrass.ellipticPeriods`: the period pair `(c, ic)`.

## Main results

* `HodgeLadder.Weierstrass.ellipticScale_pos`, `HodgeLadder.Weierstrass.ellipticScale_ne_zero`.
* `HodgeLadder.Weierstrass.ellipticPeriods_ω₁`, `HodgeLadder.Weierstrass.ellipticPeriods_ω₂`:
  `ω₁ = c`, `ω₂ = ic`.
* `HodgeLadder.Weierstrass.ellipticPeriods_g₂`, `HodgeLadder.Weierstrass.ellipticPeriods_g₃`:
  `g₂ = 4`, `g₃ = 0`.
* `HodgeLadder.Weierstrass.ellipticPeriods_curve`: `(℘′/2)² = ℘³ − ℘` off `Λ`.
* `HodgeLadder.Weierstrass.I_mul_mem_ellipticPeriods_iff`: `iz ∈ Λ ↔ z ∈ Λ`.
* `HodgeLadder.Weierstrass.ellipticPeriods_weierstrassP_I_mul`: `℘(iz) = −℘(z)`.
* `HodgeLadder.Weierstrass.ellipticPeriods_derivWeierstrassP_I_mul`: `℘′(iz) = i℘′(z)`.
-/

@[expose] public noncomputable section

namespace HodgeLadder.Weierstrass

open HodgeLadder.Period

/-- The real scale `c > 0` with `c⁴ = g₂(ℤ[i]) / 4`, chosen from `exists_real_scale`. -/
def ellipticScale : ℝ := Classical.choose exists_real_scale

/-- The scale is positive. -/
theorem ellipticScale_pos : 0 < ellipticScale :=
  (Classical.choose_spec exists_real_scale).1

/-- The scale is nonzero as a complex number. -/
theorem ellipticScale_ne_zero : (ellipticScale : ℂ) ≠ 0 := by
  exact_mod_cast ellipticScale_pos.ne'

/-- The period pair `(c, ic)` of `E : y² = x³ − x`, the scaling of `(1, i)` by `c`; its lattice
is `cℤ[i]`. -/
def ellipticPeriods : PeriodPair :=
  Period.smul (ellipticScale : ℂ) ellipticScale_ne_zero gaussianPair

/-- The first period is `c`. -/
theorem ellipticPeriods_ω₁ : ellipticPeriods.ω₁ = ellipticScale := by
  simp [ellipticPeriods, Period.smul, gaussianPair]

/-- The second period is `ic`. -/
theorem ellipticPeriods_ω₂ : ellipticPeriods.ω₂ = Complex.I * ellipticScale := by
  simp [ellipticPeriods, Period.smul, gaussianPair]; ring

/-- `g₂(cℤ[i]) = c⁻⁴ g₂(ℤ[i]) = 4`. -/
theorem ellipticPeriods_g₂ : ellipticPeriods.g₂ = 4 := by
  have h4 := (Classical.choose_spec exists_real_scale).2
  have hne := g₂_gaussianPair_ne_zero
  rw [ellipticPeriods, g₂_smul]
  change _ = (ellipticScale : ℂ) ^ 4 at h4
  rw [inv_pow, ← h4]
  field_simp

/-- `g₃(cℤ[i]) = c⁻⁶ g₃(ℤ[i]) = 0`. -/
theorem ellipticPeriods_g₃ : ellipticPeriods.g₃ = 0 := by
  rw [ellipticPeriods, g₃_smul, g₃_gaussianPair, mul_zero]

/-- Off the lattice, `(℘′/2)² = ℘³ − ℘`: the pair `(℘ z, ℘′ z / 2)` lies on `y² = x³ − x`. -/
theorem ellipticPeriods_curve (z : ℂ) (hz : z ∉ ellipticPeriods.lattice) :
    (ellipticPeriods.derivWeierstrassP z / 2) ^ 2 =
      ellipticPeriods.weierstrassP z ^ 3 - ellipticPeriods.weierstrassP z := by
  have := ellipticPeriods.derivWeierstrassP_sq z hz
  rw [ellipticPeriods_g₂, ellipticPeriods_g₃] at this
  linear_combination this / 4

/-- Multiplication by `i` preserves the lattice `cℤ[i]`: `iz ∈ Λ ↔ z ∈ Λ`. -/
theorem I_mul_mem_ellipticPeriods_iff (z : ℂ) :
    Complex.I * z ∈ ellipticPeriods.lattice ↔ z ∈ ellipticPeriods.lattice := by
  have hc := ellipticScale_ne_zero
  obtain ⟨w, rfl⟩ : ∃ w, z = (ellipticScale : ℂ) * w := ⟨z / ellipticScale, by field_simp⟩
  rw [show Complex.I * ((ellipticScale : ℂ) * w) = ellipticScale * (Complex.I * w) by ring,
    ellipticPeriods, mem_smul_lattice, mem_smul_lattice]
  have := mem_smul_lattice Complex.I Complex.I_ne_zero gaussianPair w
  rwa [smul_I_gaussianPair_lattice] at this

/-- `℘(iz) = −℘(z)` on `cℤ[i]`: weight `−2` at `i`, `i⁻² = −1`. -/
theorem ellipticPeriods_weierstrassP_I_mul (z : ℂ) :
    ellipticPeriods.weierstrassP (Complex.I * z) = -ellipticPeriods.weierstrassP z := by
  have hc := ellipticScale_ne_zero
  obtain ⟨w, rfl⟩ : ∃ w, z = (ellipticScale : ℂ) * w := ⟨z / ellipticScale, by field_simp⟩
  rw [show Complex.I * ((ellipticScale : ℂ) * w) = ellipticScale * (Complex.I * w) by ring,
    ellipticPeriods, weierstrassP_smul, weierstrassP_smul, gaussianPair_lattice_i.2.2.1]
  ring

/-- `℘′(iz) = i℘′(z)` on `cℤ[i]`: weight `−3` at `i`, `i⁻³ = i`. -/
theorem ellipticPeriods_derivWeierstrassP_I_mul (z : ℂ) :
    ellipticPeriods.derivWeierstrassP (Complex.I * z) =
      Complex.I * ellipticPeriods.derivWeierstrassP z := by
  have hc := ellipticScale_ne_zero
  obtain ⟨w, rfl⟩ : ∃ w, z = (ellipticScale : ℂ) * w := ⟨z / ellipticScale, by field_simp⟩
  rw [show Complex.I * ((ellipticScale : ℂ) * w) = ellipticScale * (Complex.I * w) by ring,
    ellipticPeriods, derivWeierstrassP_smul, derivWeierstrassP_smul,
    gaussianPair_lattice_i.2.2.2]
  ring

end HodgeLadder.Weierstrass
