module

public import HodgeLadder.Weierstrass.TwoToOne

/-!
# The square lattice `ℤ[i]`

For the period pair `(1, i)` (`HodgeLadder.Period.gaussianPair`), whose lattice is `ℤ[i]`, the
invariants are `g₃ = 0` and `g₂ ≠ 0`, and multiplication by `i` acts by `℘(i z) = -℘(z)` and
`℘′(i z) = i ℘′(z)`. This is rung `weierstrass-lattice-i`.

The invariant `g₃` vanishes because `i ℤ[i] = ℤ[i]` and `g₃` has weight `-6`, with `i⁻⁶ = -1`.
For `g₂`: at the half period `1/2` the derivative `℘′` vanishes, so Mathlib's relation
`℘′² = 4℘³ - g₂℘ - g₃` with `g₃ = 0` reads `℘(1/2) (4℘(1/2)² - g₂) = 0`. The value `℘(1/2)` is
nonzero: `℘(i/2) = -℘(1/2)`, and `℘(1/2) ≠ ℘(i/2)` (`HodgeLadder.weierstrassP_half_ne`). Hence
`g₂ = 4℘(1/2)² ≠ 0`.

## Main results

* `HodgeLadder.Weierstrass.gaussianPair_lattice_i`: rung `weierstrass-lattice-i`, all four
  conjuncts.
* `HodgeLadder.Weierstrass.G_congr`: the Eisenstein sums depend only on the lattice.
* `HodgeLadder.Weierstrass.g₃_gaussianPair`, `HodgeLadder.Weierstrass.g₂_gaussianPair_ne_zero`.
* `HodgeLadder.Weierstrass.g₂_gaussianPair_eq`: `g₂ = 4 ℘(1/2)²`, the exact identity behind
  `g₂ ≠ 0`.
* `HodgeLadder.Weierstrass.derivWeierstrassP_gaussianPair_half`: `℘′(1/2) = 0`.
* `HodgeLadder.Weierstrass.weierstrassP_gaussianPair_half_ne_zero`: `℘(1/2) ≠ 0`.
* `HodgeLadder.Weierstrass.conj_weierstrassP_gaussianPair`: `conj (℘ (conj z)) = ℘ z` on `ℤ[i]`,
  since conjugation maps `ℤ[i]` to itself; hence `℘(1/2)` lies in `ℝ`
  (`HodgeLadder.Weierstrass.weierstrassP_gaussianPair_half_im`).
* `HodgeLadder.Weierstrass.exists_real_scale`: a real `c > 0` with `c⁴ = g₂(ℤ[i]) / 4`, the scale
  at which `cℤ[i]` has `g₂ = 4`; `c = √|℘(1/2)|`.
-/

@[expose] public noncomputable section

namespace HodgeLadder.Weierstrass

open HodgeLadder.Period

/-- The Eisenstein sums `G n` depend only on the lattice. -/
theorem G_congr {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) : L.G n = L'.G n := by
  unfold PeriodPair.G
  exact (Equiv.subtypeEquivProp (by rw [h])).tsum_eq _ |>.symm.trans rfl

/-- `g₃(ℤ[i]) = 0`: `i ℤ[i] = ℤ[i]` and `g₃(i Λ) = i⁻⁶ g₃(Λ) = -g₃(Λ)`. -/
theorem g₃_gaussianPair : gaussianPair.g₃ = 0 := by
  have h := g₃_smul Complex.I Complex.I_ne_zero gaussianPair
  rw [PeriodPair.g₃, PeriodPair.g₃, G_congr smul_I_gaussianPair_lattice] at h
  have h6 : Complex.I⁻¹ ^ 6 = -1 := by
    rw [inv_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num
  rw [h6] at h
  rw [PeriodPair.g₃]
  linear_combination h / 2

/-- `℘′(1/2) = 0` on `ℤ[i]`, since `2 · (1/2) = 1 ∈ ℤ[i]`. -/
theorem derivWeierstrassP_gaussianPair_half : gaussianPair.derivWeierstrassP (1 / 2) = 0 := by
  apply derivWeierstrassP_eq_zero_of_two_mul_mem
  rw [show (2 : ℂ) * (1 / 2) = gaussianPair.ω₁ by simp [gaussianPair]]
  exact gaussianPair.ω₁_mem_lattice

/-- `℘(1/2) ≠ 0` on `ℤ[i]`: `℘(i/2) = -℘(1/2)` and `℘(1/2) ≠ ℘(i/2)`. -/
theorem weierstrassP_gaussianPair_half_ne_zero : gaussianPair.weierstrassP (1 / 2) ≠ 0 := by
  intro h0
  apply weierstrassP_half_ne gaussianPair
  have hI := weierstrassP_gaussianPair_I_mul (1 / 2)
  have h1 : gaussianPair.ω₁ / 2 = 1 / 2 := by simp [gaussianPair]
  have h2 : gaussianPair.ω₂ / 2 = Complex.I * (1 / 2) := by simp [gaussianPair]; ring
  rw [h1, h2, hI, h0, neg_zero]

/-- `g₂(ℤ[i]) = 4 ℘(1/2)²`, from `℘′(1/2) = 0`, `g₃ = 0` and `℘′² = 4℘³ - g₂℘ - g₃`. -/
theorem g₂_gaussianPair_eq : gaussianPair.g₂ = 4 * gaussianPair.weierstrassP (1 / 2) ^ 2 := by
  have hnot : (1 / 2 : ℂ) ∉ gaussianPair.lattice := by
    simpa [gaussianPair] using gaussianPair.ω₁_div_two_notMem_lattice
  have h := gaussianPair.derivWeierstrassP_sq (1 / 2) hnot
  rw [derivWeierstrassP_gaussianPair_half, g₃_gaussianPair] at h
  have hp := weierstrassP_gaussianPair_half_ne_zero
  have : gaussianPair.weierstrassP (1 / 2) *
      (4 * gaussianPair.weierstrassP (1 / 2) ^ 2 - gaussianPair.g₂) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hp
  · linear_combination -h'

/-- `g₂(ℤ[i]) ≠ 0`. -/
theorem g₂_gaussianPair_ne_zero : gaussianPair.g₂ ≠ 0 := by
  rw [g₂_gaussianPair_eq]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 weierstrassP_gaussianPair_half_ne_zero)

open ComplexConjugate in
/-- Complex conjugation maps `ℤ[i]` to itself: `conj (m + n i) = m - n i`. -/
theorem conj_mem_gaussianPair_lattice (z : ℂ) (hz : z ∈ gaussianPair.lattice) :
    conj z ∈ gaussianPair.lattice := by
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.1 hz
  refine PeriodPair.mem_lattice.2 ⟨m, -n, ?_⟩
  rw [← h]; simp [gaussianPair, map_add, map_mul]

open ComplexConjugate in
/-- Complex conjugation as a permutation of the lattice `ℤ[i]`. -/
def conjLatticeEquiv : gaussianPair.lattice ≃ gaussianPair.lattice where
  toFun l := ⟨conj l.1, conj_mem_gaussianPair_lattice _ l.2⟩
  invFun l := ⟨conj l.1, conj_mem_gaussianPair_lattice _ l.2⟩
  left_inv l := Subtype.ext (by simp)
  right_inv l := Subtype.ext (by simp)

open ComplexConjugate in
/-- Conjugation symmetry of `℘` on `ℤ[i]`: `conj (℘ (conj z)) = ℘ z` for every `z`. -/
theorem conj_weierstrassP_gaussianPair (z : ℂ) :
    conj (gaussianPair.weierstrassP (conj z)) = gaussianPair.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  rw [Complex.conj_tsum, ← conjLatticeEquiv.tsum_eq]
  congr 1; funext l
  simp [conjLatticeEquiv, map_sub, map_pow]

open ComplexConjugate in
/-- `℘_{ℤ[i]}(1/2)` lies in `ℝ`: its imaginary part is `0`. -/
theorem weierstrassP_gaussianPair_half_im : (gaussianPair.weierstrassP (1 / 2)).im = 0 := by
  have h := conj_weierstrassP_gaussianPair (1 / 2)
  have : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [this] at h
  exact Complex.conj_eq_iff_im.1 h

/-- A real scale `c > 0` with `c⁴ = g₂(ℤ[i]) / 4`, namely `c = √|℘(1/2)|`; then `cℤ[i]` has
`g₂ = 4` by `HodgeLadder.Period.g₂_smul`. -/
theorem exists_real_scale : ∃ c : ℝ, 0 < c ∧ (gaussianPair.g₂ / 4 : ℂ) = (c : ℂ) ^ 4 := by
  set p := gaussianPair.weierstrassP (1 / 2) with hp
  have hre : p = (p.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact weierstrassP_gaussianPair_half_im)
  have hne : p.re ≠ 0 := by
    intro h0; apply weierstrassP_gaussianPair_half_ne_zero; rw [← hp, hre, h0]; simp
  refine ⟨Real.sqrt |p.re|, Real.sqrt_pos.2 (abs_pos.2 hne), ?_⟩
  have hc : Real.sqrt |p.re| ^ 4 = p.re ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (abs_nonneg _), sq_abs]
  rw [g₂_gaussianPair_eq, ← hp, ← Complex.ofReal_pow, hc, Complex.ofReal_pow, ← hre]
  ring

/-- Rung `weierstrass-lattice-i`: for the period pair `(1, i)`, `g₃ = 0`, `g₂ ≠ 0`,
`℘(i z) = -℘(z)` and `℘′(i z) = i ℘′(z)` for every `z`. -/
theorem gaussianPair_lattice_i :
    gaussianPair.g₃ = 0 ∧ gaussianPair.g₂ ≠ 0 ∧
      (∀ z : ℂ, gaussianPair.weierstrassP (Complex.I * z) = -gaussianPair.weierstrassP z) ∧
      (∀ z : ℂ, gaussianPair.derivWeierstrassP (Complex.I * z) =
        Complex.I * gaussianPair.derivWeierstrassP z) :=
  ⟨g₃_gaussianPair, g₂_gaussianPair_ne_zero, weierstrassP_gaussianPair_I_mul,
    derivWeierstrassP_gaussianPair_I_mul⟩

end HodgeLadder.Weierstrass
