module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The pole of `℘′` at a lattice point

For every period pair `L` with lattice `Λ` and every `l₀ ∈ Λ`, the derivative `℘′` has a pole of
order exactly `3` at `l₀` (meromorphic order `-3`), so `℘ / ℘′` (order `-2 - (-3) = 1`) and
`(℘′)⁻¹` (order `3`) tend to `0` on the punctured neighbourhood of `l₀`, and near `l₀` (off `l₀`)
the point lies off `Λ` with `℘′ ≠ 0`. This is rung `weierstrass-pole-limits`, sub-rung U2 of
`elliptic-curve-uniformization` (`docs/sketches/elliptic-curve-uniformization.md`, step 7). Its
consumer is continuity of the uniformization at `Λ` in the infinity chart (rung
`elliptic-uniformization-continuous`).

## Main results

* `HodgeLadder.order_derivWeierstrassP`: `meromorphicOrderAt L.derivWeierstrassP l₀ = -3`.
* `HodgeLadder.tendsto_weierstrassP_div_derivWeierstrassP`: `℘ / ℘′ → 0` along `𝓝[≠] l₀`.
* `HodgeLadder.tendsto_inv_derivWeierstrassP`: `(℘′)⁻¹ → 0` along `𝓝[≠] l₀`.
* `HodgeLadder.eventually_derivWeierstrassP_ne_zero`: eventually on `𝓝[≠] l₀`, `z ∉ Λ` and
  `℘′ z ≠ 0`.

## Proof

Mathlib's `derivWeierstrassPExcept_sub` writes `℘′ = ℘′_{except l₀} − 2 (z − l₀)⁻³` with the first
term analytic at `l₀` (`analyticAt_derivWeierstrassPExcept`). So
`℘′ z = (z − l₀)⁻³ · ((z − l₀)³ ℘′_{except l₀} z − 2)` off `l₀`, and the bracket is analytic at
`l₀` with value `-2 ≠ 0` there; `meromorphicOrderAt_eq_int_iff` gives order `-3`, as Mathlib's
`order_weierstrassP` does for `℘`. The orders of the quotient and the inverse come from
`meromorphicOrderAt_div` and `meromorphicOrderAt_inv`, the limits from
`tendsto_zero_of_meromorphicOrderAt_pos`, and `℘′ ≠ 0` near `l₀` from
`tendsto_cobounded_of_meromorphicOrderAt_neg`. That `Λ` is discrete is
`compl_lattice_sdiff_singleton_mem_nhds`.

## Conventions

The order is Mathlib's `meromorphicOrderAt` (zeros positive, poles negative; row "Divisor and
logarithmic derivative" of `docs/conventions.md`). `℘` and `℘′` are Mathlib's, with junk value `0`
on `Λ` (row "Weierstrass ℘ of a period pair"); the statements use only the punctured
neighbourhood, where the junk value plays no part. No sign enters: the leading coefficient `-2`
only needs to be nonzero.
-/

@[expose] public noncomputable section

open Filter Topology

namespace HodgeLadder

/-- **The order of `℘′` at a lattice point is `-3`.** For every period pair `L` and `l₀ ∈ Λ`,
`℘′ z = (z − l₀)⁻³ ((z − l₀)³ ℘′_{except l₀} z − 2)` with the bracket analytic and equal to `-2`
at `l₀`. The companion of Mathlib's `PeriodPair.order_weierstrassP` (order `-2`). -/
theorem order_derivWeierstrassP (L : PeriodPair) (l₀ : ℂ) (h : l₀ ∈ L.lattice) :
    meromorphicOrderAt L.derivWeierstrassP l₀ = -3 := by
  trans ↑(-3 : ℤ)
  · rw [meromorphicOrderAt_eq_int_iff (L.meromorphic_derivWeierstrassP l₀)]
    refine ⟨fun z ↦ (z - l₀) ^ 3 * L.derivWeierstrassPExcept l₀ z - 2, ?_, ?_, ?_⟩
    · have : AnalyticAt ℂ (L.derivWeierstrassPExcept l₀) l₀ :=
        L.analyticAt_derivWeierstrassPExcept l₀
      fun_prop
    · simp
    · filter_upwards [self_mem_nhdsWithin] with z (hz : _ ≠ _)
      have h3 : (z - l₀) ^ 3 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
      rw [← L.derivWeierstrassPExcept_sub ⟨l₀, h⟩ z]
      simp only [smul_eq_mul, zpow_neg, zpow_ofNat]
      field_simp
  · simp

/-- **`℘ / ℘′ → 0` at a lattice point.** For every period pair `L` and `l₀ ∈ Λ`, the quotient
`℘ z / ℘′ z` has order `-2 - (-3) = 1` at `l₀` and tends to `0` along `𝓝[≠] l₀`. -/
theorem tendsto_weierstrassP_div_derivWeierstrassP (L : PeriodPair) (l₀ : ℂ)
    (h : l₀ ∈ L.lattice) :
    Tendsto (fun z ↦ L.weierstrassP z / L.derivWeierstrassP z) (𝓝[≠] l₀) (𝓝 0) := by
  apply tendsto_zero_of_meromorphicOrderAt_pos
  rw [show (fun z ↦ L.weierstrassP z / L.derivWeierstrassP z) =
      L.weierstrassP / L.derivWeierstrassP from rfl,
    meromorphicOrderAt_div (L.meromorphic_weierstrassP l₀) (L.meromorphic_derivWeierstrassP l₀),
    order_derivWeierstrassP L l₀ h, L.order_weierstrassP l₀ h]
  decide

/-- **`(℘′)⁻¹ → 0` at a lattice point.** For every period pair `L` and `l₀ ∈ Λ`, the inverse
`(℘′ z)⁻¹` has order `3` at `l₀` and tends to `0` along `𝓝[≠] l₀`. -/
theorem tendsto_inv_derivWeierstrassP (L : PeriodPair) (l₀ : ℂ) (h : l₀ ∈ L.lattice) :
    Tendsto (fun z ↦ (L.derivWeierstrassP z)⁻¹) (𝓝[≠] l₀) (𝓝 0) := by
  apply tendsto_zero_of_meromorphicOrderAt_pos
  rw [show (fun z ↦ (L.derivWeierstrassP z)⁻¹) = (L.derivWeierstrassP)⁻¹ from rfl,
    meromorphicOrderAt_inv, order_derivWeierstrassP L l₀ h]
  decide

/-- **Near a lattice point, off it, the point is off `Λ` and `℘′ ≠ 0`.** For every period pair
`L` and `l₀ ∈ Λ`, eventually on `𝓝[≠] l₀` both `z ∉ Λ` (the lattice is discrete) and
`℘′ z ≠ 0` (`℘′` tends to infinity, order `-3`). -/
theorem eventually_derivWeierstrassP_ne_zero (L : PeriodPair) (l₀ : ℂ) (h : l₀ ∈ L.lattice) :
    ∀ᶠ z in 𝓝[≠] l₀, z ∉ L.lattice ∧ L.derivWeierstrassP z ≠ 0 := by
  have h1 : ∀ᶠ z in 𝓝[≠] l₀, z ∉ L.lattice := by
    have := L.compl_lattice_sdiff_singleton_mem_nhds l₀
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hne
    intro hm; exact hz ⟨hm, hne⟩
  have h2 : ∀ᶠ z in 𝓝[≠] l₀, L.derivWeierstrassP z ≠ 0 :=
    (tendsto_cobounded_of_meromorphicOrderAt_neg
      (by rw [order_derivWeierstrassP L l₀ h]; decide)).eventually_ne_cobounded 0
  exact h1.and h2

end HodgeLadder
