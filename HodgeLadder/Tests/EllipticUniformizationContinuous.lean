module

public import HodgeLadder.Tests.EllipticUniformizationMap
public import HodgeLadder.Weierstrass.Pole

/-!
# Continuity of the uniformization map `ℂ → E(ℂ)`

The map `Φ = HodgeLadder.Tests.uniformizationFun : ℂ → E(ℂ)` of `y²z = x³ − xz²` is continuous,
and so is its descent `ℂ ⧸ Λ → E(ℂ)`. This is rung `elliptic-uniformization-continuous`,
sub-rung U6 of `elliptic-curve-uniformization` (`docs/sketches/elliptic-curve-uniformization.md`,
steps 6 and 7).

Off `Λ` the map is `affinePoint ∘ (℘, ℘′ / 2)` on the open set `Λᶜ`, with `℘` and `℘′`
holomorphic there and `affinePoint` an open embedding. At `l ∈ Λ` it agrees on a neighbourhood
with `infinityPoint ∘ (℘ / (℘′ / 2), 1 / (℘′ / 2))` (`eventually_derivWeierstrassP_ne_zero`,
`uniformizationFun_eq_infinityPoint`). The chart coordinate is `(0, 0)` at `l` by junk division,
and it tends to `(0, 0)` along `𝓝[≠] l` by the two limits of `HodgeLadder.Weierstrass.Pole`
times `2`; `continuousWithinAt_compl_self` joins the two. No sign enters.

## Main results

* `HodgeLadder.Tests.continuousAt_uniformizationFun_of_mem`: `Φ` is continuous at every
  `l ∈ Λ`.
* `HodgeLadder.Tests.continuous_uniformizationFun`: `Φ` is continuous.
* `HodgeLadder.Tests.continuous_uniformizationQuot`: the descent `ℂ ⧸ Λ → E(ℂ)` is continuous.
-/

@[expose] public section

namespace HodgeLadder.Tests

open AlgebraicGeometry Filter Topology HodgeLadder.Weierstrass

local notation "Λ" => ellipticPeriods.lattice
local notation "℘" => ellipticPeriods.weierstrassP
local notation "℘'" => ellipticPeriods.derivWeierstrassP

/-- **`Φ` is continuous at a lattice point.** For `l ∈ Λ`, near `l` the map is the point
`(℘ z / (℘′ z / 2), 1 / (℘′ z / 2))` of the chart `y ≠ 0`; that coordinate is `(0, 0)` at `l`
(junk values) and tends to `(0, 0)` along `𝓝[≠] l` (`℘ / ℘′ → 0` and `(℘′)⁻¹ → 0`). -/
theorem continuousAt_uniformizationFun_of_mem {l : ℂ} (hl : l ∈ Λ) :
    ContinuousAt uniformizationFun l := by
  have hev : uniformizationFun =ᶠ[𝓝 l] fun z => infinityPoint ⟨_, infinityCoord_mem z⟩ := by
    have := eventually_derivWeierstrassP_ne_zero ellipticPeriods l hl
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [this] with z hz
    apply uniformizationFun_eq_infinityPoint
    by_cases hzl : z = l
    · exact Or.inl (hzl ▸ hl)
    · exact Or.inr (hz hzl).2
  refine ContinuousAt.congr ?_ hev.symm
  refine isOpenEmbedding_infinityPoint.continuous.continuousAt.comp ?_
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  rw [← continuousWithinAt_compl_self]
  have h1 := ellipticPeriods.weierstrassP_coe ⟨l, hl⟩
  have h2 := ellipticPeriods.derivWeierstrassP_coe ⟨l, hl⟩
  simp only at h1 h2
  change Tendsto (fun z => (℘ z / (℘' z / 2), 1 / (℘' z / 2))) (𝓝[≠] l)
    (𝓝 (℘ l / (℘' l / 2), 1 / (℘' l / 2)))
  rw [h1, h2]
  simp only [zero_div, div_zero]
  refine Tendsto.prodMk_nhds ?_ ?_
  · have := (tendsto_weierstrassP_div_derivWeierstrassP ellipticPeriods l hl).const_mul 2
    rw [mul_zero] at this
    refine this.congr fun z => ?_
    by_cases hd : ℘' z = 0
    · simp [hd]
    · field_simp
  · have := (tendsto_inv_derivWeierstrassP ellipticPeriods l hl).const_mul 2
    rw [mul_zero] at this
    refine this.congr fun z => ?_
    by_cases hd : ℘' z = 0
    · simp [hd]
    · field_simp

/-- **`Φ : ℂ → E(ℂ)` is continuous.** At `Λ` by `continuousAt_uniformizationFun_of_mem`; off
`Λ`, on the open set `Λᶜ`, it is `affinePoint ∘ (℘, ℘′ / 2)` with `℘` and `℘′` holomorphic. -/
theorem continuous_uniformizationFun : Continuous uniformizationFun := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ Λ
  · exact continuousAt_uniformizationFun_of_mem hz
  · have hU : (Λ : Set ℂ)ᶜ ∈ 𝓝 z := ellipticPeriods.isClosed_lattice.isOpen_compl.mem_nhds hz
    have hev2 : uniformizationFun =ᶠ[𝓝 z] fun w => affinePoint ⟨_, affineCoord_mem w⟩ := by
      filter_upwards [hU] with w hw
      exact uniformizationFun_of_not_mem hw
    refine ContinuousAt.congr ?_ hev2.symm
    refine isOpenEmbedding_affinePoint.continuous.continuousAt.comp ?_
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have h1 := (ellipticPeriods.differentiableOn_weierstrassP.differentiableAt hU).continuousAt
    have h2 :=
      (ellipticPeriods.differentiableOn_derivWeierstrassP.differentiableAt hU).continuousAt
    exact h1.prodMk (h2.div_const 2)

/-- **The descent `ℂ ⧸ Λ → E(ℂ)` is continuous**, by `Continuous.quotient_lift` from
`continuous_uniformizationFun`. -/
theorem continuous_uniformizationQuot : Continuous uniformizationQuot :=
  continuous_uniformizationFun.quotient_lift _

end HodgeLadder.Tests
