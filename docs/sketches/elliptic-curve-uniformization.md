# Sketch: `elliptic-curve-uniformization`

Thinker sketch, 2026-11-28, `main` at `1e087e6` (Lean and Mathlib `v4.35.0-rc4`). Issue #336, node C3 of `docs/notes/2026-11-27-t1-plan.md`. This is a plan of attack; it proves nothing. Every Lean statement below elaborated with `sorry` proofs in a scratch file importing `HodgeLadder.Weierstrass.LatticeI`, `HodgeLadder.Tests.{EllipticCurvePoints,EllipticCurveCM,EllipticCurveWitness}` (`lake env lean`, about 8 s). As de-risking, the scratch also closed the proofs of U1, U2 (the order and both limits), U3 (g₂, g₃, the curve equation) and the two coordinate memberships of U5. Red team: pass with changes (`docs/sketches/elliptic-curve-uniformization.redteam.md`); changes 1 to 4 applied here, and the red team closed the whole chain in scratch with the three standard axioms.

## Statement

In words: let c > 0 be the real scale of `exists_real_scale` (c⁴ = g₂(ℤ[i])/4) and Λ = cℤ[i], the lattice of the period pair (c, ic). Then g₂(Λ) = 4, g₃(Λ) = 0, and there is a homeomorphism Φ : ℂ/Λ ≃ₜ E(ℂ) onto upstream's complex points of the plane cubic E : y²z = x³ − xz², with Φ 0 = [0 : 1 : 0], Φ z = [℘ z : ℘′ z / 2 : 1] for z ∉ Λ, and Φ(iz) = [i](Φ z) for the pinned [i] = `ellipticI`, (x, y) ↦ (−x, iy).

```lean
noncomputable def ellipticScale : ℝ := Classical.choose Weierstrass.exists_real_scale
noncomputable def ellipticPeriods : PeriodPair :=
  Period.smul (ellipticScale : ℂ) ellipticScale_ne_zero gaussianPair
noncomputable def ellipticUniformization :
    (ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup) ≃ₜ ComplexPoint ellipticCurve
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
          (ellipticUniformization (z : ℂ ⧸ ellipticPeriods.lattice.toAddSubgroup))
```

The rung's names live in `namespace HodgeLadder.Tests` under the module `HodgeLadder.Tests.EllipticCurveUniformization`; `ellipticScale` and `ellipticPeriods` are `HodgeLadder.Weierstrass` names; `affinePoint`, `ellipticCurveInfinity`, `ellipticI` are `HodgeLadder.Tests` names; `affineCoord_mem z : (℘ z, ℘′ z / 2) ∈ affineCurve` holds for every z (sub-rung U5). `Point.continuousMap ellipticI p = p ≫ ellipticI` is `rfl` (checked in scratch).

**Choice of c.** Real positive, `Classical.choose Weierstrass.exists_real_scale`. Any of the four roots c·iᵏ gives the same lattice, ℘ and Φ (`weierstrassP_congr`), so the root is immaterial for Φ and for the CM identity; the orientation is positive for every c (Im(ic/c) = 1). The real root makes the torus coordinates of C4 read Re z / c and Im z / c. The sign of ℘_Λ(c/2) = ±1 stays unknown (it needs ℘_{ℤ[i]}(1/2) > 0, rung O3 of the `weierstrass-lattice-i` red team, unneeded). A parametric form (any c ≠ 0 with c⁴ = g₂/4) costs the same proof; the fixed form keeps the quotient type closed, which C4 and C7 prefer.

**Lattice spelling.** `ℂ ⧸ L.lattice.toAddSubgroup` (`QuotientAddGroup`, quotient topology, coercion `QuotientAddGroup.mk`). `ℂ ⧸ L.lattice` is the `Submodule ℤ` quotient; it equals `ℂ ⧸ L.lattice.toAddSubgroup` with the same topology by `rfl` at default transparency and differs from it at reducible transparency, so instance search, `simp` and the `QuotientAddGroup` lemmas key on the `toAddSubgroup` spelling; use that one. Mathlib infers neither `CompactSpace` nor `T2Space` for it at the pin (checked); U1 supplies both (T2 through `QuotientAddGroup.instT3Space` once `IsClosed (L.lattice.toAddSubgroup : Set ℂ)` is an instance).

**Definitions against the literature.** Mathlib's ℘, ℘′, g₂ = 60G₄, g₃ = 140G₆ are those of [Silverman2009] ch. VI, junk value 0 on Λ (conventions row "Weierstrass ℘"). Silverman's map is z ↦ [℘ : ℘′ : 1] onto y² = 4x³ − g₂x − g₃; here y = ℘′/2 because the pinned cubic is y² = x³ − x, and (℘′/2)² = ℘³ − ℘ exactly when g₂ = 4, g₃ = 0.

## Why the ladder needs it

C4 `elliptic-curve-torus-data` takes T(s, t) = Φ(mk((s + ti)c)), of period 1 in s and t because c, ic ∈ Λ, and gₖ = θₖ ∘ Φ.symm with θ₁(mk z) = exp(2πi Re z / c), θ₂(mk z) = exp(2πi Im z / c), well defined because z ∈ Λ ↔ z/c ∈ ℤ[i] (`mem_smul_lattice`). It needs from this rung only the homeomorphism, the pins ω₁ = c, ω₂ = ic, and continuity of `QuotientAddGroup.mk`. The hypotheses of `Cup.torusEval_cup_sheafWinding` ask for continuity, periodicity and gₖ ∘ T = exp(2πi ·); "T nowhere locally constant" is no hypothesis there, so this rung leaves it out. C7 `elliptic-curve-cohomology` reads [i] as (s, t) ↦ (−t, s) from the CM conjunct: i(s + ti)c = (−t + si)c.

## Proof idea

1. **Scale (U3).** g₂(Λ) = c⁻⁴g₂(ℤ[i]) = 4 by `g₂_smul`; g₃(Λ) = 0 by `g₃_smul`, `g₃_gaussianPair`; then `derivWeierstrassP_sq` gives (℘′/2)² = ℘³ − ℘ off Λ. Iz ∈ Λ ↔ z ∈ Λ from `mem_smul_lattice` and `smul_I_gaussianPair_lattice`. ℘_Λ(iz) = c⁻²℘_{ℤ[i]}(iz/c) = −℘_Λ(z) and ℘′_Λ(iz) = i℘′_Λ(z) by `weierstrassP_smul`, `derivWeierstrassP_smul` at w = z/c and `gaussianPair_lattice_i`.
2. **Two total coordinate maps (U5).** affineCoord z = (℘ z, ℘′ z / 2) ∈ `affineCurve` for every z: off Λ by step 1, on Λ both junk values are 0 and (0, 0) is on y² = x³ − x. infinityCoord z = (℘ z / (℘′ z / 2), 1 / (℘′ z / 2)) ∈ `infinityCurve` for every z: where ℘′ z ≠ 0 by `affineToInfinity_mem`, elsewhere Lean's x/0 = 0 gives (0, 0), on w = u³ − uw².
3. **Φ on ℂ (U5).** uniformizationFun z = O for z ∈ Λ, `affinePoint (affineCoord z)` otherwise. Both junk values bite: affineCoord on Λ is the origin [0 : 0 : 1], so the branch on Λ is needed; infinityCoord at the half periods (℘′ = 0 off Λ) is (0, 0) = O, so `uniformizationFun z = infinityPoint (infinityCoord z)` holds exactly on Λ ∪ {℘′ ≠ 0} (on Λ by `ellipticCurveInfinity_eq`, elsewhere by `affinePoint_eq_infinityPoint`). Λ-periodic by `weierstrassP_add_coe`, `derivWeierstrassP_add_coe`; descends by `Quotient.lift` with `QuotientAddGroup.leftRel_apply`.
4. **Injective (bijective sub-rung).** O ∉ the chart z ≠ 0 (`ellipticCurveInfinity_not_mem_ellipticAffineOpen`, `affinePoint_mem`) separates Λ from Λᶜ; on Λᶜ, `isOpenEmbedding_affinePoint.injective` and `weierstrassP_derivWeierstrassP_eq_iff` (the factor 1/2 cancels) give z − w ∈ Λ, then `QuotientAddGroup.eq_iff_sub_mem`.
5. **Surjective.** A point off the chart z ≠ 0 is O = Φ 0 (`compl_ellipticAffineOpen`). Otherwise it is `affinePoint (x, y)` (`eq_affinePoint`); `weierstrassP_surjOn` gives z ∉ Λ with ℘ z = x, so (℘′ z / 2)² = y² and ℘′ z / 2 = ±y; for −y use −z (`weierstrassP_neg`, `derivWeierstrassP_neg`, −z ∉ Λ).
6. **Continuity off Λ.** On the open set Λᶜ (`isClosed_lattice`), Φ = affinePoint ∘ affineCoord with ℘, ℘′ continuous there (`differentiableOn_weierstrassP`, `differentiableOn_derivWeierstrassP`) and `affinePoint` continuous (open embedding).
7. **Continuity at l ∈ Λ (U2).** With t = z − l, ℘ = t⁻² + A, ℘′ = −2t⁻³ + B, A and B analytic at l (`weierstrassPExcept_add`, `derivWeierstrassPExcept_sub`, `analyticAt_derivWeierstrassPExcept`). So u = 2℘/℘′ = −t + O(t³) → 0, w = 2/℘′ = −t³ + O(t⁶) → 0, and ℘′ ≠ 0 on a punctured neighbourhood. In Lean: order of ℘′ at l is −3 (new, like Mathlib's `order_weierstrassP`), so ℘/℘′ has order 1 and ℘′⁻¹ order 3 (`meromorphicOrderAt_div`, `meromorphicOrderAt_inv`), both tend to 0 (`tendsto_zero_of_meromorphicOrderAt_pos`), and ℘′ → ∞ (`tendsto_cobounded_of_meromorphicOrderAt_neg`). Then Φ =ᶠ[𝓝 l] infinityPoint ∘ infinityCoord, and infinityCoord is continuous at l by `continuousWithinAt_compl_self` (its value at l is (0, 0) by junk division, equal to the limit). The coordinates (u, w) = (x/y, z/y) of the sketch's chart are these; O = (0, 0) there (`ellipticCurveInfinity_eq`).
8. **Compact (U1).** `IsZLattice.isCompact_range_of_periodic` on mk (continuous, Λ-periodic, surjective) gives `isCompact_univ`.
9. **Homeomorphism.** `Continuous.homeoOfEquivCompactToT2` on `Equiv.ofBijective`; E(ℂ) is T2 (`ellipticCurve_t2Space`).
10. **CM (U4 and the rung).** Off Λ: Φ(iz) = affinePoint(−℘ z, i℘′ z / 2) = affinePoint(℘ z, ℘′ z / 2) ≫ `ellipticI`, by `chartComplexPoint_comp_diagHom_eq` in chart 2 (`iScalars 2 = 1`). On Λ: iz ∈ Λ and O ≫ `ellipticI` = O, since `ellipticI` preserves the chart z ≠ 0 and has inverse `ellipticI`³ (`ellipticI_pow_four`), so it fixes the complement {O}.

**Signs.** The rung asserts Φ ∘ (i·) = [i] ∘ Φ for [i] = `Proj.map` of x ↦ −x, y ↦ iy (conventions row "Complex multiplication on E"), and holds for it because ℘ has weight −2 and ℘′ weight −3 (i⁻² = −1, i⁻³ = i). For [i]⁻¹ = [i]³, (x, y) ↦ (−x, −iy), it fails: the sign test `ellipticUniformization_I_mul_ne_inv` (in scratch) takes z = c/4, where ℘′(c/4) ≠ 0 (`derivWeierstrassP_quarter_ne_zero` with ω₁ = c), so i℘′/2 ≠ −i℘′/2 and `affinePoint` is injective. A weight-+3 slip in step 1 (℘′(iz) = −i℘′(z)) would make the statement true for [i]³ and false for [i]; the test catches it. Cross-check with row "Holomorphic form on E": Φ^*(dx/y) = 2 dz and (iz)^*(2 dz) = 2i dz match [i]^*ω = iω.

## What Mathlib has

`PeriodPair`, `.lattice`, `.weierstrassP`, `.derivWeierstrassP`, `.g₂`, `.g₃`, `derivWeierstrassP_sq`, `weierstrassP_coe`, `derivWeierstrassP_coe`, `weierstrassP_add_coe`, `derivWeierstrassP_add_coe`, `weierstrassP_neg`, `derivWeierstrassP_neg`, `differentiableOn_weierstrassP`, `differentiableOn_derivWeierstrassP`, `isClosed_lattice`, `compl_lattice_sdiff_singleton_mem_nhds`, `order_weierstrassP`, `meromorphic_weierstrassP`, `meromorphic_derivWeierstrassP`, `derivWeierstrassPExcept_sub`, `analyticAt_derivWeierstrassPExcept` (all `PeriodPair.`, `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`); `IsZLattice.isCompact_range_of_periodic`; `meromorphicOrderAt_eq_int_iff`, `meromorphicOrderAt_inv`, `meromorphicOrderAt_div`, `tendsto_zero_of_meromorphicOrderAt_pos`, `tendsto_cobounded_of_meromorphicOrderAt_neg`; `continuousWithinAt_compl_self`; `QuotientAddGroup.eq_iff_sub_mem`, `QuotientAddGroup.mk_surjective`, `QuotientAddGroup.instT3Space`; `Continuous.homeoOfEquivCompactToT2`, `Equiv.ofBijective`. Upstream: `Point.continuousMap`, `IsProjective.complexPoint_compactSpace`.

Project (checked): `weierstrassP_derivWeierstrassP_eq_iff`, `weierstrassP_surjOn`, `derivWeierstrassP_quarter_ne_zero`, `Period.smul`, `weierstrassP_smul`, `derivWeierstrassP_smul`, `g₂_smul`, `g₃_smul`, `mem_smul_lattice`, `weierstrassP_congr`, `smul_I_gaussianPair_lattice`, `Weierstrass.{gaussianPair_lattice_i, g₃_gaussianPair, g₂_gaussianPair_ne_zero, exists_real_scale}`; `Tests.{affineCurve, infinityCurve, affinePoint, infinityPoint, isOpenEmbedding_affinePoint, isOpenEmbedding_infinityPoint, affineToInfinity_mem, affinePoint_eq_infinityPoint, eq_affinePoint, compl_ellipticAffineOpen, ellipticCurveInfinity_eq, ellipticCurveInfinity_not_mem_ellipticAffineOpen, affinePoint_mem, chartComplexPoint_comp_diagHom_eq, ellipticI, iScalars, ellipticI_pow_four, ellipticCurve_t2Space}`.

## What is missing

The order −3 of ℘′ at Λ and the two limits; `CompactSpace` and the `IsClosed` instance for ℂ ⧸ Λ; the scaled lattice; the point action of `ellipticI` on `affinePoint` and on O; the map, its bijectivity and continuity.

## Sub-rungs

Statements elaborated in the scratch file of the header (namespace `HodgeLadder.Scratch` there; drop `Scratch` on posting; the text goes into the posting PR). Posted in the ledger with the red-team verdict.

| Id | Statements | Size | Depends on | Ready |
|---|---|---|---|---|
| `period-quotient-compact` | instance `isClosed_lattice_toAddSubgroup : IsClosed (L.lattice.toAddSubgroup : Set ℂ)`; `compactSpace_quotient (L : PeriodPair) : CompactSpace (ℂ ⧸ L.lattice.toAddSubgroup)` (general) | 25 lines | none | yes |
| `weierstrass-pole-limits` | `order_derivWeierstrassP L l₀ (h : l₀ ∈ L.lattice) : meromorphicOrderAt L.derivWeierstrassP l₀ = -3`; `tendsto_weierstrassP_div_derivWeierstrassP`, `tendsto_inv_derivWeierstrassP` (`Tendsto _ (𝓝[≠] l₀) (𝓝 0)`); `eventually_derivWeierstrassP_ne_zero : ∀ᶠ z in 𝓝[≠] l₀, z ∉ L.lattice ∧ L.derivWeierstrassP z ≠ 0` (general) | 50 lines | none | yes |
| `elliptic-lattice-scaled` | `ellipticScale`, `ellipticScale_pos`, `ellipticScale_ne_zero`, `ellipticPeriods`, `ellipticPeriods_ω₁`, `ellipticPeriods_ω₂`, `ellipticPeriods_g₂ : _ = 4`, `ellipticPeriods_g₃ : _ = 0`, `ellipticPeriods_curve`, `I_mul_mem_ellipticPeriods_iff`, `ellipticPeriods_weierstrassP_I_mul`, `ellipticPeriods_derivWeierstrassP_I_mul` | 70 lines | `weierstrass-lattice-i`, `period-pair-normalize` | yes |
| `elliptic-cm-points` | `affineI_mem`, `affinePoint_comp_ellipticI p : affinePoint p ≫ ellipticI = affinePoint ⟨(-p.1.1, I * p.1.2), _⟩`, `ellipticCurveInfinity_comp_ellipticI : ellipticCurveInfinity ≫ ellipticI = ellipticCurveInfinity`, `continuousMap_ellipticI_apply` | 50 lines | `elliptic-curve-cm`, `elliptic-curve-points` | yes |
| `elliptic-uniformization-map` | `affineCoord_mem`, `infinityCoord_mem`, `uniformizationFun`, `uniformizationFun_of_mem`, `uniformizationFun_of_not_mem`, `uniformizationFun_eq_infinityPoint (hz : z ∈ Λ ∨ ℘' z ≠ 0)`, `uniformizationFun_add_mem`, `uniformizationQuot`, `uniformizationQuot_mk` | 70 lines | `elliptic-lattice-scaled`, `elliptic-curve-points` | after U3 |
| `elliptic-uniformization-bijective` | `uniformizationQuot_injective`, `uniformizationQuot_surjective` | 70 lines | map, `weierstrass-two-to-one`, `weierstrass-surjective` | after map |
| `elliptic-uniformization-continuous` | `continuousAt_uniformizationFun_of_mem`, `continuous_uniformizationFun`, `continuous_uniformizationQuot` | 70 lines | map, `weierstrass-pole-limits` | after both |
| `elliptic-curve-uniformization` | `ellipticUniformization`, `_apply_of_not_mem`, `_zero`, `_I_mul`, `elliptic_curve_uniformization`; tests `ellipticUniformization_I_mul_ne_inv`, `uniformizationFun_half_ne_infinityPoint` | 80 lines | `period-quotient-compact`, `elliptic-lattice-scaled`, `elliptic-cm-points`, map, bijective, continuous, `weierstrass-two-to-one`, `elliptic-curve-witness` | after all |

Junk-value test of the rung (red team, change 4; proved in the red team's scratch):

```lean
/-- **The infinity-chart form needs its hypothesis**: at the half period `c/2`, `℘′ = 0` and
`infinityPoint (infinityCoord (c/2)) = O` by `x / 0 = 0`, while `Φ (c/2)` is an affine point. -/
theorem uniformizationFun_half_ne_infinityPoint :
    uniformizationFun ((Weierstrass.ellipticScale : ℂ) / 2) ≠
      infinityPoint ⟨_, infinityCoord_mem ((Weierstrass.ellipticScale : ℂ) / 2)⟩
```

Modules: `HodgeLadder.Period.Quotient` (namespace `HodgeLadder.Period`), `HodgeLadder.Weierstrass.Pole` (namespace `HodgeLadder`), `HodgeLadder.Weierstrass.LatticeScaled` (namespace `HodgeLadder.Weierstrass`), `HodgeLadder.Tests.EllipticCurveCMPoints`, `HodgeLadder.Tests.EllipticUniformizationMap`, `HodgeLadder.Tests.EllipticUniformizationBijective`, `HodgeLadder.Tests.EllipticUniformizationContinuous`, `HodgeLadder.Tests.EllipticCurveUniformization` (the last five in namespace `HodgeLadder.Tests`). The first two are general lemmas kept local (rows in `docs/gaps.md`). Do not use `tools/next.py`'s fallback `HodgeLadder/Elliptic/Curve/`. Optional tests for the rung: Φ(c/2) and Φ(ic/2) are the two-torsion points (±1, 0) in some order (℘′ = 0 there by `derivWeierstrassP_eq_zero_of_two_mul_mem`), swapped by [i]; Φ(c/2) ≠ Φ 0.

## Sources

[Silverman2009] ch. VI: uniformization by ℘ and ℘′, the Weierstrass equation of ℂ/Λ, ℘(iz) = −℘(z) on iΛ = Λ (locators unverified). Compact-to-Hausdorff, the Laurent expansion at Λ and the junk-value analysis are standard (unverified, no key).
