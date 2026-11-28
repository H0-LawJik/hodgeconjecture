# Red team: `elliptic-curve-uniformization`

**Verdict: pass with changes.** The rung statement is Silverman's uniformization for the square lattice in the normalization of the pinned cubic, with every sign and scalar matching the pinned definitions. The statement pins Φ on all of ℂ ⧸ Λ, so it has no slack. It gives C4 and C7 what they ask of this rung. The changes: module paths and namespace (the `HodgeLadder/Elliptic/` fallback has been rejected by four earlier red teams), one wrong sentence about the quotient spelling, two missing `depends_on` edges, three declarations added to the posted lists, one junk-value test, and the conventions and gaps rows. None of them touches a statement. The scratch statements close: the red team proved all 21 open items in scratch, so the rung is closed there with the three standard axioms (finding 10).

Statement pass, 2026-11-28. Sketch `docs/sketches/elliptic-curve-uniformization.md` on `main` at 11d3159 (header says 1e087e6; no pin change between the two, nor up to the current `HEAD`: `lakefile.toml` and `lake-manifest.json` untouched since 1e087e6). Scratch: the thinker's `Uniformization.lean` copied into a red-team directory under the session scratchpad and run with `lake env lean` (6 s as given, 9 s with every proof closed); deleted afterwards. The closed file is kept for the prover in the red-team session's local scratchpad as `Uniformization.closed.lean` (443 lines, namespace `HodgeLadder.Scratch`; local path withheld from this public file).

## Findings

1. **Statement against the literature (question 1).** `Silverman2009` ch. VI (locators unverified): for a lattice Λ, z ↦ [℘(z) : ℘′(z) : 1] for z ∉ Λ and 0 ↦ [0 : 1 : 0] is a complex-analytic isomorphism ℂ/Λ → E_Λ : y² = 4x³ − g₂x − g₃, and ℘(μz; μΛ) = μ⁻²℘(z; Λ). Field by field:
   - ℘, ℘′, g₂ = 60G₄, g₃ = 140G₆: Mathlib's, the same (conventions rows "Weierstrass ℘ of a period pair", "Period-pair normalization and homogeneity of ℘"). Junk values ℘ = ℘′ = 0 on Λ; the statement evaluates ℘ only at z ∉ Λ.
   - Target curve: the pinned E : y²z = x³ − xz², chart z ≠ 0 the set y² = x³ − x. Silverman's (X, Y) = (℘, ℘′) on Y² = 4X³ − 4X (g₂ = 4, g₃ = 0) maps to (x, y) = (X, Y/2), and Y² = 4X³ − 4X becomes y² = x³ − x exactly. The statement's `affinePoint ⟨(℘ z, ℘′ z / 2), _⟩` is that map composed with Silverman's. `ellipticPeriods_curve` proves (℘′/2)² = ℘³ − ℘ off Λ from Mathlib's `derivWeierstrassP_sq` (checked by the thinker; recompiled).
   - Λ = cℤ[i] with c > 0 real, c⁴ = g₂(ℤ[i])/4: g₂(Λ) = c⁻⁴g₂(ℤ[i]) = 4 and g₃(Λ) = 0 (`g₂_smul`, `g₃_smul`, weights −4, −6). Recompiled.
   - Origin: Φ 0 = [0 : 1 : 0] = `ellipticCurveInfinity`, Silverman's O.
   - CM: Φ(iz) = [i]Φ(z) with [i](x, y) = (−x, iy), the pinned `ellipticI` (row "Complex multiplication on E"). Silverman's [i] on y² = x³ − x is (x, y) ↦ (−x, iy) (ch. III, unverified locator), the same.

   The ledger title ("Λ = c·ℤ[i] with g₂ = 4, a homeomorphism Φ : ℂ ⧸ Λ ≃ₜ ellipticCurve(ℂ) with Φ z = [℘ z : ℘′ z / 2 : 1] off Λ and Φ (i z) = ellipticI (Φ z)") matches the statement; the statement adds ω₁ = c, ω₂ = ic, 0 < c, g₃ = 0 and Φ 0 = O, all consistent with it.

2. **What C4 and C7 need (question 1, consumers).**
   - C4 `elliptic-curve-torus-data` needs `T : C(ℝ × ℝ, ComplexPoint ellipticCurve)`, periods 1, and g₁, g₂ with gₖ ∘ T = exp(2πi ·) (the six hypotheses of `HodgeLadder.Cup.torusEval_cup_sheafWinding`, read in `HodgeLadder/Cup/OddDegree.lean`). From this rung: Φ (continuous, as a `Homeomorph`), Φ.symm (continuous, in `≃ₜ`), ω₁ = c and ω₂ = ic (so c, ic ∈ Λ by Mathlib `ω₁_mem_lattice`, `ω₂_mem_lattice`, and z ∈ Λ ↔ ∃ m n : ℤ, m c + n·ic = z by Mathlib `PeriodPair.mem_lattice`), and c real (θ₁(mk z) = exp(2πi Re z / c) needs Re((s + ti)c) = sc). All present. "T nowhere locally constant" is no hypothesis of the consumer theorem; correct to leave it out.
   - C7 `elliptic-curve-cohomology` needs h : E(ℂ) ≃ₜ `torus 2` (= `TopCat.of (UnitAddTorus (Fin 2))`) with h ∘ ellipticI = rot ∘ h for `homeoWinding_pullback_of_comm_rot (h) (e) (he : ∀ y, h (e y) = rot (h y))`. With h = ψ ∘ Φ.symm and ψ(mk(sc + t·ic)) = (s, t), the CM conjunct gives h(ellipticI(Φ(mk z))) = ψ(mk(iz)), and i(sc + t·ic) = −tc + s·ic, so h ∘ ellipticI = rot ∘ h with rot(s, t) = (−t, s). The title's ellipticI^* x₁ = −x₂, ellipticI^* x₂ = x₁ follows, matching row "Winding-class pullback and the rotation of T²". Nothing is missing from this rung. The homeomorphism ψ : ℂ ⧸ Λ ≃ₜ UnitAddTorus (Fin 2) is in no rung yet (observation O1).
   - `Point.continuousMap ellipticI p = p ≫ ellipticI` is `rfl` (recompiled), so the conjunct is the point action that `elliptic-curve-cm` pins.

3. **Hypotheses (question 2).** None: the rung is a closed statement about `ellipticPeriods`, `ellipticUniformization`. The only existential input, `Weierstrass.exists_real_scale`, is checked.

4. **Trivial truth (question 3).** The conjuncts Φ 0 = O and Φ(mk z) = affinePoint(℘ z, ℘′ z/2) for z ∉ Λ determine Φ on every class (mk z = 0 when z ∈ Λ), and bijectivity and continuity live in the type `≃ₜ`, so any `ellipticUniformization` meeting the theorem is the real Φ. Ten-line attempts: the CM conjunct alone holds for no constant map (`ellipticI` moves (i, 1 − i), `ellipticCurvePointI_comp_ellipticI`), and the apply conjunct needs the values of ℘. Nothing unfolds to `True`, no `ℕ∞` coercion, no empty index type. Ledger must name `ellipticUniformization` itself so the checker prints its axioms (the posted table does).

5. **Junk-value design (question asked).** Honest. `affineCoord z = (℘ z, ℘′ z / 2)` on Λ is (0, 0), the origin [0 : 0 : 1] of E, a point different from O; so the branch on Λ in `uniformizationFun` is required and is there. `infinityCoord z = (℘ z / (℘′ z / 2), 1 / (℘′ z / 2))` is (0, 0) = O wherever ℘′ z = 0, by Lean's x/0 = 0. The identity `uniformizationFun z = infinityPoint (infinityCoord z)` holds exactly on Λ ∪ {℘′ ≠ 0}; the red team proved it under that hypothesis, and proved it **false** at the half period c/2 (z ∉ Λ, ℘′(c/2) = 0 by `derivWeierstrassP_eq_zero_of_two_mul_mem`, Φ(c/2) in the chart z ≠ 0 and O off it). So the disjunct hypothesis carries weight; that probe should enter as a test (change 4). `infinityCoord_mem` holds for every z (junk case (0, 0) on w = u³ − uw²), proved.

6. **Continuity at Λ (question asked).** Every name in the sketch's Mathlib list exists at the pin with the expected shape (`#check` in scratch): `meromorphicOrderAt_eq_int_iff`, `meromorphicOrderAt_inv`, `meromorphicOrderAt_div`, `tendsto_zero_of_meromorphicOrderAt_pos`, `tendsto_cobounded_of_meromorphicOrderAt_neg`, `continuousWithinAt_compl_self`, `PeriodPair.{derivWeierstrassPExcept_sub, analyticAt_derivWeierstrassPExcept, compl_lattice_sdiff_singleton_mem_nhds, differentiableOn_weierstrassP, differentiableOn_derivWeierstrassP, order_weierstrassP, meromorphic_weierstrassP, meromorphic_derivWeierstrassP}`, `IsZLattice.isCompact_range_of_periodic`, `QuotientAddGroup.{eq_iff_sub_mem, mk_surjective, instT3Space, leftRel_apply}`, `Continuous.homeoOfEquivCompactToT2`. The orders are right: ℘′ = −2t⁻³ + O(1) has order −3 (proved by the thinker, recompiled), ℘/℘′ order −2 − (−3) = 1, ℘′⁻¹ order 3. The red team closed `eventually_derivWeierstrassP_ne_zero` (from `compl_lattice_sdiff_singleton_mem_nhds` and `Tendsto.eventually_ne_cobounded`) and `continuousAt_uniformizationFun_of_mem` exactly along step 7 (35 lines: `eventually_nhdsWithin_iff` for the `=ᶠ[𝓝 l]`, `IsInducing.subtypeVal.continuousAt_iff`, `continuousWithinAt_compl_self`, `Tendsto.prodMk_nhds`, the two limits times 2). `weierstrassPExcept_add`, cited in step 7, is not needed.

7. **Signs (question 4 and question 6).** The CM conjunct was proved in scratch from `ellipticPeriods_weierstrassP_I_mul` (℘(iz) = −℘(z), weight −2 at i: i⁻² = −1) and `ellipticPeriods_derivWeierstrassP_I_mul` (℘′(iz) = i℘′(z), weight −3: i⁻³ = i), both proved through `weierstrassP_smul`, `derivWeierstrassP_smul` at w = z/c and `gaussianPair_lattice_i`, and from `affinePoint_comp_ellipticI` (proved: `chartComplexPoint_comp_diagHom_eq` in chart 2, (c₀, c₁) = (−1, i), `iScalars 2 = 1`). The sign test `ellipticUniformization_I_mul_ne_inv` was proved: at z = c/4, ℘′(c/4) ≠ 0 (`derivWeierstrassP_quarter_ne_zero` with ω₁ = c), the y-coordinates compare as i℘′/2 against i³℘′/2 = −i℘′/2, and `isOpenEmbedding_affinePoint.injective` separates them. A weight +3 slip (℘′(iz) = −i℘′(z)) would make the rung true for [i]³ and the test fail; the test catches it. Cross-check with row "Holomorphic form on E": ω = dx/y, x = ℘, y = ℘′/2, so Φ^*ω = ℘′ dz/(℘′/2) = 2 dz; (i·)^*(2 dz) = 2i dz = Φ^*(iω), which is [i]^*ω = iω. For [i]³ the right side would be −2i dz. Consistent. The choice of root c among c·iᵏ does not enter Φ or the CM identity (`weierstrassP_congr`, one lattice); the real root enters only C4's Re/Im coordinates, which the statement supports with c : ℝ and 0 < c.

8. **Quotient spelling and instances (question 5).** `ℂ ⧸ L.lattice.toAddSubgroup` elaborates; `T2Space` and `CompactSpace` are not inferred without help (confirmed: both fail to synthesize). With the instance `IsClosed (L.lattice.toAddSubgroup : Set ℂ)`, `T2Space` comes from `QuotientAddGroup.instT3Space` (recompiled). Mathlib has no `CompactSpace` instance for a quotient by a lattice (`Topology/Algebra/Group/Quotient.lean` needs `CompactSpace G`); no clash. The sketch's sentence "`ℂ ⧸ L.lattice` would be the `Submodule ℤ` quotient, a different type" is inaccurate: `(ℂ ⧸ L.lattice) = (ℂ ⧸ L.lattice.toAddSubgroup)` and the two topologies agree by `rfl` at default transparency (checked); `with_reducible rfl` fails, so instance search, `simp` and the `QuotientAddGroup` lemmas key on the `toAddSubgroup` spelling. The advice holds; the reason changes (change 2). The new instance concerns no upstream statement (upstream has no `PeriodPair`), so decision 0003's rule on instances is respected.

9. **Interface (question 4), checked rung (question 5).** Not applicable: no structure; nothing checked yet. `tools/check.py` does not apply to a statement pass.

10. **The split (question 6) and a closed proof.** The red team closed all 21 open items of the scratch file; `#print axioms` on `elliptic_curve_uniformization` and on `ellipticUniformization_I_mul_ne_inv` gives `[propext, Classical.choice, Quot.sound]`. Sizes by sub-rung in the closed file: period-quotient-compact 18 lines, weierstrass-pole-limits 40, elliptic-lattice-scaled 65, elliptic-uniformization-map 75, -bijective 42, -continuous 52, elliptic-cm-points 28, the rung 85; the sketch's estimates hold. The seven ids are unused in the ledger. Dependencies:
    - `elliptic-uniformization-map` uses `affinePoint`, `infinityPoint`, `affineToInfinity_mem`, `affinePoint_eq_infinityPoint`, `ellipticCurveInfinity_eq` (rung `elliptic-curve-points`), absent from its `depends_on` and from the one of `elliptic-lattice-scaled` (change 3).
    - `elliptic-uniformization-bijective` uses `HodgeLadder.weierstrassP_surjOn` (rung `weierstrass-surjective`, module `HodgeLadder.General.WeierstrassSurjective`) directly; it reaches it through `weierstrass-two-to-one`, so this edge is for accuracy (change 3).
    - The rung uses `ellipticCurve_t2Space` (rung `elliptic-curve-witness`), `derivWeierstrassP_quarter_ne_zero` and `derivWeierstrassP_eq_zero_of_two_mul_mem` (rung `weierstrass-two-to-one`) and the lattice pins of `elliptic-lattice-scaled` directly (change 3).
    - Placement: `HodgeLadder.Elliptic.Curve.*` is `tools/next.py`'s fallback shape. The red teams of `plane-cubic-subscheme`, `elliptic-curve-smooth` (which deleted `HodgeLadder/Elliptic/`), `elliptic-curve-cm` and `elliptic-curve-integral` put elliptic-curve modules in `HodgeLadder/Tests/` in namespace `HodgeLadder.Tests`, beside `affinePoint` and `ellipticI`. The general lemmas go where the sketch says: `HodgeLadder/Period/Quotient.lean` (next to `Period/Pair/Normalize.lean`, `Period/FundamentalRectangle.lean`) and `HodgeLadder/Weierstrass/Pole.lean` (next to `TwoToOne.lean`, namespace `HodgeLadder` as there). The scaled lattice has no curve in it (the curve equation is an identity in ℂ) and belongs beside `exists_real_scale`: `HodgeLadder/Weierstrass/LatticeScaled.lean`, namespace `HodgeLadder.Weierstrass` (change 1).
    - Readiness: `period-quotient-compact`, `weierstrass-pole-limits`, `elliptic-lattice-scaled`, `elliptic-cm-points` are ready now (all dependencies checked); `elliptic-uniformization-map` after `elliptic-lattice-scaled`; `-bijective` after the map; `-continuous` after the map and `weierstrass-pole-limits`; the rung after all.

11. **Conventions (question 6).** Used and checked against `docs/conventions.md`: Mathlib ℘, ℘′, G, g₂ = 60G₄, g₃ = 140G₆ and junk 0 on Λ (row "Weierstrass ℘ of a period pair"); weights −2, −3, −4, −6 and the basis (c, ic) with μ = c⁻¹ (row "Period-pair normalization and homogeneity of ℘"); E, charts, y = ℘′/2, O = (u, w) = (0, 0) (row "Plane cubic E and its charts"); [i] = (x, y) ↦ (−x, iy), Proj.map contravariant, point action p ↦ p ≫ ellipticI (row "Complex multiplication on E"); Φ^*ω = 2 dz (row "Holomorphic form on E"); the orientation Im(ω₂/ω₁) = 1 and rot (row "Winding-class pullback and the rotation of T²"). Missing: a row for Φ itself, with the junk analysis of finding 5 and Lean's x/0 = 0 in the chart y ≠ 0 (change 5). Truth depends on them: the rung is a set of equalities of points; the factor 1/2 on ℘′ (with ℘′ the pair is off y² = x³ − x and the membership proof fails), the sign of [i] (test), and g₂ = 4 (Mathlib's 60G₄ and the factor 4 of `derivWeierstrassP_sq`) all enter exactly.

12. **Equality first (question 7).** Every conjunct is an exact equality; no scalar is discharged up to a unit. The CM conjunct is an identity of points, exact for [i] and false for [i]³.

13. **Non-vacuity (question 7b).** `ellipticUniformization_I_mul_ne_inv` (posted, proved in scratch) fails if the CM conjunct were trivially true for every automorphism. The junk test of change 4 fails if the infinity-chart form held without its hypothesis. Optional tests from the sketch (Φ(c/2), Φ(ic/2) are (±1, 0) swapped by [i]; Φ(c/2) ≠ Φ 0) are cheap and pin the two-torsion labels, which depend on the unknown sign of ℘_Λ(c/2); left optional.

14. **Pin drift (question 8).** None: no pin change from 1e087e6 to `HEAD`; the scratch ran on the current build.

## Required changes

1. **Module paths and namespaces.** In the sketch, replace the "Modules:" line by:
   "Modules: `HodgeLadder.Period.Quotient` (namespace `HodgeLadder.Period`), `HodgeLadder.Weierstrass.Pole` (namespace `HodgeLadder`), `HodgeLadder.Weierstrass.LatticeScaled` (namespace `HodgeLadder.Weierstrass`), `HodgeLadder.Tests.EllipticCurveCMPoints`, `HodgeLadder.Tests.EllipticUniformizationMap`, `HodgeLadder.Tests.EllipticUniformizationBijective`, `HodgeLadder.Tests.EllipticUniformizationContinuous`, `HodgeLadder.Tests.EllipticCurveUniformization` (the last five in namespace `HodgeLadder.Tests`). The first two are general lemmas kept local (rows in `docs/gaps.md`). Do not use `tools/next.py`'s fallback `HodgeLadder/Elliptic/Curve/`."
   and in the paragraph after the Lean block replace "All names live in `namespace HodgeLadder` under the module `HodgeLadder.Elliptic.Curve.Uniformization`" by "The rung's names live in `namespace HodgeLadder.Tests` under the module `HodgeLadder.Tests.EllipticCurveUniformization`; `ellipticScale` and `ellipticPeriods` are `HodgeLadder.Weierstrass` names".

2. **Quotient spelling.** In the sketch, paragraph "Lattice spelling", replace "`ℂ ⧸ L.lattice` would be the `Submodule ℤ` quotient, a different type; avoid it." by "`ℂ ⧸ L.lattice` is the `Submodule ℤ` quotient; it equals `ℂ ⧸ L.lattice.toAddSubgroup` with the same topology by `rfl` at default transparency and differs from it at reducible transparency, so instance search, `simp` and the `QuotientAddGroup` lemmas key on the `toAddSubgroup` spelling; use that one."

3. **Dependencies.** In the sub-rung table, set the "Depends on" cell of `elliptic-uniformization-map` to "`elliptic-lattice-scaled`, `elliptic-curve-points`", of `elliptic-uniformization-bijective` to "map, `weierstrass-two-to-one`, `weierstrass-surjective`", and of `elliptic-curve-uniformization` to "`period-quotient-compact`, `elliptic-lattice-scaled`, `elliptic-cm-points`, map, bijective, continuous, `weierstrass-two-to-one`, `elliptic-curve-witness`". The ledger entries below carry these.

4. **Declarations and the junk test.** Add to `period-quotient-compact` the instance name `isClosed_lattice_toAddSubgroup`; to `elliptic-lattice-scaled` `ellipticScale_ne_zero`; to `elliptic-uniformization-continuous` `continuousAt_uniformizationFun_of_mem` (continuity at l ∈ Λ, the step-7 lemma); to `elliptic-cm-points` `continuousMap_ellipticI_apply`; to the rung the test
   ```lean
   /-- **The infinity-chart form needs its hypothesis**: at the half period `c/2`, `℘′ = 0` and
   `infinityPoint (infinityCoord (c/2)) = O` by `x / 0 = 0`, while `Φ (c/2)` is an affine point. -/
   theorem uniformizationFun_half_ne_infinityPoint :
       uniformizationFun ((Weierstrass.ellipticScale : ℂ) / 2) ≠
         infinityPoint ⟨_, infinityCoord_mem ((Weierstrass.ellipticScale : ℂ) / 2)⟩
   ```
   (proved in the closed scratch file, 14 lines, as an `example` at its end).

5. **Conventions row.** Add to `docs/conventions.md`, after row "Complex multiplication on E":
   "| Uniformization Φ of E | this repository, `HodgeLadder.Weierstrass.ellipticScale`, `ellipticPeriods` (`HodgeLadder/Weierstrass/LatticeScaled.lean`, rung `elliptic-lattice-scaled`); `HodgeLadder.Tests.affineCoord_mem`, `infinityCoord_mem`, `uniformizationFun`, `uniformizationQuot` (`HodgeLadder/Tests/EllipticUniformizationMap.lean`); `ellipticUniformization` (`HodgeLadder/Tests/EllipticCurveUniformization.lean`, rung `elliptic-curve-uniformization`) | Λ = cℤ[i] with c = `Classical.choose Weierstrass.exists_real_scale` real, c > 0, c⁴ = g₂(ℤ[i])/4, basis (ω₁, ω₂) = (c, ic), Im(ω₂/ω₁) = 1; g₂(Λ) = 4, g₃(Λ) = 0; Φ : ℂ ⧸ Λ.toAddSubgroup ≃ₜ E(ℂ), Φ 0 = O = [0 : 1 : 0], Φ z = [℘ z : ℘′ z / 2 : 1] for z ∉ Λ (Silverman's (℘, ℘′) on Y² = 4X³ − 4X composed with (X, Y) ↦ (X, Y/2)); Φ(iz) = [i]Φ(z) for `ellipticI`; junk values: (℘, ℘′/2) = (0, 0), the origin [0 : 0 : 1], on Λ, so Φ branches on Λ; in the chart y ≠ 0, (℘/(℘′/2), 1/(℘′/2)) is (0, 0) = O wherever ℘′ = 0 (x/0 = 0), so Φ equals the infinity-chart form exactly on Λ ∪ {℘′ ≠ 0} and differs from it at the half periods; Φ^*(dx/y) = 2 dz (argued, not statable at the pin) | the CM identity (false for [i]³: `ellipticUniformization_I_mul_ne_inv`); the apply lemma (with ℘′ in place of ℘′/2 the pair is off y² = x³ − x); `uniformizationFun_eq_infinityPoint` (false without its hypothesis: `uniformizationFun_half_ne_infinityPoint`); C4's coordinates Re z / c, Im z / c (need c real); C7's matrix of ellipticI^* (needs ω₂ = iω₁ and the CM identity). The root c·iᵏ enters neither Φ nor the CM identity | proved in scratch with the three standard axioms, the sign test at z = c/4 and the junk test at c/2 included (red team 2026-11-28, `elliptic-curve-uniformization`) |"

6. **Gaps rows.** Add to `docs/gaps.md` "General lemmas kept local", in the Weierstrass and period group:
   "| `HodgeLadder.Period.isClosed_lattice_toAddSubgroup` (instance), `compactSpace_quotient` (ℂ ⧸ Λ is compact and, through `QuotientAddGroup.instT3Space`, Hausdorff, for every `PeriodPair`) | `HodgeLadder.Period.Quotient` | 0 | Mathlib at the pin has `PeriodPair.isClosed_lattice` on the `Submodule` spelling and `IsZLattice.isCompact_range_of_periodic`, and no `CompactSpace` or `IsClosed` instance on `L.lattice.toAddSubgroup`; at a pin bump check `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` and `Algebra/Module/ZLattice/` for a quotient instance; rung `period-quotient-compact` | 2026-11-28 |"
   and
   "| `HodgeLadder.order_derivWeierstrassP` (℘′ has order −3 at Λ), `tendsto_weierstrassP_div_derivWeierstrassP`, `tendsto_inv_derivWeierstrassP` (℘/℘′ → 0 and 1/℘′ → 0 on the punctured neighbourhood of a lattice point), `eventually_derivWeierstrassP_ne_zero` | `HodgeLadder.Weierstrass.Pole` | 0 | Mathlib at the pin has `order_weierstrassP` (order −2) and no order for ℘′; the companion belongs next to it in `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`; at a bump check that file for `order_derivWeierstrassP`; rung `weierstrass-pole-limits` | 2026-11-28 |"
   (layers: neither file imports another kept-local file, so 0; confirm with `python3 tools/pinwalk.py` when the files exist).

7. **Ledger.** Add the seven entries and edit the rung's entry as below; add the seven roadmap rows; open the issues from the gap template.

### Ledger entries

```json
{
 "id": "period-quotient-compact",
 "title": "For every PeriodPair L, IsClosed (L.lattice.toAddSubgroup : Set ℂ) as an instance and CompactSpace (ℂ ⧸ L.lattice.toAddSubgroup); T2Space follows by QuotientAddGroup.instT3Space",
 "status": "open",
 "kind": "foundation",
 "module": "HodgeLadder.Period.Quotient",
 "declarations": [],
 "depends_on": [],
 "contributors": [],
 "note": "Sketch: docs/sketches/elliptic-curve-uniformization.md (sub-rung U1); text in the sketch's scratch, proof closed there. General lemma kept local (decision 0011): row in docs/gaps.md. Route: IsZLattice.isCompact_range_of_periodic on QuotientAddGroup.mk (continuous, Λ-periodic by QuotientAddGroup.eq_iff_sub_mem, surjective). Neither instance is inferred at the pin (checked). No sign. Size: small (about 20 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)."
}
```

```json
{
 "id": "weierstrass-pole-limits",
 "title": "For every PeriodPair L and l₀ ∈ L.lattice: meromorphicOrderAt L.derivWeierstrassP l₀ = -3, ℘/℘′ → 0 and (℘′)⁻¹ → 0 along 𝓝[≠] l₀, and eventually z ∉ L.lattice ∧ ℘′ z ≠ 0 on 𝓝[≠] l₀",
 "status": "open",
 "kind": "foundation",
 "module": "HodgeLadder.Weierstrass.Pole",
 "declarations": [],
 "depends_on": [],
 "contributors": [],
 "note": "Sketch: docs/sketches/elliptic-curve-uniformization.md (sub-rung U2); statements order_derivWeierstrassP, tendsto_weierstrassP_div_derivWeierstrassP, tendsto_inv_derivWeierstrassP, eventually_derivWeierstrassP_ne_zero, all closed in scratch. Order −3 by meromorphicOrderAt_eq_int_iff with g = (z − l₀)³ ℘′_{except l₀} − 2 (derivWeierstrassPExcept_sub, analyticAt_derivWeierstrassPExcept), like Mathlib's order_weierstrassP; then meromorphicOrderAt_div, meromorphicOrderAt_inv (orders 1 and 3), tendsto_zero_of_meromorphicOrderAt_pos, tendsto_cobounded_of_meromorphicOrderAt_neg. Conventions row \"Divisor and logarithmic derivative\" (order of a pole negative). General lemma kept local: row in docs/gaps.md. Size: small (about 40 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)."
}
```

```json
{
 "id": "elliptic-lattice-scaled",
 "title": "The period pair (c, ic) of y² = x³ − x: c > 0 real with c⁴ = g₂(ℤ[i])/4, g₂ = 4, g₃ = 0, (℘′/2)² = ℘³ − ℘ off Λ, iz ∈ Λ ↔ z ∈ Λ, ℘(iz) = −℘(z), ℘′(iz) = i℘′(z)",
 "status": "open",
 "kind": "foundation",
 "module": "HodgeLadder.Weierstrass.LatticeScaled",
 "declarations": [],
 "depends_on": ["weierstrass-lattice-i", "period-pair-normalize"],
 "contributors": [],
 "note": "Sketch: docs/sketches/elliptic-curve-uniformization.md (sub-rung U3); statements ellipticScale, ellipticScale_pos, ellipticScale_ne_zero, ellipticPeriods, ellipticPeriods_ω₁, ellipticPeriods_ω₂, ellipticPeriods_g₂ (= 4), ellipticPeriods_g₃ (= 0), ellipticPeriods_curve, I_mul_mem_ellipticPeriods_iff, ellipticPeriods_weierstrassP_I_mul, ellipticPeriods_derivWeierstrassP_I_mul in namespace HodgeLadder.Weierstrass; all closed in scratch. ellipticScale = Classical.choose Weierstrass.exists_real_scale; ellipticPeriods = Period.smul c gaussianPair. Weights: g₂ c⁻⁴, g₃ c⁻⁶, ℘ i⁻² = −1, ℘′ i⁻³ = i (weierstrassP_smul, derivWeierstrassP_smul at w = z/c, gaussianPair_lattice_i, smul_I_gaussianPair_lattice). Conventions rows \"Period-pair normalization and homogeneity of ℘\", \"Uniformization Φ of E\". Size: small (about 65 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)."
}
```

```json
{
 "id": "elliptic-cm-points",
 "title": "[i] on points of ellipticCurve: affinePoint p ≫ ellipticI = affinePoint (−x, iy) and ellipticCurveInfinity ≫ ellipticI = ellipticCurveInfinity",
 "status": "open",
 "kind": "foundation",
 "module": "HodgeLadder.Tests.EllipticCurveCMPoints",
 "declarations": [],
 "depends_on": ["elliptic-curve-cm", "elliptic-curve-points"],
 "contributors": [],
 "note": "Sketch: docs/sketches/elliptic-curve-uniformization.md (sub-rung U7); statements affineI_mem, affinePoint_comp_ellipticI, ellipticCurveInfinity_comp_ellipticI, continuousMap_ellipticI_apply (rfl), all closed in scratch. Affine points by chartComplexPoint_comp_diagHom_eq in chart 2 (iScalars 2 = 1, scalars (−1, i) on (x, y)); O because ellipticI preserves the chart z ≠ 0, has inverse ellipticI³ (ellipticI_pow_four), and the complement of the chart is {O} (compl_ellipticAffineOpen). Sign: conventions row \"Complex multiplication on E\". Size: small (about 30 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)."
}
```

```json
{
 "id": "elliptic-uniformization-map",
 "title": "The map ℂ → ellipticCurve(ℂ): O on Λ and [℘ z : ℘′ z / 2 : 1] off Λ, equal to [℘/(℘′/2) : 1 : 1/(℘′/2)] on Λ ∪ {℘′ ≠ 0}, Λ-periodic, descended to ℂ ⧸ Λ",
 "status": "open",
 "kind": "foundation",
 "module": "HodgeLadder.Tests.EllipticUniformizationMap",
 "declarations": [],
 "depends_on": ["elliptic-lattice-scaled", "elliptic-curve-points"],
 "contributors": [],
 "note": "Sketch: docs/sketches/elliptic-curve-uniformization.md (sub-rung U5); statements affineCoord_mem, infinityCoord_mem, uniformizationFun, uniformizationFun_of_mem, uniformizationFun_of_not_mem, uniformizationFun_eq_infinityPoint (hz : z ∈ Λ ∨ ℘′ z ≠ 0), uniformizationFun_add_mem, uniformizationQuot, uniformizationQuot_mk, all closed in scratch. Junk values: (℘, ℘′/2) = (0, 0) on Λ is the origin, so the map branches on Λ; the infinity-chart form is O wherever ℘′ = 0 by x/0 = 0, so its identity with the map needs the disjunct (false at c/2, test in the parent rung). Conventions row \"Uniformization Φ of E\". Size: medium (about 75 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)."
}
```

```json
{
 "id": "elliptic-uniformization-bijective",
 "title": "uniformizationQuot : ℂ ⧸ Λ → ellipticCurve(ℂ) is injective and surjective",
 "status": "open",
 "kind": "foundation",
 "module": "HodgeLadder.Tests.EllipticUniformizationBijective",
 "declarations": [],
 "depends_on": ["elliptic-uniformization-map", "weierstrass-two-to-one", "weierstrass-surjective"],
 "contributors": [],
 "note": "Sketch: docs/sketches/elliptic-curve-uniformization.md (sub-rung U6, step 4 and 5); statements uniformizationQuot_injective, uniformizationQuot_surjective, closed in scratch. Injective: O is off the chart z ≠ 0 (ellipticCurveInfinity_not_mem_ellipticAffineOpen, affinePoint_mem); off Λ, isOpenEmbedding_affinePoint.injective and weierstrassP_derivWeierstrassP_eq_iff (factor 1/2 cancels) give z − w ∈ Λ. Surjective: compl_ellipticAffineOpen for O; eq_affinePoint, weierstrassP_surjOn and ±z for affine points. No sign. Size: small (about 45 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)."
}
```

```json
{
 "id": "elliptic-uniformization-continuous",
 "title": "uniformizationFun : ℂ → ellipticCurve(ℂ) and uniformizationQuot are continuous, at Λ through the chart y ≠ 0",
 "status": "open",
 "kind": "foundation",
 "module": "HodgeLadder.Tests.EllipticUniformizationContinuous",
 "declarations": [],
 "depends_on": ["elliptic-uniformization-map", "weierstrass-pole-limits"],
 "contributors": [],
 "note": "Sketch: docs/sketches/elliptic-curve-uniformization.md (sub-rung U6, steps 6 and 7); statements continuousAt_uniformizationFun_of_mem, continuous_uniformizationFun, continuous_uniformizationQuot (Continuous.quotient_lift), closed in scratch. Off Λ: open set (isClosed_lattice), affinePoint ∘ (℘, ℘′/2) with differentiableOn_weierstrassP, differentiableOn_derivWeierstrassP. At l ∈ Λ: the map equals infinityPoint ∘ infinityCoord on 𝓝 l (eventually_derivWeierstrassP_ne_zero), and infinityCoord tends to (0, 0) = its junk value at l (continuousWithinAt_compl_self, the two limits of weierstrass-pole-limits times 2). No sign. Size: medium (about 55 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)."
}
```

### Edit to `elliptic-curve-uniformization`

Set `"module": "HodgeLadder.Tests.EllipticCurveUniformization"` and
`"depends_on": ["period-quotient-compact", "elliptic-lattice-scaled", "elliptic-cm-points", "elliptic-uniformization-map", "elliptic-uniformization-bijective", "elliptic-uniformization-continuous", "weierstrass-two-to-one", "elliptic-curve-witness"]` (drop `weierstrass-lattice-i`, `elliptic-curve-points`, `elliptic-curve-cm`, which enter through the sub-rungs). Prepend to the note: "Sketch: docs/sketches/elliptic-curve-uniformization.md; statement elliptic_curve_uniformization : ω₁ = c ∧ ω₂ = ic ∧ 0 < c ∧ g₂ = 4 ∧ g₃ = 0 ∧ Φ 0 = ellipticCurveInfinity ∧ (∀ z ∉ Λ, Φ (mk z) = affinePoint (℘ z, ℘′ z / 2)) ∧ ∀ z, Φ (mk (I * z)) = Point.continuousMap ellipticI (Φ (mk z)), with ellipticUniformization by Continuous.homeoOfEquivCompactToT2 and the lemmas ellipticUniformization_apply_of_not_mem, ellipticUniformization_zero, ellipticUniformization_I_mul; tests ellipticUniformization_I_mul_ne_inv (fails for ellipticI³ at z = c/4) and uniformizationFun_half_ne_infinityPoint (the infinity-chart form needs its hypothesis). Seven sub-rungs: period-quotient-compact, weierstrass-pole-limits, elliptic-lattice-scaled, elliptic-cm-points, elliptic-uniformization-map, elliptic-uniformization-bijective, elliptic-uniformization-continuous. The whole chain closed in the red team's scratch with the three standard axioms (443 lines). Red team: pass with changes (docs/sketches/elliptic-curve-uniformization.redteam.md)." Keep the rest of the note.

## Observations (optional)

- **O1. ψ : ℂ ⧸ Λ ≃ₜ UnitAddTorus (Fin 2) is in no rung.** C7 applies `homeoWinding_pullback_of_comm_rot` to h = ψ ∘ Φ.symm with ψ(mk(sc + t·ic)) = (s, t); C4 needs only the two characters θ₁, θ₂ and not ψ. Candidate rung `elliptic-quotient-torus` (foundation, small, depends on `elliptic-lattice-scaled`, `period-quotient-compact`): the homeomorphism from `PeriodPair.mem_lattice` and the real structure (z ↦ (Re z / c, Im z / c) descends; compact to Hausdorff), with ψ(mk(I * z)) = rot(ψ(mk z)). Post it with C4 or fold it into C7's note.
- **O2. Names.** `affineCoord_mem`, `infinityCoord_mem`, `uniformizationFun`, `uniformizationQuot` are specific to `ellipticPeriods` and land in `HodgeLadder.Tests` beside the curve's own `affinePoint`, `affineCurve`. An `elliptic` prefix (`ellipticAffineCoord_mem`, `ellipticUniformizationFun`, ...) keeps them apart from a later curve's uniformization. Optional; change 4 and the entries use the sketch's names.
- **O3. Instance.** `compactSpace_quotient` can be an `instance` in `HodgeLadder.Period.Quotient` (no upstream statement mentions `PeriodPair`), which removes the local instance in the rung's file.
- **O4. Header.** The sketch's header names `1e087e6`; it was committed at `11d3159`. No pin change between them.
