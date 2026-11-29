# Sketch: `holomorphic-form-pullback` (node D2 of the T1 plan)

Date: 2026-11-28. Pin: upstream `2ead713`, Lean and Mathlib `v4.35.0-rc4`, `main` at `d96116c` plus `2688ab1` (`complex-point-map-analytic` checked). Thinker sketch; it proves nothing. Every Lean statement below elaborated with `sorry` proofs in a scratch file (`HolomorphicFormPullback.lean`, 21 open proofs, no errors, about 12 s against the built oleans of the `complex-point-map-analytic` worktree, whose Lean sources equal `main`); the chart-differentiability step H2a closed in scratch (the openness goal by `isOpen_extChartAt_source`, the continuity of `Point.continuousMap g` and `isOpen_inter_preimage_symm`, as in upstream's `isOpen_chartSectionDomain`; red team finding 4).

**Red team.** `docs/sketches/holomorphic-form-pullback.redteam.md`, pass with changes; its seven required changes are applied below (2026-11-28). Posted rungs: `holomorphic-function-pullback` (H1), `holomorphic-form-chain-rule` (H2), `holomorphic-form-pullback-presheaf` (H3), `rational-form-pullback` (H5, added by the red team), `elliptic-omega-cm` (T); `holomorphic-form-pullback` keeps its id as the sheaf-level node H4.

## Statement

**Plain words.** For g : X ⟶ Y between smooth complex schemes of relative dimensions d and e, composing with Point.map g sends holomorphic functions on V ⊆ Y(ℂ) to holomorphic functions on g⁻¹V. The induced map on Kähler forms carries upstream's chart-evaluation kernel into the kernel, so it descends to `HolomorphicForm`; it commutes with restriction, d, the wedge and the unit, and sheafifies to a morphism Ω^p_Y ⟶ g_* Ω^p_X.

**Proposed Lean** (namespace `HodgeLadder`; `P V := (Opens.map (Cup.pointMap g)).obj V`; full text in the scratch file):

```lean
def holomorphicFunctionPullback (V : Opens (TopCat.of (ComplexPoint Y))) :
    OpenHolomorphicFunctions Y e (op V) →ₐ[ℂ] OpenHolomorphicFunctions X d (op (P V))
theorem chartEvaluation_map_holomorphicFunctionPullback (V) (p : ℕ) (θ) (z' : ComplexPoint X)
    (z : ComplexPoint Y) {y'} (hy' : y' ∈ chartSectionDomain X d (op (P V)) z')
    (hz : Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y') ∈ (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :
    chartEvaluation X d (op (P V)) z' p (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p θ) y' =
      (chartEvaluation Y e (op V) z p θ (extChartAt _ z (Point.map g ((extChartAt _ z').symm y')))).compContinuousLinearMap
        (fderiv ℂ (extChartAt _ z ∘ Point.map g ∘ (extChartAt _ z').symm) y')
def holomorphicFormPullback (V) (p : ℕ) : HolomorphicForm Y e (op V) p →ₗ[ℂ] HolomorphicForm X d (op (P V)) p
def holomorphicDeRhamSheafPullback (p : ℕ) :
    holomorphicDeRhamSheaf Y e p ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat (Cup.pointMap g)).obj (holomorphicDeRhamSheaf X d p)
theorem toSheafify_comp_holomorphicDeRhamSheafPullback (p : ℕ) :
    toSheafify J_Y (holomorphicDeRhamPresheaf Y e p) ≫ (holomorphicDeRhamSheafPullback g p).hom =
      holomorphicDeRhamPresheafPullback g p ≫ (TopCat.Presheaf.pushforward _ (Cup.pointMap g)).map (toSheafify J_X _)
def holomorphicDeRhamComplexPullback : holomorphicDeRhamComplex Y e ⟶
    ((TopCat.Sheaf.pushforward AddCommGrpCat (Cup.pointMap g)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (holomorphicDeRhamComplex X d)
```

plus `_mk` (rfl), `_restriction`, `_differential`, `_ofConstant`, `_wedge` on `holomorphicFormPullback`, the presheaf morphism `holomorphicDeRhamPresheafPullback`, the differential square, `rationalHolomorphicFormPresheafPullback` (sub-rung H5) with `Functor.whiskerRight _ Cup.U = holomorphicDeRhamPresheafPullback g p`, and the adjoint g⁻¹Ω^p_Y ⟶ Ω^p_X through `TopCat.Sheaf.pullbackPushforwardAdjunction`. Upstream defines Ω^p as Kähler forms of 𝒪(U) modulo `chartEvaluationKernel`, sheafified; the literature's holomorphic forms are sections of ∧^p T^*; the two agree pointwise through `chartPointForm_eq_zero_iff` (rung `wedge-descends`), so the pullback here is the literature's g^*ω on the quotient ([Voisin2002] ch. 1, locator unverified).

## Why the ladder needs it

F1 needs the balance clause of `IsWeilTypeSurface ellipticSquare ellipticWeilEndo 1`: F¹H¹_dR meets both eigenspaces of `deRhamPullback f 1`. `deRhamPullback` is defined from rational classes, so any eigenvector in F¹ needs a map defined on forms that agrees with it (D3), preserves F (D4), and then D6. D2 is the form-level input; D4 also serves T2 to T5 and every concrete Weil-type check.

**Route comparison for F1.** Sizes are estimates in lines of Lean.

| Route | Rungs | Size | Risk | Reuse |
|---|---|---|---|---|
| (a) Hodge: D2 → D3 → D4 → D6 → balance → `weilSpace_le_hodge_of_rank_span` → `lefschetzOneOneEquality_holds` | H1 to H4 (450 to 650), D3 split in about four (500 to 800; needs its own sketch), D4 (about 40 after D3, from `deRhamPullback_unique` and the filtered square), D6 (about 100: `Module.End.exists_eigenvalue` on the restriction to F¹H¹(E), eigenvalue² = −1 from `pullbackCoh_ellipticI_sq`), F1 (150 to 200: pr₁^*ω, pr₂^*ω through `deRhamPullback_comp` and `Limits.prod.map_fst/snd`, nonzero by `deRhamPullback_injective_of_section`) | 1250 to 1800 | H2 (descent) and D3 (unit square against `pullbackQX`); D3 has no sketch and dominates the uncertainty of the total | D4 for T2 to T5; F1 exercises `IsWeilTypeSurface` and `weil-surface-reduction` |
| (b) Divisors, plan §3 | V1 the subtraction isomorphism φ(a, b) = (a − b, b) of E ⨯ E as a scheme morphism (group law; `weil-elliptic-square-grpobj` is open), 1000 to 2000; V2 φ^* b₀ = b₀ − b₂, φ^* b₁ = b₁ − b₃, which needs Φ(z − w) = Φ z ⊖ Φ w (no addition theorem for ℘ at the pin) or H-space primitivity, 300 to 600; V3 [O] = c (x₁ ∪ x₂) with c ≠ 0 (pairing with the torus cycle and the local orientation at O, as `p2-fundamental-class-every-point` did for ℙ²), 300 to 500; V4 assembly, 200 to 300 | 1800 to 3400 | V1 | V1 feeds `weil-elliptic-square-grpobj`; nothing for D4; `weil-elliptic-square-grpobj` depends on `weil-elliptic-square`, so V1 needs its own rung and that edge reversed |

Divisor route, the classes. [pt × E] = pr₁^*[O] and [E × pt] = pr₂^*[O] are checked in form (`pullbackCoh_cycleComponentSheafClass_prodFst`, `_prodSnd`). Graphs reduce to Δ: (α × 1)⁻¹Δ = Γ_α, so [Γ_α] = (α × 1)^*[Δ] by `pullbackCoh_cycleComponentSheafClass_of_iso` with `preimage_closure_singleton_of_iso`, and (α × 1)^* on H² follows from α^* on H¹ (`pullbackCoh_ellipticI_windingOne`, `_windingTwo`) and `pullbackCoh_comp`. That reduction is cheap (about 100 lines). [Δ] itself has no merged route: no rung expresses it through pr^* classes. Δ = φ⁻¹(O × E) gives [Δ] = φ^*[O × E] = c (b₀ − b₂) ∪ (b₁ − b₃) = [O × E] + [E × O] − c w₂; the other routes (Künneth form of the diagonal by Poincaré duality, [Hatcher2002] §3.B; intersection numbers with the projection formula, [Fulton1998] ch. 8) are absent at the pin and larger. With ψ = [i] × 1, [Γ_[i]] = [O × E] + [E × O] + c w₁. These match the red team of `weil-elliptic-square-nonzero` (ε = −c).

**Recommendation: route (a).** Evidence: its total is smaller; its riskiest step H2 has every input at the pin (H2a closed in scratch from `contMDiffOn_iff` and `contMDiff_pointMap`; upstream's `chartEvaluation_formRestriction` is the template; `ContinuousAlternatingMap.wedgeCovectors_compContinuousLinearMap` exists upstream); route (b) needs a group law that the ladder has not started and two further medium-to-large rungs, and it skips the balance clause, so F1 would leave `IsWeilTypeSurface` untested. **The kill criterion should not fire early**: no release has occurred and the descent is now a 150 to 220 line rung with a fallback inside H2 (below). Proposed reading of the kill row: two releases on H2 open a thinker session before the divisor route is adopted, since (b) costs more.

**Signs.** Route (a): the pullback goes from forms on Y to forms on X; for `ellipticI` = [−x : iy : z] the eigenvalue on ω is +i, and pulling back along [i]³ = [i]⁻¹ gives −i (test T carries the `_ne` guard); H2 has no sign (a determinant det(Lᵢ(A wⱼ)) with A = D(e_z ∘ g ∘ e'⁻¹)); the wedge has none (`map_formWedge` is multiplicative, degree 0); D3 can introduce (−1)^n through shift isomorphisms of g⁻¹ on the derived category or through `pullbackQX`, which `deRhamPullback_unique` detects only if D3 checks the ι-square, so D3 should also check its map at g = 𝟙; in F1 which of ±i meets pr₁^*ω is immaterial (both clauses are required), and Real.sqrt 1 = 1. Route (b): c depends on the orientation of E (Ψ(x₁ ∪ x₂) = −h^*(a₀ ⌣ a₁), checked) and the cycle-class normalization, and only c ≠ 0 matters for span statements; graded commutativity b₂ ∪ b₁ = −b₁ ∪ b₂ enters the expansion of φ^*(b₀ ∪ b₁), and with the wrong sign the mixed part would be b₀ ∪ b₃ + b₁ ∪ b₂, which lies outside W; a − b against b − a in φ leaves Δ unchanged.

## Proof idea

1. **Functions (H1).** For f ∈ 𝒪_Y(V), x ↦ f⟨g x, _⟩ is holomorphic on g⁻¹V: near x it is (extendedSection f) ∘ g ∘ val, analytic by `contMDiffAt_subtype_iff` twice and `contMDiff_pointMap`. Mathlib has no codomain restriction of `ContMDiff` into an open subset, so define the function directly and avoid `ContMDiffMap.comp`. The ring laws hold pointwise; restriction commutes by `rfl` on functions.
2. **Chart differentiability (H2a).** F = e_z ∘ g ∘ e'⁻¹ is differentiable at y' when y' ∈ e'.target and g(e'⁻¹ y') ∈ e_z.source: `contMDiffOn_iff` on `(contMDiff_pointMap g).contMDiffOn (s := Set.univ)`, then `ContDiffOn.contDiffAt` on the open set target ∩ e'⁻¹(g⁻¹ e_z.source).
3. **Chain rule for one function (H2b).** On the open set where g(e'⁻¹ w) ∈ e_z.source, `chartSection X d (op (P V)) z' (f ∘ g)` equals `chartSection Y e (op V) z f ∘ F`; with `fderivWithin_of_isOpen`, `Filter.EventuallyEq.fderiv_eq` and `fderiv_comp`, `chartSectionDifferential` of f ∘ g at y' is that of f at F y' composed with `fderiv ℂ F y'`. Template: upstream's `chartSectionDifferential_fixedChartTransition` and `chartEvaluation_fixedChartTransition` (`HolomorphicPoincare.lean`), the case g = 𝟙, where e_z ∘ Point.map (𝟙 X) ∘ e'⁻¹ is `fixedChartTransition X d z z'` by `rfl`.
4. **Descent (H2c, the risky step).** By `Algebra.DeRham.mk_induction`: on a dv₁ ∧ ⋯ ∧ dv_p both sides are given by `chartEvaluation_mk`, the coefficient matches by H1, the covectors by step 3, then `wedgeCovectors_compContinuousLinearMap` and `smul_compContinuousLinearMap`; zero, add and smul by linearity. If θ is in `chartEvaluationKernel Y e (op V) p`, take z = g(e'⁻¹ y'), for which `hz` holds by `mem_extChartAt_source`; the right side vanishes, so the pulled-back form is in the kernel. Fallback if the induction stalls: compare the two 𝒪_Y(V)-algebra maps into ⋀(ℂ^d)^* at y' through `chartExtMap` (rung `wedge-descends`) by `ExteriorAlgebra.hom_ext` and `Derivation.liftKaehlerDifferential_unique`, which needs step 3 only on generators df.
5. **Presheaf level (H3).** `liftQ` of `mkQ ∘ Algebra.DeRham.map` by step 4; restriction from `Algebra.DeRham.map_comp` and H1; d from `Algebra.DeRham.map_differential`; the unit from `Algebra.DeRham.map_ofConstant`; the wedge from `map_formWedge` and `holomorphicWedge_mk`.
6. **Sheaf level (H4).** `sheafifyLift` of the presheaf map followed by g_* of `toSheafify`, into the sheaf g_* Ω^p_X; the squares from `toSheafify_sheafifyLift`, `toSheafify_naturality` and `sheafify_hom_ext`; the complex by `HomologicalComplex.Hom` with the differential square (the pushforward is additive; elaborated). The ℚ version reuses the same `app` (`rationalHolomorphicFormPresheaf` forgets to upstream's presheaf by `rfl`); it is sub-rung H5 with the sheaf map, the forget square and the ℚ unit square. The sheaf-level wedge is not stated: once D3 gives `deRhamPullback`, `deRhamPullback_cup` covers cup compatibility.

## What Mathlib has

`TopCat.Presheaf.pushforward`, `TopCat.Sheaf.pushforward`, `TopCat.Sheaf.pullbackPushforwardAdjunction`, `presheafToSheaf`, `toSheafify`, `sheafifyLift`, `toSheafify_sheafifyLift`, `sheafifyLift_unique`, `sheafify_hom_ext`, `toSheafify_naturality`, `Opens.map_top` (rfl); `contMDiffOn_iff`, `contMDiffAt_subtype_iff`, `contMDiff_inclusion`, `ContMDiffMap.comp`; `fderiv_comp`, `fderivWithin_of_isOpen`, `Filter.EventuallyEq.fderiv_eq`; `KaehlerDifferential.span_range_derivation`, `Derivation.liftKaehlerDifferential_unique`, `ExteriorAlgebra.hom_ext`. Upstream: `Algebra.DeRham.map`, `map_mk`, `map_comp`, `map_differential`, `map_ofConstant`, `mk_induction`, `chartEvaluation_mk`, `mem_chartEvaluationKernel_iff`, `chartEvaluation_formRestriction`, `holomorphicFormRestriction`, `scalarHolomorphicDeRhamPresheaf`, `ContinuousAlternatingMap.wedgeCovectors_compContinuousLinearMap`. Ladder: `contMDiff_pointMap`, `map_formWedge`, `holomorphicWedge`, `chartExtMap`, `rationalHolomorphicFormPresheaf`, `deRhamPullback_unique`, `ellipticOmega_eq_of_res`.

## What is missing

Every pullback of holomorphic functions or forms (grep over `HodgeConjecture/` and `HodgeLadder/`: none); a codomain restriction of `ContMDiff` into an open subset (Mathlib has `ContMDiff.codRestrict_sphere` only; H1 avoids it); the identity [i]⁻¹Vₖ = Vₖ for the three opens of `ellipticOmega` and the coordinate identities x ∘ [i] = −x, y ∘ [i] = iy, u ∘ [i] = iu on them (test T; the point action is checked in `affinePoint_comp_ellipticI`, `ellipticCurveInfinity_comp_ellipticI`).

## Sub-rungs

Ids checked unused in the ledger. Keep `holomorphic-form-pullback` as the sheaf-level node H4 so D3's edge is unchanged.

| Id | Content (scratch names) | Depends on | Size | Ready |
|---|---|---|---|---|
| `holomorphic-function-pullback` (H1) | `holomorphicFunctionPullback`, `_apply`, `_restriction`, `holomorphicFunctionPullback_id` (`holomorphicFunctionPullback (𝟙 X) V = AlgHom.id ℂ _`, no cast: the preimage along 𝟙 is `V` by `rfl`) | `complex-point-map-analytic` | small, 60 to 90 | yes |
| `holomorphic-form-chain-rule` (H2) | `differentiableAt_chart_pointMap` (H2a), the chain rule for `chartSectionDifferential` (H2b), `chartEvaluation_map_holomorphicFunctionPullback`, `map_holomorphicFunctionPullback_mem_chartEvaluationKernel`; **risky, the descent** | H1 | medium, 150 to 220 | after H1 |
| `holomorphic-form-pullback-presheaf` (H3) | `holomorphicFormPullback`, `_mk`, `_restriction`, `_differential`, `_ofConstant`, `_wedge`, `holomorphicDeRhamPresheafPullback`, `holomorphicFormPullback_eq_restriction` and `holomorphicFormPullback_id` (restriction form, red team `holomorphic-form-chain-rule` finding 6; exact Lean text in its required change 4) | H2, `wedge-presheaf` | medium, 120 to 160 | after H2 |
| `holomorphic-form-pullback` (H4) | `holomorphicDeRhamSheafPullback`, `toSheafify_comp_…`, `_differential`, `holomorphicDeRhamComplexPullback`, `_f`, the adjoint, `constantsToHolomorphicDeRhamZero_comp_pullback` (`constantsToHolomorphicDeRhamZero Y e ≫ holomorphicDeRhamPresheafPullback g 0 = (TopCat.Presheaf.pushforward AddCommGrpCat (Cup.pointMap g)).map (constantsToHolomorphicDeRhamZero X d)`) | H3 | medium, 120 to 180 | after H3 |
| `rational-form-pullback` (H5) | `rationalHolomorphicFormPresheafPullback`, `whiskerRight_rationalHolomorphicFormPresheafPullback` (moved from H4); `rationalConstantsToFormsPresheaf_comp_pullback` (`rationalConstantsToFormsPresheaf Y e ≫ rationalHolomorphicFormPresheafPullback g 0 = Functor.whiskerLeft (Opens.map (Cup.pointMap g)).op (rationalConstantsToFormsPresheaf X d)`); `rationalHolomorphicFormSheafPullback p : rationalHolomorphicFormSheaf Y e p ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) (Cup.pointMap g)).obj (rationalHolomorphicFormSheaf X d p)` with its `toSheafify` square and its differential square; the forget square `(Cup.forgetSheaf _).map (rationalHolomorphicFormSheafPullback g p) ≫ (TopCat.Sheaf.pushforward AddCommGrpCat (Cup.pointMap g)).map (forgetRationalHolomorphicFormSheafIso X d p).hom = (forgetRationalHolomorphicFormSheafIso Y e p).hom ≫ holomorphicDeRhamSheafPullback g p`; the adjoint in `Cup.ShQ` through `TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) (Cup.pointMap g)` | H4, `rational-de-rham-complex` | small to medium, 80 to 120 | after H4 |
| `elliptic-omega-cm` (T), kind `test` | [i]^*ω = S_i ω on `ellipticOmega`, with S_c = `((scalarHolomorphicDeRhamComplex ellipticCurve (dim ellipticCurve.left) c).f 1).hom.app (op ⊤)`, upstream's scalar (if the scratch abbrev `formSheafScalar` is kept, `formSheafScalar_eq : (scalarHolomorphicDeRhamComplex X d c).f p = formSheafScalar X d p c := rfl` is a declaration of the rung); `_ne` for −i; `ellipticI_preimage_overlapOpen` and its V₂, V₃ forms; the local identity on V₁: restriction of [i]^*(w dx) is `Complex.I •` (w dx) in `HolomorphicForm`, and the same on V₂, V₃ | H4, `elliptic-omega`, `elliptic-cm-points` | medium, 180 to 250 | after H4 |

Test statement (elaborated in scratch with the abbrev `formSheafScalar`, which is `rfl` to the upstream spelling below, red team finding 2; `HolomorphicForm` sections of the sheaf carry no ℂ-module, so the scalar is upstream's S_c, the spelling by which upstream defines c • on H_dR):

```lean
theorem ellipticOmega_pullback_ellipticI :
    (holomorphicDeRhamSheafPullback (d := dim ellipticCurve.left) (e := dim ellipticCurve.left)
        ellipticI 1).hom.app (op ⊤) ellipticOmega =
      ((scalarHolomorphicDeRhamComplex ellipticCurve (dim ellipticCurve.left) Complex.I).f 1).hom.app
        (op ⊤) ellipticOmega
```

Proof route: `ellipticOmega_eq_of_res`-style separation on the cover V₁, V₂, V₃; by H4's toSheafify square each restriction is the toSheafify image of the presheaf pullback of the local form; on V₁, [i]^*(w dx) = (−i w) d(−x) = i w dx; on V₂, 2a d(iy) = i · 2a dy (3x² − 1 is [i]-invariant); on V₃, −2b d(iu) = i · (−2b du) (1 + 2uw is invariant). These match conventions row "Holomorphic form on E".

## Sources

`Voisin2002` (pullback of holomorphic forms, morphisms of Hodge structures; locators unverified), `Silverman2009` ([i]^*(dx/2y) = i · dx/2y; locator unverified), `Hatcher2002` (§3.B, Künneth and the diagonal class; locator unverified), `Fulton1998` (projection formula; ch. 8 unverified), `Mumford1970` (group law and H¹ of abelian varieties; unverified). Line counts are estimates (unverified).
