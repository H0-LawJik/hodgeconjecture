# Red team: `holomorphic-form-pullback` (node D2 of the T1 plan, issue #387), statement pass

**Verdict: pass with changes.** The five proposed statements (H1 to H4 and the test T `elliptic-omega-cm`) are on upstream's own objects. Each map is pinned by an equation that determines it, and the chain rule of H2 has the shape upstream already uses for its own chart changes. The descent step through `chartEvaluationKernel` is correct, and its one open goal (an openness side condition in H2a) closes in five lines. The signs of the three local identities of T check by hand. The changes are about what D3 consumes. The sketch gives the unit only per open (H3's `_ofConstant`) and the rational pullback only on presheaves. D3 works in sheaves of ℚ-vector spaces against `Cup.pullbackQX`. It needs a rational sheaf-level map, the forget square to upstream's sheaf map, and the unit square on presheaves. I elaborated all of these and ask for them as a fifth sub-rung. I agree with the route recommendation and with the proposed rewording of the kill row.

Scope: statement pass at `main` 77e93e3 (sketch commit), upstream pin `2ead713`, Mathlib `1f41440`, toolchain `v4.35.0-rc4`. Read: the ledger entries `holomorphic-form-pullback`, `de-rham-hypercohomology-pullback`, `hodge-filtration-pullback`, `weil-elliptic-square`, `weil-elliptic-square-grpobj`, `wedge-presheaf`, `elliptic-cm-points`, `elliptic-omega`, `complex-point-map-analytic`; the sketch; the plan `docs/notes/2026-11-27-t1-plan.md` (§3, D2, D3, §7); `docs/conventions.md` rows "Holomorphic form on E", "Complex multiplication on E", "Wedge product of holomorphic forms", "ℂ-scalars on the rational de Rham complex", "Pullback on de Rham cohomology"; `docs/references.md`. Upstream: `Definitions/AlgebraicGeometry/Hodge/AnalyticDifferentialForms.lean` (`OpenHolomorphicFunctions`, `chartSectionDomain`, `extendedSection`, `chartSection`, `chartSectionDifferential`, `chartEvaluation`, `chartGeneratorEvaluation`, `chartEvaluation_mk`, `chartEvaluationKernel`, `mem_chartEvaluationKernel_iff`, `formRestriction`, `chartEvaluation_formRestriction`, `HolomorphicForm`, `holomorphicFormOfConstant`, `holomorphicFormDifferential`, `holomorphicFormRestriction`), `Definitions/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean` (`holomorphicDeRhamPresheaf`, `constantsToHolomorphicDeRhamZero`, `holomorphicDeRhamSheaf`, `holomorphicDeRhamComplex`, `constantsToHolomorphicDeRhamZeroSheaf`, `holomorphicDeRhamComplexInt`), `Lemmas/AlgebraicGeometry/Hodge/HolomorphicDeRham.lean` (`scalarHolomorphicDeRhamPresheaf`, `scalarHolomorphicDeRhamComplex`, `scalarHolomorphicDeRhamComplexInt`), `Lemmas/AlgebraicGeometry/Hodge/HolomorphicPoincare.lean` (`fixedChartTransition`, `chartSectionDifferential_fixedChartTransition`, `chartEvaluation_fixedChartTransition`), `Mathlib/Analysis/NormedSpace/WedgeCovectors.lean` (`wedgeCovectors_compContinuousLinearMap`, `smul_compContinuousLinearMap`), `Definitions/AlgebraicGeometry/Hodge/Filtration.lean` (the ℂ-action at lines 655 to 675, `hodgeFilteredDeRhamComplex`, `hodgeFilteredDeRhamComplexScalar`), `Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean` (`Point.map_id`). Ladder: `Cup/Pullback.lean` (`pullbackQ`, `pullbackQX`, `pullbackH`), `Cup/PullbackVariety.lean` (`pointMap`), `Hodge/RationalDeRhamComplex.lean` (`rationalHolomorphicFormPresheaf`, `rationalConstantsToFormsPresheaf`, `rationalHolomorphicFormSheaf`, `forgetRationalHolomorphicFormSheafIso`, `rationalConstantsToFormsSheaf`, `forget_rationalConstantsToFormsSheaf`, `rationalDeRhamUnit`), `Hodge/DeRhamPullback.lean`, `Tests/EllipticOmega.lean`.

Build: the worktree the thinker used no longer exists and `main`'s `.lake` lacked `General.PointMapAnalytic`, `Tests.EllipticOmega` and `Tests.EllipticCurveCMPoints`. I built those three once in the main checkout (`lake build`, exit 0, sources at 77e93e3, clean tree). Probes ran one Lean process at a time in a scratch directory under the session scratchpad, deleted at the end. The thinker's scratch file elaborates with 21 `sorry` warnings and no errors in 16 s.

## Findings

1. **Statement against the literature.** For holomorphic g : X → Y and a holomorphic p-form ω on V ⊆ Y, the pullback is (g^*ω)_x(v₁, …, v_p) = ω_{g(x)}(dg_x v₁, …, dg_x v_p), natural in V, commuting with d and ∧ ([Voisin2002], ch. 1; locator unverified). Field by field against H2 (`chartEvaluation_map_holomorphicFunctionPullback`):
   - the point: the left side is evaluated at y' in the chart e' at z' of X, the right side at F(y') = e_z(g(e'⁻¹ y')), the chart reading of g(x) for x = e'⁻¹ y';
   - the linear map: `fderiv ℂ (e_z ∘ Point.map g ∘ e'⁻¹) y'` is dg_x in the two charts;
   - the operation: `ContinuousAlternatingMap.compContinuousLinearMap` is precomposition in every slot, (α.comp A)(v) = α(A ∘ v), which is the pullback of an alternating form, with no determinant convention or sign to choose;
   - the form: `Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p` is the map ⋀^p Ω_{𝒪_Y(V)} → ⋀^p Ω_{𝒪_X(g⁻¹V)} induced by f ↦ f ∘ g, so on a₀ dv₁ ∧ ⋯ ∧ dv_p it is (a₀ ∘ g) d(v₁ ∘ g) ∧ ⋯ ∧ d(v_p ∘ g), the literature's g^* on generators.

   Upstream already fixes this convention for chart changes. `chartEvaluation_fixedChartTransition` (public, `HolomorphicPoincare.lean`) states `chartEvaluation X d U z' p θ y = (chartEvaluation X d U z p θ (fixedChartTransition X d z z' y)).compContinuousLinearMap (fderiv ℂ (fixedChartTransition X d z z') y)`. In scratch, `e_z ∘ Point.map (𝟙 X) ∘ e'⁻¹ = fixedChartTransition X d z z'` holds by `rfl` (probe P2, from upstream's `Point.map_id`, itself `rfl`). So H2 at g = 𝟙 is upstream's lemma, the same direction and the same operation.

2. **The maps are on upstream's objects and honestly defined.**
   - H1: `OpenHolomorphicFunctions Y e (op V)` is upstream's abbrev for `(holomorphicFunctionPresheaf Y e).obj (op V)`, the ring `C^ω⟮𝓘(ℂ, Fin e → ℂ), V; ℂ⟯` (H1Probe elaborates the coercion). The preimage `(Opens.map (Cup.pointMap g)).obj V` is the object at which Mathlib's `TopCat.Presheaf.pushforward` evaluates. The definition is open in the scratch file, but `holomorphicFunctionPullback_apply` pins its values pointwise, and a `C^ω` map is determined by its values. No `Classical.choice` hides the map.
   - H3: `holomorphicFormPullback` is given in full as `liftQ` of `mkQ ∘ Algebra.DeRham.map`, the pattern of upstream's own `holomorphicFormRestriction`. `_mk` is `rfl`.
   - H4: `holomorphicDeRhamSheafPullback` is open, but `toSheafify_comp_holomorphicDeRhamSheafPullback` determines it (the target `g_* Ω^p_X` is a sheaf, so Mathlib's `sheafify_hom_ext` gives uniqueness).
   - T: `formSheafScalar X d p c` is `(scalarHolomorphicDeRhamComplex X d c).f p` by `rfl` (elaborated in the scratch file). Upstream's ℂ-module on H_dR (`Filtration.lean`, lines 655 to 675) is `hypercohomologyMap X (scalarHolomorphicDeRhamComplexInt X c)`, where `scalarHolomorphicDeRhamComplexInt X c` is the extension of `scalarHolomorphicDeRhamComplex X (dim X.left) c`. T uses `d = dim ellipticCurve.left`, the same spelling. So T's scalar is upstream's c in degree 1.

3. **The hypotheses can be met.** H1 to H4 quantify over every g : X ⟶ Y with `SmoothOfRelativeDimension` instances; T instantiates them at `ellipticI : ellipticCurve ⟶ ellipticCurve` with d = e = `dim ellipticCurve.left`, and elaborates. The H2 hypotheses `hy'`, `hz` hold at y' = e'(x) for x ∈ g⁻¹V with z = g(x) (finding 4).

4. **Descent (H2).** The chain-rule statement is correct and the choice z = g(x) is legitimate.
   - From `hz` alone, F(y') ∈ `chartSectionDomain Y e (op V) z`: F(y') ∈ e_z.target by `map_source`, and e_z⁻¹(F y') = g(e'⁻¹ y') by `left_inv`, which lies in V because `hy'` puts e'⁻¹ y' in g⁻¹V. So the right side is a genuine chart evaluation. If it fell off the domain, upstream's `extendByZero` would make it 0 and the statement would claim the left side vanishes, which is false. It does not fall off.
   - `fderiv` of the total function F is the genuine derivative because F is differentiable at y' (H2a). Without H2a, `fderiv` would be the junk value 0 and the statement would again be false; H2a holds.
   - For the kernel, given z', y' in the domain of g⁻¹V, take z = g(e'⁻¹ y'). Then `hz` is `mem_extChartAt_source`, θ ∈ kernel gives `chartEvaluation Y e (op V) z p θ (F y') = 0` at a point of the domain, and `0.compContinuousLinearMap _ = 0`. The quantifier order matches `mem_chartEvaluationKernel_iff` (∀ z y, y ∈ domain → evaluation = 0), so z may depend on y'.
   - The template is closer than the sketch says. Upstream's `chartSectionDifferential_fixedChartTransition` and `chartEvaluation_fixedChartTransition` (about 70 lines together) carry the same `EventuallyEq`, `fderivWithin_of_isOpen`, `fderiv_fun_comp`, `wedgeCovectors_compContinuousLinearMap`, `smul_compContinuousLinearMap` chain, with `analyticAt_fixedChartTransition` where H2 uses H2a. The proof can follow them line for line. This lowers the risk of H2, and the 150 to 220 line estimate looks generous.
   - **The openness goal of H2Probe is provable.** Probe P1 closes it: `rw [Set.univ_inter]`, the preimage of `isOpen_extChartAt_source z` under `(Point.continuousMap g).continuous`, then `simpa [extChartAt_target, extChartAt_coe_symm] using (chartAt (Fin d → ℂ) z').isOpen_inter_preimage_symm hs`, which is the proof of upstream's `isOpen_chartSectionDomain`. With it, `differentiableAt_chart_pointMap` is sorry-free in scratch (H2Probe with the goal filled: exit 0, no warning).

5. **Vacuity and trivial truth (question 3).** I tried to make each statement true for a reason unrelated to the mathematics:
   - H2 cannot be trivial: the two ways it could degenerate (the right side off the domain, `fderiv` junk) are excluded in finding 4, and the left side is a genuine evaluation by `hy'`.
   - H1, H3, H4 are definitions with pinning equations; the zero map satisfies `_restriction`, `_differential` and `_wedge`, but it fails `_apply` (on a nonempty preimage, f ↦ 0 has the wrong values for f = 1) and `_ofConstant` (on a nonempty open, upstream's `holomorphicFormOfConstant` is injective). So the zero map is excluded by statements already in the list.
   - T: the zero map would need `S_i ω = 0`, false by `ellipticOmega_ne_zero` and S_{−i} ∘ S_i = 𝟙; the identity map would need S_i ω = ω, that is S_{i−1} ω = 0, false for the same reason. A map with eigenvalue −i fails `_ne`. I found no ten-line proof of T or of its `_ne` from the definitions, since the pullback is open; with T, `_ne` follows from `ellipticOmega_ne_zero` (S_i ω = S_{−i} ω would give S_{2i} ω = 0). That makes `_ne` a guard against the claimed eigenvalue being −i. It adds no information beyond T and ω ≠ 0, which is what a sign guard should do.
   - No `ℕ∞` coercion, empty index type or unused hypothesis: `hy'` and `hz` are both used in finding 4; T has no hypotheses.

6. **What D3 needs, against what the sketch provides.** D3 (`de-rham-hypercohomology-pullback`) has to show the form-level map agrees with `deRhamPullback` on ι-images. `deRhamPullback` is defined through `Cup.pullbackH`, that is `conjExt (pullbackQ f) (pullbackQX f)` on sheaves of ℚ-vector spaces, and the ι-image is the class through the unit `rationalDeRhamUnit : ℚ_X[0] ⟶ Ω•_ℚ`. Item by item:
   - **The map of complexes**: provided (`holomorphicDeRhamComplexPullback`, `_f`), on the ℕ-indexed complex in sheaves of abelian groups.
   - **The filtered piece**: provided by any map of complexes. Upstream's F^p is `Ω•(X).stupidTrunc (embeddingUpIntGE p)`, and upstream itself moves scalars through it with Mathlib's `HomologicalComplex.stupidTruncMap` and `stupidTruncMap_comp_stupidTruncInclusion` (`hodgeFilteredDeRhamComplexScalar`). D3 or D4 still has to commute `g_*` (or g⁻¹) with the ℤ-extension and the truncation; that is an isomorphism of complexes and carries no sign, but it is work for D3, not D2.
   - **The unit**: only per open. H3 states `holomorphicFormPullback_ofConstant`; no square of presheaf or sheaf maps is stated. The presheaf square is a one-line consequence and elaborates (probe P4): `constantsToHolomorphicDeRhamZero Y e ≫ holomorphicDeRhamPresheafPullback g 0 = (TopCat.Presheaf.pushforward AddCommGrpCat (Cup.pointMap g)).map (constantsToHolomorphicDeRhamZero X d)`. No `eqToHom` is needed, because the pushforward of upstream's constant presheaf `𝓒ᵖ(↧(ComplexPoint X); ℂ)` is `𝓒ᵖ(↧(ComplexPoint Y); ℂ)` by `rfl` (probe P3).
   - **The rational form**: only on presheaves (`rationalHolomorphicFormPresheafPullback`). D3 works in `Cup.ShQ`, so it needs `Ω^p_ℚ,Y ⟶ g_* Ω^p_ℚ,X` as sheaves, its adjoint `pullbackQ (Ω^p_ℚ,Y) ⟶ Ω^p_ℚ,X`, the forget square to the sheaf map of H4, and the ℚ unit square on presheaves. All four elaborate (probes P5, P6, P10, P11). Forgetting ℚ commutes with the pushforward on objects by `rfl` (P10), so the forget square needs no cast.
   - **The unit square against `pullbackQX`**: `(pullbackQ (pointMap g)).map (rationalConstantsToFormsSheaf Y e) ≫ adj 0 = (pullbackQX (pointMap g)).hom ≫ rationalConstantsToFormsSheaf X d` elaborates (P7). It is D3's work, not D2's. `pullbackQX` is defined by `leftAdjointUniq`, so the square needs the transpose of `pullbackQX` under `constantSheafAdj`, which reduces it to global sections, where both sides send 1 to the class of the constant 1. Record it as the first sub-rung of D3's split.

   Required change 1 adds the missing D2-side items as a fifth sub-rung.

7. **A sign trap for D3, and how to avoid it.** The sketch's Signs paragraph says D3 can introduce (−1)^n through shift isomorphisms. That risk applies if D3 builds a derived pullback functor with its own `CommShift` structure and compares it with `pullbackH`. It goes away if D3 defines the form-level map on hypercohomology as `Abelian.Ext.mapExactFunctor (pullbackQ (pointMap g))` followed by composition with the adjoint form map, the same `mapExactFunctor` that `conjExt` uses: then both sides share one set of shift isomorphisms and the comparison is the unit square of finding 6. Put this in D3's sketch as the recommended construction, and keep the check at g = 𝟙 (finding 8) as the test.

8. **The identity law is cheap and should be stated.** `(Opens.map (Cup.pointMap (𝟙 X))).obj V = V` and `OpenHolomorphicFunctions X d (op ((Opens.map (Cup.pointMap (𝟙 X))).obj V)) = OpenHolomorphicFunctions X d (op V)` hold by `rfl` (probes P8, P9). So `holomorphicFunctionPullback (𝟙 X) V = AlgHom.id ℂ _` and `holomorphicFormPullback (𝟙 X) V p = LinearMap.id` are statable without casts, and should follow from `_apply` and upstream's `Algebra.DeRham.map_id`. The sketch asks D3 to check its map at g = 𝟙; these are the form-level inputs of that check, and they exclude the zero map for every X with a nonempty open. Composition, (g ≫ h)^* = g^* followed by h^* on preimages, is optional; F1 does not use it (it uses `deRhamPullback_comp` on H_dR).

9. **The test T: signs, recomputed.** Coordinates (row "Plane cubic E and its charts"): x = X/Z, y = Y/Z on z ≠ 0; u = X/Y, w = Z/Y on y ≠ 0. `ellipticI` is [X : Y : Z] ↦ [−X : iY : Z] (row "Complex multiplication on E", pinned by (i, 1 − i) ↦ (−i, 1 + i)). Then:
   - x ∘ [i] = −x, y ∘ [i] = iy, u ∘ [i] = −X/(iY) = iu, w ∘ [i] = Z/(iY) = −iw;
   - V₁ = {z ≠ 0, y ≠ 0}, V₂ = {z ≠ 0, 3x² − 1 ≠ 0}, V₃ = {y ≠ 0, 1 + 2uw ≠ 0} are [i]-stable, since (−x)² = x² and (iu)(−iw) = uw; at O, u = w = 0 on both sides;
   - on V₁: [i]^*(w dx) = (−iw) d(−x) = (−i)(−1) w dx = i · w dx;
   - on V₂: a = (3x² − 1)⁻¹ is invariant, [i]^*(2a dy) = 2a d(iy) = i · 2a dy;
   - on V₃: b = (1 + 2uw)⁻¹ is invariant, [i]^*(−2b du) = −2b d(iu) = i · (−2b du);
   - [Silverman2009]: [i]^*(dx/y) = d(−x)/(iy) = −(1/i) dx/y = i dx/y (locator unverified).

   All three identities give +i, so T's eigenvalue is +i, and `_ne` with −i is the right guard. The scalar acts on `HolomorphicForm` as `Complex.I •`, upstream's ℂ-module on the quotient. In Kähler forms, (−i w) • D(−x) = (i w) • D x, and `Algebra.DeRham.mk` is ℂ-linear in the coefficient, so the V₁ identity is an equality of representatives. All three local identities are needed: sheaf separation through `ellipticOmega_eq_of_res` uses the whole cover, and V₁ alone misses the four points off it.

   T is a test of D2. It is off F1's critical path: the sketch's D6 obtains the eigenvalue from `Module.End.exists_eigenvalue` on F¹H¹(E), and F1 needs both eigenspaces, so which of ±i meets pr₁^*ω does not matter. The kind should be `test`.

   T should name upstream's scalar directly. The scratch abbrev `formSheafScalar` is `rfl` to `(scalarHolomorphicDeRhamComplex X d c).f p`, but a reader must check that. Either state T with upstream's term, or keep the abbrev and make the `rfl` a named declaration (required change 4).

10. **Route comparison.**
    - **Hodge route estimate.** The D2 part (H1 to H4 at 450 to 650 lines, plus the fifth sub-rung at about 80 to 120) is credible: H2 has a line-for-line upstream template (finding 4), H2a is closed, and H3 follows `holomorphicFormRestriction`. D3 (500 to 800) has no sketch. It is the dominant uncertainty of the route, and the table should say so. Its risk sits in the transport of finding 6 (the transpose of `pullbackQX`, the ℤ-extension) and in the construction choice of finding 7; the forms are done by then. D4 (about 40, from `deRhamPullback_unique` and `stupidTruncMap`) and D6 (about 100) look right. The total of 1250 to 1800 is plausible but unbacked for D3.
    - **The divisor route needs a group law that the ladder lacks.** No morphism of E × E built from a group law exists: a grep of `HodgeLadder/` and `port/` for `GrpObj` finds only the binders of `WeilClassesAlgebraicSurface` (`Weil/Surface/Statement.lean`, `Reduction.lean`), and nothing defines addition or subtraction on `ellipticCurve`. `weil-elliptic-square-grpobj` is open, its note says the group law on `ellipticCurve` is still missing, and its `depends_on` includes `weil-elliptic-square`. V1 of route (b) would therefore need its own rung, with `weil-elliptic-square-grpobj` depending on it, or F1 would depend on a rung that depends on F1. The sketch's claim that V1 "feeds" `weil-elliptic-square-grpobj` is right once the edge is reversed. Add that remark to the table.
    - **The divisor route skips the balance clause.** Confirmed: F1's ledger statement is the inclusion W ≤ span of cycle classes, and exhibiting [Δ], [Γ_[i]], [pt × E], [E × pt] proves it without `IsWeilTypeSurface`.
    - **Kill row.** I agree with the rewording. No release has occurred on H2, the descent now has an upstream template, and route (b) costs more and has a dependency problem. Required change 6 gives the exact text.

11. **Conventions (question 6).** The rung uses these conventions:
    - **direction**: contravariant in g, sheaves to direct images, Ω^p_Y ⟶ g_* Ω^p_X, with the adjoint through `pullbackPushforwardAdjunction ... |>.homEquiv |>.symm`. A transpose carries no sign.
    - **chart covariance**: precomposition with the chart derivative of g, upstream's convention in `chartEvaluation_fixedChartTransition` (finding 1).
    - **unit**: constants to constants, no scalar.
    - **d and ∧**: commute with no sign. The wedge is `map_formWedge`, multiplicative of degree 0.
    - **ℂ-scalar in T**: upstream's `scalarHolomorphicDeRhamComplex`.
    - **eigenvalue sign**: [i]^*ω = +iω for `ellipticI` = [−x : iy : z].

    Truth dependence:
    - H2 is an equality whose truth depends on the precomposition direction. Pushing forward along DF⁻¹ would be a different statement, false for non-invertible DF.
    - H1, H3, H4 are definitions pinned by equalities with no free sign.
    - T is an equality sensitive to i against −i, from row "Complex multiplication on E". It is insensitive to the normalization ω = dx/y against dx/2y, because the identity is linear in ω.
    - Span statements downstream (W ≤ Hodge, F1) are insensitive to the sign of the eigenvalue.

    No cited or assumed input enters: the rung proves its compatibilities. A new row "Pullback of holomorphic forms" is required (change 5). When T is checked, the row "Holomorphic form on E" needs its clause "is not yet checked and cannot be stated at the pin" replaced (change 5, second part); leave it until then.

12. **Equality first (question 7).** Every item is an equality, proved exactly: H2's chain rule, the naturality squares, T. There is no inclusion and no "up to a scalar". The one membership statement (`map_holomorphicFunctionPullback_mem_chartEvaluationKernel`) is a step toward the definition of H3, whose content is the exact equalities `_mk`, `_restriction`, `_differential`, `_ofConstant`, `_wedge`.

13. **Non-vacuity test (question 7b).** The smallest test that fails if D2 were trivially true is T's `ellipticOmega_pullback_ellipticI` together with `ellipticOmega_pullback_ellipticI_ne`, in upstream's names `holomorphicDeRhamSheaf`, `scalarHolomorphicDeRhamComplex` and the ladder's `ellipticOmega`, `ellipticOmega_ne_zero`. Neither exists yet; both are part of rung T. The general-X test is the identity law of finding 8 (to be added to H1 and H3), and H2 at g = 𝟙 coincides with upstream's `chartEvaluation_fixedChartTransition` by `rfl` on F (P2).

14. **Pin drift (question 8).** None. The sketch was written at upstream `2ead713`, the current pin; `git diff --stat d96116c 77e93e3 -- HodgeLadder lakefile.toml lake-manifest.json` is empty, so the ladder sources the scratch file imports match `main`.

15. **Ids, dependencies, sizes, readiness (question 6 of the brief).**
    - **Ids**: `holomorphic-function-pullback`, `holomorphic-form-chain-rule`, `holomorphic-form-pullback-presheaf`, `elliptic-omega-cm` and `rational-form-pullback` are unused in the ledger.
    - **Dependencies**: `complex-point-map-analytic`, `wedge-presheaf`, `rational-de-rham-complex`, `elliptic-omega` and `elliptic-cm-points` are checked. `holomorphic-form-pullback` is open, with D3 its only dependent.
    - **Sizes**: H1 small; H2 medium (generous, finding 4); H3 medium; H4 medium once the rational items move to the fifth sub-rung; the fifth sub-rung small to medium; T medium.
    - **Readiness**: H1 is ready now. The others are ready after their predecessors.

## Required changes

1. **Add a fifth sub-rung `rational-form-pullback` (H5)** and move the rational items from H4 into it. Add this row to the sketch's sub-rung table after the H4 row:

   > | `rational-form-pullback` (H5) | `rationalHolomorphicFormPresheafPullback`, `whiskerRight_rationalHolomorphicFormPresheafPullback` (moved from H4); `rationalConstantsToFormsPresheaf_comp_pullback` (`rationalConstantsToFormsPresheaf Y e ≫ rationalHolomorphicFormPresheafPullback g 0 = Functor.whiskerLeft (Opens.map (Cup.pointMap g)).op (rationalConstantsToFormsPresheaf X d)`); `rationalHolomorphicFormSheafPullback p : rationalHolomorphicFormSheaf Y e p ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) (Cup.pointMap g)).obj (rationalHolomorphicFormSheaf X d p)` with its `toSheafify` square and its differential square; the forget square `(Cup.forgetSheaf _).map (rationalHolomorphicFormSheafPullback g p) ≫ (TopCat.Sheaf.pushforward AddCommGrpCat (Cup.pointMap g)).map (forgetRationalHolomorphicFormSheafIso X d p).hom = (forgetRationalHolomorphicFormSheafIso Y e p).hom ≫ holomorphicDeRhamSheafPullback g p`; the adjoint in `Cup.ShQ` through `TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℚ) (Cup.pointMap g)` | H4, `rational-de-rham-complex` | small to medium, 80 to 120 | after H4 |

   In the H4 row, replace "`rationalHolomorphicFormPresheafPullback`, `whiskerRight_…`, the adjoint" with "the adjoint, `constantsToHolomorphicDeRhamZero_comp_pullback` (`constantsToHolomorphicDeRhamZero Y e ≫ holomorphicDeRhamPresheafPullback g 0 = (TopCat.Presheaf.pushforward AddCommGrpCat (Cup.pointMap g)).map (constantsToHolomorphicDeRhamZero X d)`)", and change its "Depends on" cell to "H3". Add `rational-form-pullback` to the `depends_on` of `de-rham-hypercohomology-pullback` (ledger entry below).

2. **Add the identity laws.** In the H1 row of the table, append "`holomorphicFunctionPullback_id` (`holomorphicFunctionPullback (𝟙 X) V = AlgHom.id ℂ _`, no cast: the preimage along 𝟙 is `V` by `rfl`)". In the H3 row, append "`holomorphicFormPullback_id` (`holomorphicFormPullback (𝟙 X) V p = LinearMap.id`)".

3. **Close the H2a openness goal in the sketch's text.** In the first paragraph, replace "the chart-differentiability step H2a closed in scratch except one openness goal" with "the chart-differentiability step H2a closed in scratch (the openness goal by `isOpen_extChartAt_source`, the continuity of `Point.continuousMap g` and `isOpen_inter_preimage_symm`, as in upstream's `isOpen_chartSectionDomain`; red team finding 4)". In proof idea step 3, append: "Template: upstream's `chartSectionDifferential_fixedChartTransition` and `chartEvaluation_fixedChartTransition` (`HolomorphicPoincare.lean`), the case g = 𝟙, where e_z ∘ Point.map (𝟙 X) ∘ e'⁻¹ is `fixedChartTransition X d z z'` by `rfl`."

4. **T names upstream's scalar.** In the T row and the test statement, either write `((scalarHolomorphicDeRhamComplex ellipticCurve (dim ellipticCurve.left) c).f 1).hom.app (op ⊤)` for S_c, or keep `formSheafScalar` and add to T's declarations `formSheafScalar_eq : (scalarHolomorphicDeRhamComplex X d c).f p = formSheafScalar X d p c := rfl`. Set T's kind to `test`.

5. **Conventions.** Add this row to `docs/conventions.md` after "Pullback on de Rham cohomology" when H1 is posted:

   > | Pullback of holomorphic forms | this repository, rungs `holomorphic-function-pullback`, `holomorphic-form-chain-rule`, `holomorphic-form-pullback-presheaf`, `holomorphic-form-pullback`, `rational-form-pullback` (planned names `holomorphicFunctionPullback`, `chartEvaluation_map_holomorphicFunctionPullback`, `holomorphicFormPullback`, `holomorphicDeRhamSheafPullback`, `rationalHolomorphicFormSheafPullback`); upstream `chartEvaluation`, `chartEvaluationKernel`, `Algebra.DeRham.map`, `chartEvaluation_fixedChartTransition`, `ContinuousAlternatingMap.compContinuousLinearMap` | g : X ⟶ Y gives Ω^p_Y ⟶ g_* Ω^p_X, f ↦ f ∘ Point.map g on functions and `Algebra.DeRham.map` on Kähler forms; in charts e' at z' of X and e_z at z of Y, the evaluation of g^*θ at y' is that of θ at F y' precomposed in every slot with `fderiv ℂ F y'`, F = e_z ∘ Point.map g ∘ e'⁻¹, upstream's chart-change convention (the case g = 𝟙 is `chartEvaluation_fixedChartTransition`, F = `fixedChartTransition` by `rfl`); constants to constants, d and ∧ with no sign; the adjoint g⁻¹Ω^p_Y ⟶ Ω^p_X is `homEquiv.symm` of Mathlib's `pullbackPushforwardAdjunction`, no sign | H2 and the naturality squares are exact equalities; they depend on the precomposition direction and on no orientation. Spans and memberships downstream are insensitive. Any (−1)^n between the induced map on H_dR and `deRhamPullback` would come from shift isomorphisms in D3, avoided by building D3 on the `Abelian.Ext.mapExactFunctor (pullbackQ _)` of `conjExt` | red team 2026-11-28 (`docs/sketches/holomorphic-form-pullback.redteam.md`): H2 at g = 𝟙 matched with upstream by `rfl` on F, H2a closed in scratch, statements elaborated |

   When `elliptic-omega-cm` is checked, replace in row "Holomorphic form on E" the words "is not yet checked and cannot be stated at the pin: neither upstream nor the ladder has a pullback of holomorphic forms, and `deRhamPullback` acts on H_dR through rational cohomology" with "is checked (`ellipticOmega_pullback_ellipticI`, rung `elliptic-omega-cm`, with the guard `_ne` against −i); on H_dR it needs `de-rham-hypercohomology-pullback`, since `deRhamPullback` acts through rational cohomology".

6. **Kill row.** In `docs/notes/2026-11-27-t1-plan.md` §7, replace the row

   > | `holomorphic-form-pullback` | two releases on the descent through `chartEvaluationKernel` | Hodge route of F1 dead; divisor route of §3 |

   with

   > | `holomorphic-form-chain-rule` | two releases on the descent through `chartEvaluationKernel` | a thinker session on H2 (the upstream template `chartEvaluation_fixedChartTransition`, the fallback through `chartExtMap`); only if it finds no route is the Hodge route of F1 dead and the divisor route of §3 adopted, with the group law of E as its own rung |

   and in the D2 paragraph of the plan replace "Kill criterion: two releases on that descent end the Hodge route of the instance; the divisor route of §3 is the fallback." with "Kill criterion: two releases on the descent (sub-rung `holomorphic-form-chain-rule`) open a thinker session before the divisor route of §3 is adopted; that route costs more and needs the group law of E (red team `docs/sketches/holomorphic-form-pullback.redteam.md`, finding 10)."

7. **Route table.** In the sketch's route table, append to the (a) Risk cell "; D3 has no sketch and dominates the uncertainty of the total" and to the (b) Reuse cell "; `weil-elliptic-square-grpobj` depends on `weil-elliptic-square`, so V1 needs its own rung and that edge reversed".

## Ledger entries

Replace the entry `holomorphic-form-pullback` and add five entries. `declarations` is `[]` and `contributors` is `[]` in each.

```json
{
  "id": "holomorphic-function-pullback",
  "title": "Pullback of upstream's holomorphic functions along g : X ⟶ Y: holomorphicFunctionPullback g V : OpenHolomorphicFunctions Y e (op V) →ₐ[ℂ] OpenHolomorphicFunctions X d (op ((Opens.map (Cup.pointMap g)).obj V)), f ↦ f ∘ Point.map g, with _apply, _restriction and _id",
  "status": "open",
  "kind": "foundation",
  "module": null,
  "depends_on": ["complex-point-map-analytic"],
  "note": "Sketch: docs/sketches/holomorphic-form-pullback.md (H1); plan docs/notes/2026-11-27-t1-plan.md, node D2. Analyticity of x ↦ f ⟨g x, _⟩ on g⁻¹V from contMDiff_pointMap and contMDiffAt_subtype_iff (Mathlib has no codomain restriction of ContMDiff into an open, so define the function directly). _apply pins the map pointwise; _id: holomorphicFunctionPullback (𝟙 X) V = AlgHom.id ℂ _, no cast (preimage along 𝟙 is V by rfl). No sign. Red team: docs/sketches/holomorphic-form-pullback.redteam.md (statement pass with changes). Failed so far: nothing (new). Size: small, 60 to 90. Ready."
}
```

```json
{
  "id": "holomorphic-form-chain-rule",
  "title": "Chain rule and descent: chartEvaluation of Algebra.DeRham.map (holomorphicFunctionPullback g V) p θ at y' in the chart at z' equals (chartEvaluation θ at e_z (g (e'⁻¹ y'))).compContinuousLinearMap (fderiv ℂ (e_z ∘ Point.map g ∘ e'⁻¹) y'); hence the map carries chartEvaluationKernel into chartEvaluationKernel",
  "status": "open",
  "kind": "foundation",
  "module": null,
  "depends_on": ["holomorphic-function-pullback"],
  "note": "Sketch: docs/sketches/holomorphic-form-pullback.md (H2). Declarations planned: differentiableAt_chart_pointMap (H2a, closed in scratch including the openness goal), the chain rule for chartSectionDifferential (H2b), chartEvaluation_map_holomorphicFunctionPullback, map_holomorphicFunctionPullback_mem_chartEvaluationKernel (z = g(e'⁻¹ y'), hz by mem_extChartAt_source). Template: upstream chartSectionDifferential_fixedChartTransition and chartEvaluation_fixedChartTransition (HolomorphicPoincare.lean), the case g = 𝟙 (F = fixedChartTransition by rfl). Convention row \"Pullback of holomorphic forms\": precomposition in every slot with the chart derivative of g, upstream's chart-change convention; exact, no sign. Kill criterion: two releases on the descent open a thinker session before the divisor route of plan §3 is adopted (plan §7). Fallback inside: compare the two algebra maps through chartExtMap by ExteriorAlgebra.hom_ext and Derivation.liftKaehlerDifferential_unique. Red team: docs/sketches/holomorphic-form-pullback.redteam.md. Failed so far: nothing (new). Size: medium, 150 to 220. After H1."
}
```

```json
{
  "id": "holomorphic-form-pullback-presheaf",
  "title": "holomorphicFormPullback g V p : HolomorphicForm Y e (op V) p →ₗ[ℂ] HolomorphicForm X d (op ((Opens.map (Cup.pointMap g)).obj V)) p, liftQ of mkQ ∘ Algebra.DeRham.map, commuting exactly with holomorphicFormRestriction, holomorphicFormDifferential, holomorphicFormOfConstant and holomorphicWedge, with _id, and the presheaf morphism holomorphicDeRhamPresheafPullback",
  "status": "open",
  "kind": "foundation",
  "module": null,
  "depends_on": ["holomorphic-form-chain-rule", "wedge-presheaf"],
  "note": "Sketch: docs/sketches/holomorphic-form-pullback.md (H3). Declarations planned: holomorphicFormPullback, _mk (rfl), _restriction, _differential, _ofConstant, _wedge, _id (holomorphicFormPullback (𝟙 X) V p = LinearMap.id, from Algebra.DeRham.map_id), holomorphicDeRhamPresheafPullback into TopCat.Presheaf.pushforward AddCommGrpCat (Cup.pointMap g). Restriction from Algebra.DeRham.map_comp and H1; d from map_differential; unit from map_ofConstant; wedge from map_formWedge and holomorphicWedge_mk, no sign. Red team: docs/sketches/holomorphic-form-pullback.redteam.md. Failed so far: nothing (new). Size: medium, 120 to 160. After H2."
}
```

```json
{
  "id": "holomorphic-form-pullback",
  "title": "Pullback of upstream's holomorphic forms on sheaves: holomorphicDeRhamSheafPullback g p : holomorphicDeRhamSheaf Y e p ⟶ g_* holomorphicDeRhamSheaf X d p, determined by its toSheafify square, commuting with holomorphicDeRhamSheafDifferential; the map of complexes holomorphicDeRhamComplexPullback; the presheaf unit square against constantsToHolomorphicDeRhamZero; the adjoint g⁻¹Ω^p_Y ⟶ Ω^p_X",
  "status": "open",
  "kind": "foundation",
  "module": null,
  "depends_on": ["holomorphic-form-pullback-presheaf"],
  "note": "Plan: docs/notes/2026-11-27-t1-plan.md, node D2; sketch docs/sketches/holomorphic-form-pullback.md (H4; split into H1 to H5 and the test elliptic-omega-cm). Declarations planned: holomorphicDeRhamSheafPullback (sheafifyLift then g_* of toSheafify), toSheafify_comp_holomorphicDeRhamSheafPullback, holomorphicDeRhamSheafPullback_differential, holomorphicDeRhamComplexPullback, _f, constantsToHolomorphicDeRhamZero_comp_pullback (constantsToHolomorphicDeRhamZero Y e ≫ holomorphicDeRhamPresheafPullback g 0 = (TopCat.Presheaf.pushforward AddCommGrpCat (Cup.pointMap g)).map (constantsToHolomorphicDeRhamZero X d); the pushforward of 𝓒ᵖ is 𝓒ᵖ by rfl), holomorphicDeRhamSheafPullbackAdj (homEquiv.symm of TopCat.Sheaf.pullbackPushforwardAdjunction). The rational form is rung rational-form-pullback. Kill criterion moved to holomorphic-form-chain-rule. Red team: docs/sketches/holomorphic-form-pullback.redteam.md (statement pass with changes). Failed so far: nothing (new). Size: medium, 120 to 180. After H3."
}
```

```json
{
  "id": "rational-form-pullback",
  "title": "The rational pullback for D3: rationalHolomorphicFormSheafPullback g p : rationalHolomorphicFormSheaf Y e p ⟶ g_* rationalHolomorphicFormSheaf X d p in sheaves of ℚ-vector spaces, over holomorphicDeRhamSheafPullback through forgetRationalHolomorphicFormSheafIso, with the ℚ unit square on presheaves and the adjoint into pullbackQ",
  "status": "open",
  "kind": "foundation",
  "module": null,
  "depends_on": ["holomorphic-form-pullback", "rational-de-rham-complex"],
  "note": "Sketch: docs/sketches/holomorphic-form-pullback.md (H5, added by the red team, finding 6). Declarations planned: rationalHolomorphicFormPresheafPullback and whiskerRight_rationalHolomorphicFormPresheafPullback (= holomorphicDeRhamPresheafPullback g p, moved from H4); rationalConstantsToFormsPresheaf_comp_pullback (rationalConstantsToFormsPresheaf Y e ≫ rationalHolomorphicFormPresheafPullback g 0 = Functor.whiskerLeft (Opens.map (Cup.pointMap g)).op (rationalConstantsToFormsPresheaf X d)); rationalHolomorphicFormSheafPullback with its toSheafify and differential squares; the forget square ((Cup.forgetSheaf _).map (rationalHolomorphicFormSheafPullback g p) ≫ (TopCat.Sheaf.pushforward AddCommGrpCat (Cup.pointMap g)).map (forgetRationalHolomorphicFormSheafIso X d p).hom = (forgetRationalHolomorphicFormSheafIso Y e p).hom ≫ holomorphicDeRhamSheafPullback g p; forget commutes with pushforward on objects by rfl); the adjoint pullbackQ (Cup.pointMap g) (Ω^p_ℚ,Y) ⟶ Ω^p_ℚ,X. All statements elaborated in scratch. The unit square against pullbackQX is D3's first sub-rung. No sign. Failed so far: nothing (new). Size: small to medium, 80 to 120. After H4."
}
```

```json
{
  "id": "elliptic-omega-cm",
  "title": "[i]^*ω = iω on E: (holomorphicDeRhamSheafPullback ellipticI 1).hom.app (op ⊤) ellipticOmega = ((scalarHolomorphicDeRhamComplex ellipticCurve (dim ellipticCurve.left) Complex.I).f 1).hom.app (op ⊤) ellipticOmega, and ≠ the same with −i",
  "status": "open",
  "kind": "test",
  "module": null,
  "depends_on": ["holomorphic-form-pullback", "elliptic-omega", "elliptic-cm-points"],
  "note": "Sketch: docs/sketches/holomorphic-form-pullback.md (T). Test of D2, off the critical path of F1 (D6 takes the eigenvalue from Module.End.exists_eigenvalue). Declarations planned: ellipticOmega_pullback_ellipticI, ellipticOmega_pullback_ellipticI_ne (−i), ellipticI_preimage_overlapOpen and its V₂, V₃ forms, the coordinate identities x ∘ [i] = −x, y ∘ [i] = iy, u ∘ [i] = iu, w ∘ [i] = −iw, the local identities [i]^*(w dx) = i · w dx on V₁, [i]^*(2a dy) = i · 2a dy on V₂, [i]^*(−2b du) = i · (−2b du) on V₃ (a, b invariant), then ellipticOmega_eq_of_res-style separation. If the abbrev formSheafScalar is kept, formSheafScalar_eq (rfl to upstream's scalarHolomorphicDeRhamComplex component) is a declaration. Signs: rows \"Complex multiplication on E\" ([i] = [−x : iy : z]) and \"Holomorphic form on E\"; the statement holds for +i and fails for −i; insensitive to ω ↦ cω. Red team: docs/sketches/holomorphic-form-pullback.redteam.md (finding 9, signs recomputed). Failed so far: nothing (new). Size: medium, 180 to 250. After H4."
}
```

Edit of the existing entry `de-rham-hypercohomology-pullback`: `depends_on` becomes `["holomorphic-form-pullback", "rational-form-pullback", "de-rham-pullback", "rational-de-rham-complex"]`, and append to its note: "Red team holomorphic-form-pullback (findings 6, 7): first sub-rung of the split is the unit square (pullbackQ (Cup.pointMap g)).map (rationalConstantsToFormsSheaf Y e) ≫ adj 0 = (Cup.pullbackQX (Cup.pointMap g)).hom ≫ rationalConstantsToFormsSheaf X d (elaborated), through the transpose of pullbackQX under constantSheafAdj; build the map on Ext from the Abelian.Ext.mapExactFunctor (pullbackQ _) of conjExt so that no (−1)^n from shift isomorphisms can appear; check the map at g = 𝟙 with holomorphicFormPullback_id; commute g_* with the ℤ-extension and stupidTrunc for D4."

## Attempts that failed or were set aside

- A ten-line proof of T or `_ne` from the definitions: not possible while the pullback is open. With T, `_ne` follows from `ellipticOmega_ne_zero` (finding 5), as a guard should.
- A degenerate H2 (right side extended by zero, or `fderiv` junk): both excluded (finding 4).
- A codomain restriction of `ContMDiff` into an open in Mathlib, which would simplify H1: only `ContMDiff.codRestrict_sphere` exists. The sketch's direct definition stands.
- A cycle in the divisor route: found (finding 10), so the route needs an edge reversal before it can be posted.
