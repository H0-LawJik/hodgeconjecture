# Sketch: `fibre-class-pullback`

Date 2026-11-28, issue #309, `main` at `4d70ca0`, upstream pin `2ead713`. Kind `foundation`. This is a plan, and nothing in it is checked. The statements below elaborate at the pin in a scratch file. In that file the chart form (FC1, FC2) and both ℙ¹ × ℙ¹ instances (FC4a, FC4b) also compose with the standard axioms (`#print axioms`; about 60 s for the file). The smooth form (FC6) is left with `sorry`. A scratch composition is not a checked rung; each one still needs its own file, the checker and a red-team pass.

**Red team.** `docs/sketches/fibre-class-pullback.redteam.md`, pass with changes; its eight required changes are applied below (2026-11-28). Posted rungs: `fibre-class-pullback-charts`, `fibre-class-pullback-p1p1`, `holomorphic-adapted-chart`, `smooth-tied-charts`; `fibre-class-pullback` keeps its id with the smooth form. Not posted: `fibre-class-sign-control` (red team finding 9) and `smooth-preimage-coheight` (finding 6, optional, later).

## Statement

**Plain words.** Let g : X' ⟶ X be a morphism of smooth integral projective varieties over ℂ, Z ⊆ X integral of codimension p with generic point x, and suppose g⁻¹ Z is integral of codimension p with generic point x'. If g is smooth, then g^*[Z] = [g⁻¹ Z] in H^{2p}(X'(ℂ); ℚ), exact, sign +. The same identity holds in a *chart form* that does not need g smooth: suppose that near every point y of Z' ∖ Z'_sing there are holomorphic charts e of X adapted to Z and e' of X' adapted to Z', with g mapping e'.source into e.source and the normal coordinates tied, (e (g z)).2 = (e' z).2. This is transversality of g to Z along Z', in coordinates. First use: pr₁*[∞] = [{∞} × ℙ¹] and pr₂*[∞] = [ℙ¹ × {∞}] on ℙ¹ × ℙ¹.

Literature: for flat g the cycle map commutes with pullback, g^* cl(Z) = cl([g⁻¹ Z]) with the multiplicities of the components of g⁻¹ Z [`Fulton1998` §1.7 and ch. 19; numbering unverified]; for a submanifold and a map transversal to it, the Thom (fundamental) class pulls back to the Thom class of the preimage [`Iversen1986`; `MilnorStasheff1974`; sections unverified]. How the definitions differ: upstream defines [Z] only for an integral Z, by the coclass of complex normal coordinates on Z_reg extended by purity (`docs/cycle-class.md`). The hypothesis "g⁻¹ Z integral" therefore stands in for the literature's multiplicities. For smooth g, g⁻¹ Z is reduced, so its multiplicity is one (unverified at the pin). Codimension p is preserved by flat g (unverified), but upstream's class needs `hx'` as an argument anyway.

**Proposed Lean** (namespace `HodgeLadder.Fibre`; `supportedPullback`, `forgetSupport_supportedPullback` from `HodgeLadder.Supported.Pullback`; `pullbackCoh` from `HodgeLadder.Cup`; upstream `cycleComponentSheafClass`, `cycleComponentSupportedInjectiveClass`, `cycleComponentAnalyticClosedSupport`, `cycleComponentSmoothSupportAmbientOpen`, `chartNormalProjectionCoclass`). The chart pair at y is a Prop over existing objects (it is not an interface for a missing object, decision 0003). Inlining it is possible if the red team prefers:

```lean
def TiedChartPair {X X' : Over (Spec ↧ℂ)} (g : X' ⟶ X) (d d' p : ℕ)
    [ChartedSpace (Fin d → ℂ) (ComplexPoint X)] [ChartedSpace (Fin d' → ℂ) (ComplexPoint X')]
    (Z : Set (ComplexPoint X)) (Z' : Set (ComplexPoint X')) (y : ComplexPoint X') : Prop :=
  ∃ (m m' : ℕ) (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin m → ℂ) × (Fin p → ℂ)))
    (e' : OpenPartialHomeomorph (ComplexPoint X') ((Fin m' → ℂ) × (Fin p → ℂ))),
    (∃ L : ((Fin m → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ), e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)) ∧
    (∃ L' : ((Fin m' → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d' → ℂ), e'.trans L'.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin d' → ℂ) ω (ComplexPoint X')) ∧
    (∀ z ∈ e.source, z ∈ Z ↔ (e z).2 = 0) ∧ (∀ z ∈ e'.source, z ∈ Z' ↔ (e' z).2 = 0) ∧
    y ∈ e'.source ∧ Set.MapsTo (Point.map g) e'.source e.source ∧
    ∀ z ∈ e'.source, (e (Point.map g z)).2 = (e' z).2

variable {X X' : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
  {d d' : ℕ} [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension d' X'.hom]

-- FC2, chart form (supported form `supportedPullback_cycleClass_of_charts`, same hypotheses,
-- conclusion `supportedPullback g Z Z' hZ (2 * p) [Z]_sup = [Z']_sup`)
theorem pullbackCoh_cycleComponentSheafClass_of_charts (g : X' ⟶ X) (x : X.left) (x' : X'.left)
    {p : ℕ} (hx : Order.coheight x = p) (hx' : Order.coheight x' = p)
    (hZ : ⇑(Point.continuousMap g) ⁻¹' (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ⊆
      cycleComponentAnalyticClosedSupport X' x')
    (hcharts : ∀ y ∈ (cycleComponentAnalyticClosedSupport X' x' : Set (ComplexPoint X')),
      y ∈ cycleComponentSmoothSupportAmbientOpen X' x' →
      TiedChartPair g d d' p (cycleComponentAnalyticClosedSupport X x)
        (cycleComponentAnalyticClosedSupport X' x') y) :
    pullbackCoh g (2 * p) (cycleComponentSheafClass X x hx) = cycleComponentSheafClass X' x' hx'

-- FC6, the rung's title: g smooth, g⁻¹ Z integral with generic point x'
/-- ... `hpre` is read on scheme points. It is the literature's integrality of the
scheme-theoretic preimage only because smooth g makes g⁻¹Z reduced; with `Flat` in place of
`Smooth` the statement is false (z ↦ z² on ℙ¹, Z = {∞}, g^*[∞] = 2[∞]). `hx'` is redundant for
flat g and is kept as an argument. -/
theorem pullbackCoh_cycleComponentSheafClass_of_smooth (g : X' ⟶ X) [Smooth g.left]
    (x : X.left) (x' : X'.left) {p : ℕ} (hx : Order.coheight x = p) (hx' : Order.coheight x' = p)
    (hpre : ⇑g.left ⁻¹' closure {x} = closure {x'}) :
    pullbackCoh g (2 * p) (cycleComponentSheafClass X x hx) = cycleComponentSheafClass X' x' hx'

-- FC4, the first use (open HodgeLadder.Tests; d = 1, d' = 2)
theorem pullbackCoh_prodFst_infty :
    pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst
theorem pullbackCoh_prodSnd_infty :
    pullbackCoh (prod.snd : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd
```

`hpre` is the literature's hypothesis read on underlying sets. For smooth g, the scheme-theoretic preimage Z ×_X X' is reduced, so it is integral exactly when its underlying set is irreducible with generic point x' (unverified at the pin). `hZ` follows from `hpre` by upstream's `underlying_map` (`rfl`).

**Rung-file requirements (red team changes 2, 4, 5, 6).**

| Rung file | Must |
|---|---|
| `HodgeLadder.Fibre.Smooth` (`fibre-class-pullback`) | carry this text in the FC6 docstring: "`hpre` is read on scheme points. It is the literature's integrality of the scheme-theoretic preimage only because smooth g makes g⁻¹Z reduced; with `Flat` in place of `Smooth` the statement is false (z ↦ z² on ℙ¹, Z = {∞}, g^*[∞] = 2[∞]). `hx'` is redundant for flat g and is kept as an argument." Non-vacuity test: FC4a re-derived from FC6 at pr₁, with `Smooth (prod.fst : p1p1 ⟶ projectiveLine).left` by `MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod projectiveLine projectiveLine).flip inferInstance` (instance search does not find it) and the scheme-level `hpre` `⇑(prod.fst : p1p1 ⟶ projectiveLine).left ⁻¹' closure {infty} = closure {p1p1FibreFst}` as a lemma |
| `HodgeLadder.Tests.P1p1FibrePullback` (`fibre-class-pullback-p1p1`) | contain `p1p1FibreFst_class_ne_zero` and `p1p1FibreSnd_class_ne_zero` (from `p1p1Fibres_cup_ne_zero` with `add_cup`, `cup_add` at α = α' = 0); leave out the scratch file's trailing `example` about `(p1p1StdChart 0 1).source`, which proves nothing |
| `HodgeLadder.Fibre.Charts` (`fibre-class-pullback-charts`) | restate the `_of_dim` wrapper in namespace `HodgeLadder.Fibre` and import no `HodgeLadder.Tests` module; do not edit the checked `HodgeLadder.Tests.P1p1FstPullback` or `HodgeLadder.Normalization.GermNoReg` (frozen hubs, `docs/pin-walk.md`) |

## Why the ladder needs it

`cup-positive-degree-test` (open) reads pr₁*[pt] ∪ pr₂*[pt] against `p1p1Fibres_cup_eq_p1p1Corner` and `p1p1_point_class_ne_zero`. It needs both FC4a and FC4b; the ledger names only pr₁. Nothing else in the ledger depends on this rung (decision 0010). Recommend that `cup-positive-degree-test` depend on `fibre-class-pullback-p1p1`, and that `fibre-class-pullback` keep the smooth form, which stays open. Done in the ledger after the red team (2026-11-28).

## Proof idea

1. **FC1, characterization by charts.** Let α ∈ H^{2p}_Z(X; ℚ). Suppose that at every y ∈ Z ∩ U (U = X(ℂ) ∖ Z_sing(ℂ)) some holomorphic adapted chart e ∋ y has the restriction to e.source of upstream's transport of α equal to `chartNormalProjectionCoclass` of e. Then α = [Z]_sup. The two transports have equal germs at every point of ⊤ ⊓ U: off Z both germs are zero; on Z, use `supportRelativeCohomologyGerm_restrict`, the hypothesis, and `germ_transport_supportedClass_eq_chartNormalProjectionCoclass`. So `TopCat.Presheaf.section_ext`, `supportRelativeCohomologyToSheaf_injective_of_le` at ⊤ ⊓ U and `restrict_smoothSupportAmbientOpen_injective` at ⊤ make them equal, and the two `AddEquiv`s are injective. This is `cycleComponentSupportedInjectiveClass_unique` in local form, and only equalities move through it.
2. **FC2, chart form.** Apply FC1 on X' to β = g^*[Z]_sup. At y take the tied pair. `transport_supportedPullback` rewrites the transport of β as `relativeCohomologyMap` along `neighborhoodSupportPullbackPairMap (Point.map g)` at ⊤. `restrict_pullback_eq_chartNormalProjectionCoclass` (V = V' = ⊤, W = e.source, W' = e'.source) then applies, with hα the source form of `cycle-class-germ-no-reg` for e. `forgetSupport_supportedPullback` gives the absolute form.
3. **FC3, charts on ℙ¹ × ℙ¹.** pr₁: `p1p1StdChart 0 j` followed by `fstSplit` (j = 0 is `p1p1FstChart`; j = 1 reaches (∞, [0 : 1])). pr₂: `p1p1StdChart i 0` followed by `sndSplit`, (v₀, v₁) ↦ ((v₀), (v₁)). On ℙ¹, e = `lineAdaptedChart` in both cases. Cover: `exists_mem_projectiveChart_source 1` on the other factor (`HodgeLadder.Tests.ChartCohomology`, named by rung `p1p1-point-class-nonzero`). The scratch file's last `example`, under the docstring "FC3. The second chart pair", proves only `(p1p1StdChart 0 1).source ⊆ Set.univ`; it is a leftover and stays out of the rung file.
4. **FC4.** FC2 at d = 1, d' = 2 with FC3, `map_fst_mem_infty_support_iff` and `mem_p1p1FibreSnd_support_iff_snd` for hZ. Non-vacuity: [{∞} × ℙ¹] ≠ 0 and [ℙ¹ × {∞}] ≠ 0, from `p1p1Fibres_cup_ne_zero` with `add_cup` and `cup_add` (cup with 0 is 0); these are `p1p1FibreFst_class_ne_zero` and `p1p1FibreSnd_class_ne_zero`, five lines each in the red team's probe B.
5. **FC5, charts from smoothness.** For smooth g and `hpre`, (a) `Point.map g` is holomorphic (`analyticAt_localChart_symm_map`, at the pin) with surjective differential in upstream's `localChart` structure; (b) g maps Z'_reg into Z_reg, because regularity descends along flat local homomorphisms [`Stacks`; tag unverified]; (c) the C^ω inverse function theorem (Mathlib `ContDiffAt.toOpenPartialHomeomorph`, n = ω over ℂ) gives e' with (e' ·).2 = (e ·).2 ∘ g; (d) at every point of Z ∩ U a holomorphic chart of X adapted to Z, in the format of `cycle-class-germ`, from upstream's `closedImmersionHolomorphicFlatteningChart` as lifted in the proof of `germ_smoothSupportSection_eq` (rung `holomorphic-adapted-chart`). An alternative to (a) and (c): smooth g is étale-locally X' ⊇ V → 𝔸^r_X [`Stacks`; tag unverified], which gives e' with the exact tie algebraically, in the style of `affine-chart-analytic`. This gives `hcharts` and hZ. FC6 is FC2 composed with FC5.

## What Mathlib has

`TopCat.Presheaf.section_ext`; `ContDiffAt.toOpenPartialHomeomorph`, `ContDiffAt.to_localInverse` (`Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean`, any `n : WithTop ℕ∞` with n ≠ 0, so ω); `ImplicitFunctionData`, `implicitFunction` (`Analysis/Calculus/ImplicitContDiff.lean`); `smooth_isStableUnderBaseChange` (`AlgebraicGeometry/Morphisms/Smooth.lean`); `StructureGroupoid.mem_maximalAtlas_of_eqOnSource`. One-variable `analyticAt_localInverse` alone does not cover FC5(c).

Upstream: `cycleComponentSupportedInjectiveClass_unique`, `cycleComponentSheafClass_eq_forgetSupport` (`Other`), `supportRelativeCohomologyGerm_restrict`, `supportRelativeCohomologyGerm_eq_zero_of_not_mem`, `underlying_map`, `complexPoint_t2Space`, `openParacompactSpace`, `chartNormalProjectionCoclass_apply_normalClass`. This repository: `germ_transport_supportedClass_eq_chartNormalProjectionCoclass`, `restrict_smoothSupportAmbientOpen_injective`, `supportRelativeCohomologyToSheaf_injective_of_le` (`HodgeLadder.Normalization`), `transport_supportedPullback`, `forgetSupport_supportedPullback`, `restrict_pullback_eq_chartNormalProjectionCoclass`, `prodChart_mem_maximalAtlas`, `projectiveChart_mem_maximalAtlas`, `p1p1StdChart_apply_zero`/`_one`, `lineAdaptedChart_*`, `fstSplit`.

## What is missing

FC1 and FC2 in a general module. FC2 uses the `dim` wrapper `transport_supportedClass_eq_chartNormalProjectionCoclass_source_of_dim`, which lives in `HodgeLadder.Tests.P1p1FstPullback`; restate it in the general module, because a general module should not import a test module. Also missing: the second chart pair and the pr₂ chart family (FC3); all of FC5. Upstream has holomorphy of `Point.map g` chartwise: `analyticAt_localChart_symm_map` (`Lemmas/AlgebraicGeometry/ComplexPoint/AnalyticMap.lean`), already used in `HodgeLadder.Normalization.ProductChart`. Missing: surjectivity of its differential for smooth g, and an exported holomorphic adapted chart at every point of Z ∩ U (FC5(d)).

## Sub-rungs

| id | statement | depends on | size | ready |
|---|---|---|---|---|
| `fibre-class-pullback-charts` | FC1 `eq_supportedInjectiveClass_of_charts`, `TiedChartPair`, FC2 both forms, the restated `_of_dim` wrapper | `cycle-class-germ`, `cycle-class-germ-no-reg`, `supported-pullback-transport`, `local-class-pullback-submersion`, `supported-class-pullback` | 120 to 160 lines with docstrings and the restated wrapper (the scratch body alone is about 110) | now |
| `fibre-class-pullback-p1p1` | FC3 chart families, `tiedChartPair_prodFst`/`_prodSnd`, FC4a, FC4b, `p1p1FibreFst_class_ne_zero`, `p1p1FibreSnd_class_ne_zero` | the row above, `local-class-pullback-submersion-p1p1`, `p1p1-fibres-transversal`, `p1p1-point-class-nonzero`, `projective-line-point`, `affine-chart-analytic-p2`, `complex-points-prod`, `cup-product` | about 170 lines (composes in scratch) | after the row above |
| `holomorphic-adapted-chart` | FC5(d): a holomorphic chart of X adapted to Z at every point of Z(ℂ) ∖ Z_sing(ℂ), in the format of `cycle-class-germ`, in a new leaf module | `cycle-class-germ` | part of FC5's 600 lines or more | now |
| `smooth-tied-charts` | FC5 (a) to (c): `[Smooth g.left]`, `hpre` ⇒ hZ and `hcharts` | `fibre-class-pullback-charts`, `holomorphic-adapted-chart`, `cycle-class-germ`; Mathlib inverse function theorem | FC5 is 600 lines or more across (a) to (d); split into (a), (b), (c) when it is attempted | open, long pole |
| `fibre-class-pullback` | FC6 | `fibre-class-pullback-charts`, `smooth-tied-charts` | about 20 lines once FC5 exists | after both |

`complex-points-prod` is dropped from `smooth-tied-charts`: a general smooth g does not use it. `fibre-class-sign-control` is not posted (red team finding 9): it guards an antiholomorphic tie, which cannot arise for a morphism g, and its content is the dual of `relativeHomologyMap_realMatrix_standardLocalClass` at diag(1, −1), already checked in `real-affine-orientation`. If it is posted later, it belongs under `local-class-pullback-submersion` as a test.

## Signs and normalization

Expected sign +1, with no scalar. These are the places where a sign could enter:

| Place | What fixes it | Row in `docs/conventions.md` |
|---|---|---|
| [Z] and [Z'] | upstream's local class pairs to 1 with the oriented normal generator (real order Re z₀, Im z₀, …); this enters only through `cycle-class-germ` on both sides | Fundamental-class normalization; Complex orientation of ℂ^p |
| supported pullback against the transport | `transport_supportedPullback`, exact | Pullback of cohomology and of cohomology with supports; Pair spellings |
| normal-bundle orientation | `hn` makes g the identity on the normal block ℂ^p in the charts, so it preserves the complex orientation; the coclass pullback is a pair-map equality | Pullback of local classes along a chart projection |
| tangent splits L, L' (`fstSplit`, `sndSplit`) | these appear only in `he`, and the coclass reads only `(e ·).2` | Holomorphic adapted chart; Tied chart pair |
| FC1 | moves only equalities through injective maps | Local purity on an open |

How a test catches −1. FC4a equates nonzero classes in a ℚ-vector space ([{∞} × ℙ¹] ≠ 0 by step 4). A sign −1 would give a = −a, so a = 0, which contradicts that step. Locally, `chartNormalProjectionCoclass_apply_normalClass` evaluates both sides to 1 on the normal class at (∞, ∞). Normal coordinate n ↦ −n is holomorphic and preserves orientation (real determinant +1). Conjugation reverses orientation, and `he'` excludes it; for a morphism g it cannot arise, since (e ∘ g).2 is holomorphic (`analyticAt_localChart_symm_map`). The pair-map route would return −1 for an antiholomorphic tie (`relativeHomologyMap_realMatrix_standardLocalClass`, det diag(1, −1) = −1, checked in `real-affine-orientation`); no separate rung is posted for it. FC4 also compares equal codimensions on ambient spaces of dimensions 1 and 2, so it checks against an ambient-dimension-dependent sign, which the ℙ² tests cannot (red team finding 8; row "Tied chart pair").

## Sources

`Fulton1998` (flat pullback of cycles and the cycle map, ch. 19, numbering unverified); `Iversen1986`, `MilnorStasheff1974` (Thom class naturality, sections unverified); `Bredon1997` (sections of the local cohomology sheaf, sections unverified); `Stacks` (descent of regularity, smooth base change of reducedness; tags unverified). Holomorphy of `Point.map g` in upstream's charts: `analyticAt_localChart_symm_map` (upstream, at the pin; red team finding 10).
