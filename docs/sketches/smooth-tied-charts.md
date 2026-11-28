# Sketch: `smooth-tied-charts`

Date 2026-11-28, issue #324, `main` at `7ab00cb`, upstream pin `2ead713`. Kind `foundation`. This is a plan, and nothing in it is checked. Every statement below elaborates at the pin with its proof left open (`sorry`) in a scratch file (`SmoothTiedCharts.lean`, 15 open declarations, about 7 s), and two `example`s at ℙ¹ × ℙ¹ elaborate against them (`SmoothTiedChartsTest.lean`). ST0 closes in scratch in four lines. FC5 of `docs/sketches/fibre-class-pullback.md`; red team findings 10 to 12 there. Red team of this sketch: `docs/sketches/smooth-tied-charts.redteam.md`, pass with changes; its changes 1 to 10 are applied below (2026-11-28).

## Statement

**Plain words.** Let g : X′ ⟶ X be a smooth morphism of smooth integral projective varieties over ℂ, Z = closure {x} of codimension p, and suppose g⁻¹(closure {x}) = closure {x′} on scheme points (`hpre`). Then g⁻¹ Z(ℂ) ⊆ Z′(ℂ), and at every point y of Z′(ℂ) ∖ Z′_sing(ℂ) there is a tied chart pair (`HodgeLadder.Fibre.TiedChartPair`): holomorphic charts e of X adapted to Z and e′ of X′ adapted to Z′, normal block ℂ^p second in both, g(e′.source) ⊆ e.source, (e (g z)).2 = (e′ z).2. With FC2 (`pullbackCoh_cycleComponentSheafClass_of_charts`) this gives FC6.

**Proposed Lean** (namespace `HodgeLadder.Fibre`, file `HodgeLadder/Fibre/SmoothCharts.lean`; X, X′ with `[IsIntegral _] [Smooth _.hom] [IsProjective _.hom]`):

```lean
theorem smooth_tiedCharts (g : X' ⟶ X) [Smooth g.left] {d d' : ℕ}
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension d' X'.hom]
    (x : X.left) (x' : X'.left) {p : ℕ} (hx : Order.coheight x = p)
    (hpre : ⇑g.left ⁻¹' closure {x} = closure {x'}) :
    (⇑(Point.continuousMap g) ⁻¹' (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ⊆
      cycleComponentAnalyticClosedSupport X' x') ∧
    ∀ y ∈ (cycleComponentAnalyticClosedSupport X' x' : Set (ComplexPoint X')),
      y ∈ cycleComponentSmoothSupportAmbientOpen X' x' →
      TiedChartPair g d d' p (cycleComponentAnalyticClosedSupport X x)
        (cycleComponentAnalyticClosedSupport X' x') y
```

Definitions against the literature. Mathlib's `Smooth` is "locally standard smooth" and `Scheme.Hom.smoothLocus` is the set where the stalk map is formally smooth; for morphisms locally of finite presentation these are the literature's smoothness and smooth-at-a-point [`Stacks`, tags unverified]. Upstream's Z_sing is `singularLocusClosed (cycleComponentι X.left x ≫ X.hom)`, the non-smooth locus of the reduced closed subscheme on closure {x}, as in the literature.

## Why the ladder needs it

It is the only open input of `fibre-class-pullback` (FC6 is FC2 composed with this rung, about 20 lines). Projections and isomorphisms have a cheaper route (track P below) that does not pass through this rung. No posted rung depends on track P: `cup-positive-degree-test` reaches pr₁^*[∞] and pr₂^*[∞] through `fibre-class-pullback-p1p1` by explicit chart families; track P gives that rung a second route and gives `weil-space` option O2 (the factor swap) its input.

## Proof idea

1. **hZ.** `hpre` read on complex points is g⁻¹ Z(ℂ) = Z′(ℂ), because `(Point.map g z).underlying = g.left z.underlying` (upstream `underlying_map`, `rfl`). Closed in scratch (ST0).
2. **Constant relative dimension.** X′ integral and g smooth give `SmoothOfRelativeDimension (d′ − d) g.left`: locally g is standard smooth of some relative dimension n, the composite X′ → Spec ℂ is then standard smooth of relative dimension n + d, and upstream's uniqueness `isStandardSmoothOfRelativeDimension_eq` forces n + d = d′ (G0).
3. **Submersion normal form, algebraically.** Near y, g is étale over 𝔸^r_X: Mathlib's `RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial` gives A[t₁..t_r] → B étale on affine opens [`Stacks` 054L, unverified]. Composing with upstream étale coordinates ℂ[u₁..u_d] → A of X at g y (`LocalEtaleCoordinates`) gives étale coordinates (t, g^*u) of X′ at y (G2). No inverse function theorem is needed here: upstream's `ambientProjectionChart` already inverts étale coordinates analytically.
4. **Charts from any étale coordinates.** The chart of any `D : LocalEtaleCoordinates X d x` lies in the ω-maximal atlas: its coordinates are evaluations of regular functions (`ambientAnalyticCoordinates_apply_eq_evaluate`), analytic in every chart (`analyticAt_evaluate_symm_of_mem_maximalAtlas`), and its inverse reads upstream charts analytically (`analyticAt_ambientProjectionChart_symm_evaluate`); the pattern of `affineChart_mem_maximalAtlas` (G1). Steps 3 and 4 give charts φ′ of X′ and φ of X with (φ′ z).2 = φ (g z) (G3).
5. **An adapted chart of X at g y, with no reference to Z_sing.** Take e₀ adapted to Z′ at y (`exists_holomorphicAdaptedChart` on X′). In φ′ coordinates Z′ = {(t, u) : φ⁻¹u ∈ Z}, so n(t, u) = (e₀ ∘ φ′⁻¹)(t, u).2 vanishes on (t, u₀) for all t near t₀; hence ∂_t n = 0 at (t₀, u₀), and ∂_u n is surjective there. The slice u ↦ n(t₀, u) completed by the holomorphic implicit function theorem gives e adapted to Z at g y (G4′). This replaces FC5(b) for general g; FC5(b) itself (g maps Z′_reg into Z_reg, descent of smoothness along a smooth morphism [`Stacks`, tag unverified]) is not needed.
6. **The tie.** e′ := ((t, (e ∘ g).1), (e ∘ g).2) on φ′.source ∩ g⁻¹ e.source. Then e′ followed by a linear L′ equals φ′ followed by id × (φ⁻¹ ≫ e ≫ L) up to a linear reordering, in the atlas by `contDiffGroupoid_prod`; Z′ = g⁻¹Z gives the adaptedness of e′; (e′ z).2 = (e (g z)).2 holds by definition (G5).

**Track P (projections and isomorphisms).** For g = pr₁ : X ⨯ Y ⟶ X step 3 is free: the product chart `prodChart X Y (e.trans L) (localChart Y e (pr₂ y))` is in the atlas (`prodChart_mem_maximalAtlas`), so e′ = e × chart, reassociated, is tied to e. Step 5 is replaced by FC5(b) through a retract: z ↦ (z, pr₂ y) is a section of Z′ → Z through y, so 𝒪_{Z, pr₁ y} is a ℂ-algebra retract of 𝒪_{Z′, y}, and formal smoothness passes to retracts (lifting property). For an isomorphism φ, e′ = e ∘ φ and the inverse is the section. pr₂ follows from pr₁, the braiding and `pullbackCoh_comp`.

## What Mathlib has

Checked by `grep` at the pin. `RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial`, `Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial`, `RingHom.isStandardSmoothOfRelativeDimension_isStableUnderBaseChange`, `RingHom.Etale.isStableUnderBaseChange` (`RingTheory/RingHom/{StandardSmooth,Etale}.lean`); `Smooth.exists_isStandardSmooth`, `SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension`, `smoothOfRelativeDimension_comp`, `Scheme.Hom.smoothLocus`, `Scheme.Hom.mem_smoothLocus`, `Scheme.Hom.preimage_smoothLocus_eq` (`AlgebraicGeometry/Morphisms/Smooth.lean`); `IsClosedImmersion.lift`, `Scheme.Hom.support_ker`, `Scheme.IdealSheafData.vanishingIdeal_support`; `contDiffGroupoid_prod`, `StructureGroupoid.mem_maximalAtlas_of_eqOnSource`, `OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn`; inverse and implicit function theorems `ContDiffAt.toOpenPartialHomeomorph`, `ContDiffAt.to_localInverse` (any `n ≠ 0`, so ω), `HasStrictFDerivAt.implicitToOpenPartialHomeomorph`, `ContDiffAt.contDiffAt_implicitFunction` (`n : ℕ∞ω`); `Algebra.H1Cotangent.exact_liftBaseChange_map_of_flat` (Jacobi–Zariski, `@[stacks 00S2]`).

Upstream: `LocalEtaleCoordinates`, `ambientProjectionChart`, `ambientAnalyticCoordinates_apply_eq_evaluate`, `analyticAt_ambientProjectionChart_symm_evaluate`, `analyticAt_localChart_symm_map` (an input of ST6: transport of an adapted chart along φ and φ⁻¹), `Smooth.exists_smoothOfRelativeDimension` (only for maps to Spec ℂ), `SmoothOfRelativeDimension.dim_eq`, `isStandardSmoothOfRelativeDimension_eq`, `OpenPartialHomeomorph.biAnalyticRestrict`, `HasStrictFDerivAt.normalChart` (the injective-derivative analogue of step 5). Here: `exists_holomorphicAdaptedChart`, `prodChart_mem_maximalAtlas`, `analyticAt_chart_map_localChart_symm`, `analyticAt_evaluate_symm_of_mem_maximalAtlas`, `pointProdHomeomorph`, `finAppendEquiv`, `TiedChartPair`, `pullbackCoh_comp`.

## What is missing

All sub-rungs below. Absent from Mathlib at the pin: an analytic implicit-chart lemma whose inverse is analytic on its whole target (the ContDiff theorems give the inverse at one point; upstream's `biAnalyticRestrict` trick closes that gap for G4′); descent of smoothness at a point along a smooth or étale morphism (needs `H₂` of the cotangent complex, or flat descent of regularity [Matsumura, Thm. 23.7; not in `docs/references.md`, unverified]); retract stability of formal smoothness as a named lemma (absent by `grep`; short from the definition).

## Sub-rungs

Ids unused in `ledger/ladder.json`. Sizes include docstrings. "Ready" means every input is at the pin or checked here.

| Id | Statement (scratch name) | Depends on | Size | Ready |
|---|---|---|---|---|
| `fibre-preimage-support` (ST0) | `preimage_cycleComponentAnalyticClosedSupport`: `hpre` ⇒ g⁻¹ Z(ℂ) = Z′(ℂ) | none | 15 | now (closed in scratch) |
| `cycle-component-lift` (ST1) | `exists_lift_cycleComponentι`: W reduced, range f ⊆ closure {t} ⇒ ∃ l, l ≫ ι_t = f; corollary `exists_cycleComponent_lift` | none | 60–100 | now |
| `smooth-locus-retract` (ST2) | `mem_smoothLocus_of_retract`: σ ≫ q = 𝟙, σ a ∈ (q ≫ f).smoothLocus ⇒ a ∈ f.smoothLocus | none | 60–120 | now |
| `prod-fibre-point-preimage` (red team change 2) | `preimage_fst_closure_underlying`, `preimage_snd_closure_underlying`: for a closed complex point a, the scheme-level preimage of closure {a} under pr₁ (pr₂) is the closure of the image of the generic point of the other factor under the section through a; tests `HodgeLadder.Tests.preimage_fst_closure_infty`, `preimage_snd_closure_infty` | `complex-points-prod`, `p1p1-fibres-transversal`, `projective-line-point` | 60–120 | now |
| `prod-fst-smooth-locus` (ST3) | `map_fst_mem_smoothSupportAmbientOpen` (FC5(b) for pr₁) | ST0, ST1, ST2, `complex-points-prod` | 120–180 | after ST1, ST2 |
| `prod-fst-tied-charts` (ST4) | `tiedChartPair_prodFst` at every y ∈ Z′ ∩ U′ | ST0, ST3, `holomorphic-adapted-chart`, `complex-points-prod`, `fibre-class-pullback-charts` | 100–150 | after ST3 |
| `fibre-class-pullback-prod` (ST5) | `pullbackCoh_cycleComponentSheafClass_prodFst`: pr₁^*[Z] = [Z′]; test `HodgeLadder.Tests.pullbackCoh_prodFst_infty_of_prod` (no hypothesis: `hpre` by `preimage_fst_closure_infty`, right side nonzero from `p1p1Fibres_cup_ne_zero`) | ST4, FC2, `prod-fibre-point-preimage`, `p1p1-point-class-nonzero` | 20–30 plus the test | after ST4 and `prod-fibre-point-preimage` |
| `fibre-class-pullback-iso` (ST6) | `pullbackCoh_cycleComponentSheafClass_of_iso` (φ : X′ ≅ X); `preimage_closure_singleton_of_iso (φ : X′ ≅ X) (x : X.left) : ⇑φ.hom.left ⁻¹' closure {x} = closure {φ.inv.left x}`; test `HodgeLadder.Tests.pullbackCoh_braiding_p1p1FibreFst` (no hypothesis) | ST0, ST1, ST2, `holomorphic-adapted-chart`, FC2, `p1p1-point-class-nonzero` | 150–250 | after ST1, ST2 |
| `fibre-class-pullback-prod-snd` (ST7) | `pullbackCoh_cycleComponentSheafClass_prodSnd`, with no binder `[IsIntegral (Y ⨯ X).left]` (derived in the proof from `[IsIntegral (X ⨯ Y).left]` by `isIntegral_of_isOpenImmersion`); test: the pr₂ instance on ℙ¹ × ℙ¹, pr₂^*[∞] = [ℙ¹ × {∞}] | ST5, ST6, `pullback-functorial`, `prod-fibre-point-preimage` | 40–80 | after ST5, ST6 |
| `smooth-relative-dimension` (G0) | `smoothOfRelativeDimension_sub`: d ≤ d′ ∧ `SmoothOfRelativeDimension (d′ − d) g.left`; no track P consumer | none | 100–180 | now |
| `etale-coordinates-chart` (G1) | `localEtaleChart_mem_maximalAtlas` for any `LocalEtaleCoordinates`; no track P consumer | `affine-chart-analytic`, `complex-points-prod` (both checked) | 120–200 | now |
| `smooth-etale-coordinates` (G2) | `exists_localEtaleCoordinates_extend`: D′ at y with coordinate `Fin.natAdd r i` = g^*(D coordinate i) | G0 | 350–600 (algebra, affine-open bookkeeping) | after G0 |
| `smooth-normal-form` (G3) | `exists_projectionNormalForm`: (φ′ z).2 = φ (g z) | G1, G2 | 120–200 | after G2 |
| `smooth-slice-adapted-chart` (G4′) | `exists_adaptedChart_of_slice` | G3, `holomorphic-adapted-chart` | 450–750 (new analysis; analytic implicit chart absent) | after G3 |
| `smooth-tied-charts` (G5) | `smooth_tiedCharts`, the rung | ST0, G0, G3, G4′, `fibre-class-pullback-charts` | 150–250 | after G4′ |

Track P totals 625–1045 lines (with `prod-fibre-point-preimage` and ST6 at 150–250, after the red team); track G (G0 to G5) 1290–2180, of which new analysis (G1, G3, G4′, G5) is 840–1400. The algebraic alternative to G4′ (`smooth-locus-descent`, `mem_smoothLocus_of_comp_of_smooth` in scratch) needs Mathlib material absent at the pin; size unknown, estimated over 800. Do not post it.

### First instance

pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, x = `infty`, x′ = `p1p1FibreFst`, with the scheme-level `hpre` that red team change 6 asks for. The scheme-level `hpre` comes from `prod-fibre-point-preimage`; the `example`s in scratch take it as a hypothesis until then. ST5 re-derives FC4a (`pullbackCoh_prodFst_infty`) and ST6 at `prod.braiding projectiveLine projectiveLine` gives σ^*[{∞} × ℙ¹] = [ℙ¹ × {∞}] (both `example`s elaborate in scratch). ST4 is tested against the scratch `tiedChartPair_prodFst` of `fibre-class-pullback`; G3 at pr₁ (r = d = 1) against `prodChart`. Weak spot: `prod-fst-smooth-locus` (ST3) is tested only at Z = {∞} ⊆ ℙ¹, where Z_sing = ∅ and the conclusion holds because the ambient open is everything. No integral Z with Z_sing ≠ ∅ is checked at the pin; the cheapest guard is the cuspidal cubic y²z = x³ in ℙ² with [0 : 0 : 1] ∉ `cycleComponentSmoothSupportAmbientOpen` (open rung `p2-cusp-singular-point` states that point; no ST3 test rung yet). The proof route uses no smoothness of Z.

### Signs

None expected, and none can enter through these rungs: each concludes `TiedChartPair`, a Prop with an exact tie (no scalar, no conjugation), and atlas membership excludes antiholomorphic charts. Reorderings occur only inside the tangent block, which `chartNormalProjectionCoclass` does not read. The sign + of FC6 is FC2's. A test catches a −1: FC4a equates nonzero classes (`p1p1FibreFst_class_ne_zero`, rung `fibre-class-pullback-p1p1`), so −a = a forces a = 0; for ST6, σ^*[F₁] = [F₂] with both nonzero.

### Kill criterion, consumers, recommendation

Consumers of `fibre-class-pullback` in the ledger: none depends on it directly. Its own non-vacuity test (red team change 6) is pr₁ on ℙ¹ × ℙ¹; `cup-positive-degree-test` and `fibre-class-pullback-p1p1` use pr₁, pr₂ in chart form; option O2 of `weil-space` (factor swap of ℙ¹ × ℙ¹) is an isomorphism; the T1 chain on E × E pulls back H¹ classes along projections and uses `[i] × [i]³`, an automorphism. No posted rung needs a general smooth g. Future users (isogenies of abelian varieties, projective bundles in M4) would.

Kill: stop track G and leave `smooth-tied-charts` and `fibre-class-pullback` open, with a ledger note giving the measured size, if `smooth-etale-coordinates` (G2) passes 700 lines, if `smooth-slice-adapted-chart` (G4′) passes 900 lines, or if G1, G3, G4′ and G5 together pass 1500 lines, counted as in the sizes column (Lean lines including docstrings, in the rung's own modules, at the prover's last commit). Recommendation: post track P (ST0 to ST7 and `prod-fibre-point-preimage`) now; post G0 and G1 as standalone foundations; post G2 to G5 when an étale or projective-bundle consumer is posted. An étale-only case (r = 0, where G4′ reduces to composing e₀ with a local inverse of g, about 100 lines) is the natural first step of track G.

## Sources

`Stacks` (smooth morphisms étale-locally over affine space, tag 054L unverified; smoothness at a point and formal smoothness of stalks, tags unverified; Jacobi–Zariski, tag 00S2 as cited by Mathlib); `Fulton1998` (flat pullback of cycles, numbering unverified); `Iversen1986`, `MilnorStasheff1974` (Thom classes pull back along transversal maps, sections unverified); `SGA1` Exp. XII (algebraic versus analytic smoothness, unverified). Matsumura, Commutative Ring Theory, Thm. 23.7: not in `docs/references.md`, unverified. The retract argument and the slice argument of step 5 are standard; no locator, unverified.
