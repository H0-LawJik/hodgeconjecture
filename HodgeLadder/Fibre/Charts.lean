module

public import HodgeLadder.Supported.PullbackTransport
public import HodgeLadder.Normalization.GermNoReg

/-!
# Cycle classes pull back along a morphism with tied adapted charts

Rung `fibre-class-pullback-charts` (sketch `docs/sketches/fibre-class-pullback.md`, FC1 and FC2;
red team `docs/sketches/fibre-class-pullback.redteam.md`). Let `g : X' ⟶ X` be a morphism over
`Spec ℂ` of smooth integral projective varieties, `Z ⊆ X` integral of codimension `p` with generic
point `x`, and `Z' ⊆ X'` integral of codimension `p` with generic point `x'`, with
`g⁻¹ Z(ℂ) ⊆ Z'(ℂ)`. Suppose that near every point `y` of `Z'(ℂ) ∖ Z'_sing(ℂ)` there are
holomorphic charts `e` of `X` adapted to `Z` and `e'` of `X'` adapted to `Z'`, normal block `ℂ^p`
second in both, with `g` mapping `e'.source` into `e.source` and the normal coordinates tied,
`(e (g z)).2 = (e' z).2` (`TiedChartPair`, row "Tied chart pair" of `docs/conventions.md`). Then
`g^*[Z] = [Z']` in `H^{2p}(X'(ℂ); ℚ)`, and the same holds for the supported classes. Exact, with
sign `+` and no scalar.

Proof. FC1 (`eq_supportedInjectiveClass_of_charts`) characterizes the supported cycle class: a
supported class whose transport, restricted to the source of a holomorphic adapted chart near
every point of `Z ∖ Z_sing`, is upstream's `chartNormalProjectionCoclass` of the chart, equals
`[Z]_sup`. Off `Z` both germs vanish (`supportRelativeCohomologyGerm_eq_zero_of_not_mem`); on `Z`
the hypothesis and `germ_transport_supportedClass_eq_chartNormalProjectionCoclass` give equal
germs, and the equality moves back through injective maps only. FC2 applies FC1 on `X'` to
`g^*[Z]_sup`: `transport_supportedPullback` rewrites its transport as the pair-map pullback of the
transport of `[Z]_sup`, and `restrict_pullback_eq_chartNormalProjectionCoclass` turns the tie into
an equality of pair maps (`pullbackPairMap_comp_chartNormalProjectionPair`), so the coclass of `e`
pulls back to the coclass of `e'`. The sign `+` comes from that pair-map equality.

`cycle-class-germ` states its holomorphy hypothesis over `Fin (dim X.left) → ℂ`; the wrapper
`transport_supportedClass_eq_chartNormalProjectionCoclass_source_of_dim` restates it over
`Fin d → ℂ` for any `d` with `SmoothOfRelativeDimension d X.hom` (upstream's
`SmoothOfRelativeDimension.dim_eq`). The same wrapper is in the test module
`HodgeLadder.Tests.P1p1FstPullback`; it is restated here so that this general module imports no
test module.

## Main definitions

* `HodgeLadder.Fibre.TiedChartPair`: the chart-pair hypothesis at a point `y` of `X'(ℂ)`, a `Prop`
  over existing objects (decision 0003).

## Main results

* `HodgeLadder.Fibre.transport_supportedClass_eq_chartNormalProjectionCoclass_source_of_dim`:
  `cycle-class-germ` (source form) with the holomorphy hypothesis over `Fin d → ℂ`.
* `HodgeLadder.Fibre.eq_supportedInjectiveClass_of_charts`: FC1, the chart characterization of
  `[Z]_sup`.
* `HodgeLadder.Fibre.supportedPullback_cycleClass_of_charts`: FC2, supported form,
  `g^*[Z]_sup = [Z']_sup`.
* `HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_charts`: FC2, absolute form,
  `pullbackCoh g (2 * p) [Z] = [Z']`.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  AlgebraicTopology.Singular HodgeLadder.Cup HodgeLadder.Supported HodgeLadder.LocalClassPullback
open scoped Manifold ContDiff

namespace HodgeLadder.Fibre

/-- `cycle-class-germ` (source form,
`transport_supportedClass_eq_chartNormalProjectionCoclass_source`) with the holomorphy hypothesis
`he` stated over `Fin d → ℂ` for any `d` certifying smoothness of relative dimension, in place of
`Fin (dim X.left) → ℂ`: the restriction to `e.source` of the transport of `[Z]_sup` is the chart
coclass of `e`. Exact, no sign; `d = dim X.left` by upstream's `SmoothOfRelativeDimension.dim_eq`.
Restated from `HodgeLadder.Tests.P1p1FstPullback` so that this module imports no test module. -/
theorem transport_supportedClass_eq_chartNormalProjectionCoclass_source_of_dim
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    {d : ℕ} [SmoothOfRelativeDimension d X.hom] (x : X.left) {p : ℕ}
    (hx : Order.coheight x = p) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : OpenPartialHomeomorph (ComplexPoint X) (E × (Fin p → ℂ)))
    (L : (E × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ))
    (he : e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X))
    (hS : ∀ z ∈ e.source,
      z ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ↔ (e z).2 = 0) :
    relativeCohomologyMap ℚ (2 * p)
        (neighborhoodSupportInclusionPairMap
          (W := e.source)
          (V := ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X))) (fun _ _ => trivial)
          (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)))
        (complexSupportInjectiveSectionCohomologyEquiv X (cycleComponentAnalyticClosedSupport X x)
          ⊤ (2 * p)
          (rationalSupportAddEquivSupportedInjectiveHomology X
            (cycleComponentAnalyticClosedSupport X x) (2 * p)
            (cycleComponentSupportedInjectiveClass X x hx))) =
      chartNormalProjectionCoclass E p e
        (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) hS e.source
          subset_rfl := by
  obtain rfl := SmoothOfRelativeDimension.dim_eq (f := X.hom) d
  exact HodgeLadder.Normalization.transport_supportedClass_eq_chartNormalProjectionCoclass_source
    X x hx e L he hS

/-- FC1, the chart characterization of the supported cycle class. Let `α` be a class in
`H^{2p}_Z(X; ℚ)`, `Z` the support of `closure {x}`. Suppose that at every point `y` of
`Z ∖ Z_sing` some holomorphic chart `e ∋ y` of `X` adapted to `Z` (normal block `ℂ^p` second,
followed by a `ℂ`-linear `L` in the maximal analytic atlas) has the restriction to `e.source` of
the transport of `α` equal to `chartNormalProjectionCoclass` of `e`. Then `α` is upstream's
supported cycle class `[Z]_sup`. Exact: only equalities move through injective maps. -/
theorem eq_supportedInjectiveClass_of_charts (X : Over (Spec ↧ℂ)) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    (x : X.left) {p : ℕ} (hx : Order.coheight x = p)
    (α : H_[cycleComponentAnalyticClosedSupport X x]^(2 * p)(X; ℚ))
    (hα : ∀ y ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)),
      y ∈ cycleComponentSmoothSupportAmbientOpen X x →
      ∃ (m : ℕ) (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin m → ℂ) × (Fin p → ℂ)))
        (L : ((Fin m → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ))
        (_ : e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
          IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X))
        (hS : ∀ z ∈ e.source,
          z ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ↔ (e z).2 = 0),
        y ∈ e.source ∧
        relativeCohomologyMap ℚ (2 * p)
            (neighborhoodSupportInclusionPairMap (W := e.source)
              (V := ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X))) (fun _ _ => trivial)
              (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)))
            (complexSupportInjectiveSectionCohomologyEquiv X
              (cycleComponentAnalyticClosedSupport X x) ⊤ (2 * p)
              (rationalSupportAddEquivSupportedInjectiveHomology X
                (cycleComponentAnalyticClosedSupport X x) (2 * p) α)) =
          chartNormalProjectionCoclass (Fin m → ℂ) p e
            (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) hS e.source
            subset_rfl) :
    α = cycleComponentSupportedInjectiveClass X x hx := by
  obtain rfl := SmoothOfRelativeDimension.dim_eq (f := X.hom) d
  let Y := TopCat.of (ComplexPoint X)
  let Z : Set (ComplexPoint X) := cycleComponentAnalyticClosedSupport X x
  let U := cycleComponentSmoothSupportAmbientOpen X x
  apply (rationalSupportAddEquivSupportedInjectiveHomology X
    (cycleComponentAnalyticClosedSupport X x) (2 * p)).injective
  apply (complexSupportInjectiveSectionCohomologyEquiv X
    (cycleComponentAnalyticClosedSupport X x) ⊤ (2 * p)).injective
  apply HodgeLadder.Normalization.restrict_smoothSupportAmbientOpen_injective X x hx ⊤
  apply HodgeLadder.Normalization.supportRelativeCohomologyToSheaf_injective_of_le X x hx
    (⊤ ⊓ U) inf_le_right
  apply TopCat.Presheaf.section_ext
  intro y hy
  have h1 := supportRelativeCohomologyGerm_restrict Y Z (2 * p) (U := ⊤ ⊓ U) (V := ⊤)
    inf_le_left y hy
  by_cases hyZ : y ∈ Z
  · obtain ⟨m, e, L, he, hS, hye, hres⟩ := hα y hyZ hy.2
    let Vs : Opens (ComplexPoint X) := ⟨e.source, e.open_source⟩
    have h2 := supportRelativeCohomologyGerm_restrict Y Z (2 * p) (U := Vs) (V := ⊤) le_top y hye
    have h3 :=
      HodgeLadder.Normalization.germ_transport_supportedClass_eq_chartNormalProjectionCoclass
        X x hx e L he hS y hye hy.2
    refine (h1 _).trans (Eq.trans ?_ (h1 _).symm)
    refine ((h2 _).symm.trans ?_).trans h3.symm
    exact congrArg _ hres
  · refine (h1 _).trans (Eq.trans ?_ (h1 _).symm)
    exact (supportRelativeCohomologyGerm_eq_zero_of_not_mem Y Z (2 * p)
        (cycleComponentAnalyticClosedSupport X x).isClosed ⊤ y trivial hyZ _).trans
      (supportRelativeCohomologyGerm_eq_zero_of_not_mem Y Z (2 * p)
        (cycleComponentAnalyticClosedSupport X x).isClosed ⊤ y trivial hyZ _).symm

/-- The chart-pair hypothesis at `y : X'(ℂ)` for `g : X' ⟶ X`, `Z ⊆ X(ℂ)`, `Z' ⊆ X'(ℂ)`:
holomorphic charts `e` of `X` adapted to `Z` and `e'` of `X'` adapted to `Z'`, both with values in
`ℂ^m × ℂ^p` (normal block `ℂ^p` second, the same `p`), each followed by some `ℂ`-linear
equivalence onto `ℂ^d`, resp. `ℂ^{d'}`, in the maximal analytic atlas; `y ∈ e'.source`; `g` maps
`e'.source` into `e.source`; and the normal coordinates are tied, `(e (g z)).2 = (e' z).2` on
`e'.source`, equal as functions (no conjugation, no reordering, no scalar). Row "Tied chart pair"
of `docs/conventions.md`. A `Prop` over existing objects (decision 0003). -/
def TiedChartPair {X X' : Over (Spec ↧ℂ)} (g : X' ⟶ X) (d d' p : ℕ)
    [ChartedSpace (Fin d → ℂ) (ComplexPoint X)] [ChartedSpace (Fin d' → ℂ) (ComplexPoint X')]
    (Z : Set (ComplexPoint X)) (Z' : Set (ComplexPoint X')) (y : ComplexPoint X') : Prop :=
  ∃ (m m' : ℕ) (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin m → ℂ) × (Fin p → ℂ)))
    (e' : OpenPartialHomeomorph (ComplexPoint X') ((Fin m' → ℂ) × (Fin p → ℂ))),
    (∃ L : ((Fin m → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ),
      e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)) ∧
    (∃ L' : ((Fin m' → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d' → ℂ),
      e'.trans L'.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin d' → ℂ) ω (ComplexPoint X')) ∧
    (∀ z ∈ e.source, z ∈ Z ↔ (e z).2 = 0) ∧
    (∀ z ∈ e'.source, z ∈ Z' ↔ (e' z).2 = 0) ∧
    y ∈ e'.source ∧ Set.MapsTo (Point.map g) e'.source e.source ∧
    ∀ z ∈ e'.source, (e (Point.map g z)).2 = (e' z).2

section Charts

variable {X X' : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]
  {d d' : ℕ} [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension d' X'.hom]

/-- FC2, supported form. Let `g : X' ⟶ X`, `Z = closure {x}` and `Z' = closure {x'}` of the same
codimension `p`, with `g⁻¹ Z(ℂ) ⊆ Z'(ℂ)` (`hZ`), and suppose a tied chart pair exists at every
point of `Z'(ℂ) ∖ Z'_sing(ℂ)` (`hcharts`). Then the supported pullback of `[Z]_sup` is
`[Z']_sup` in `H^{2p}_{Z'}(X'; ℚ)`. Exact, sign `+`, no scalar: the tie makes the coclass pullback
an equality of pair maps. -/
theorem supportedPullback_cycleClass_of_charts (g : X' ⟶ X) (x : X.left) (x' : X'.left) {p : ℕ}
    (hx : Order.coheight x = p) (hx' : Order.coheight x' = p)
    (hZ : ⇑(Point.continuousMap g) ⁻¹'
        (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ⊆
      cycleComponentAnalyticClosedSupport X' x')
    (hcharts : ∀ y ∈ (cycleComponentAnalyticClosedSupport X' x' : Set (ComplexPoint X')),
      y ∈ cycleComponentSmoothSupportAmbientOpen X' x' →
      TiedChartPair g d d' p (cycleComponentAnalyticClosedSupport X x)
        (cycleComponentAnalyticClosedSupport X' x') y) :
    supportedPullback g (cycleComponentAnalyticClosedSupport X x)
        (cycleComponentAnalyticClosedSupport X' x') hZ (2 * p)
        (cycleComponentSupportedInjectiveClass X x hx) =
      cycleComponentSupportedInjectiveClass X' x' hx' := by
  let _ : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := openParacompactSpace X
  let _ : ∀ U : Opens (ComplexPoint X'), ParacompactSpace U := openParacompactSpace X'
  apply eq_supportedInjectiveClass_of_charts X' (d := d') x' hx'
  intro y hy hyU
  obtain ⟨m, m', e, e', ⟨L, he⟩, ⟨L', he'⟩, hS, hS', hye, hmaps, hn⟩ := hcharts y hy hyU
  refine ⟨m', e', L', he', hS', hye, ?_⟩
  rw [transport_supportedPullback g _ _ hZ (2 * p)]
  exact restrict_pullback_eq_chartNormalProjectionCoclass (Point.map g) (Point.continuous_map _)
    e _ hS e' _ hS' (V := ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X)))
    (V' := ((⊤ : Opens (ComplexPoint X')) : Set (ComplexPoint X'))) (fun _ _ => trivial)
    (fun _ _ h => hZ h) e.source subset_rfl
    (fun _ _ => trivial) e'.source subset_rfl (fun _ _ => trivial) hmaps hn _
    (transport_supportedClass_eq_chartNormalProjectionCoclass_source_of_dim X x hx e L he hS)

/-- FC2, absolute form: `pullbackCoh g (2 * p) [Z] = [Z']` in `H^{2p}(X'(ℂ); ℚ)`, under the
hypotheses of `supportedPullback_cycleClass_of_charts` (`hZ`: `g⁻¹ Z(ℂ) ⊆ Z'(ℂ)`; `hcharts`: a
tied chart pair at every point of `Z'(ℂ) ∖ Z'_sing(ℂ)`). Exact, sign `+`, no scalar. -/
theorem pullbackCoh_cycleComponentSheafClass_of_charts (g : X' ⟶ X) (x : X.left) (x' : X'.left)
    {p : ℕ} (hx : Order.coheight x = p) (hx' : Order.coheight x' = p)
    (hZ : ⇑(Point.continuousMap g) ⁻¹'
        (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ⊆
      cycleComponentAnalyticClosedSupport X' x')
    (hcharts : ∀ y ∈ (cycleComponentAnalyticClosedSupport X' x' : Set (ComplexPoint X')),
      y ∈ cycleComponentSmoothSupportAmbientOpen X' x' →
      TiedChartPair g d d' p (cycleComponentAnalyticClosedSupport X x)
        (cycleComponentAnalyticClosedSupport X' x') y) :
    pullbackCoh g (2 * p) (cycleComponentSheafClass X x hx) =
      cycleComponentSheafClass X' x' hx' := by
  rw [cycleComponentSheafClass_eq_forgetSupport, cycleComponentSheafClass_eq_forgetSupport,
    ← forgetSupport_supportedPullback g _ _ hZ,
    supportedPullback_cycleClass_of_charts g x x' hx hx' hZ hcharts]

end Charts

end HodgeLadder.Fibre
