module

public import HodgeLadder.Normalization.Germ

/-!
# Holomorphic charts adapted to a cycle at the smooth points of its support

Rung `holomorphic-adapted-chart` (FC5(d) of `docs/sketches/fibre-class-pullback.md`; red team
finding 11).

Let `x` be a point of coheight `p` of a smooth integral projective `X` over `ℂ`, with
`Z = cycleComponentAnalyticClosedSupport X x` and `U = cycleComponentSmoothSupportAmbientOpen X x`
(the complement of `Z_sing(ℂ)`). At every `y ∈ Z ∩ U` there is a chart
`e : X(ℂ) ⇀ ℂ^{d-p} × ℂ^p` (`d = dim X`) and a continuous `ℂ`-linear equivalence
`L : ℂ^{d-p} × ℂ^p ≃ ℂ^d` with `e` followed by `L` in Mathlib's maximal analytic atlas of `X(ℂ)`,
`Z ∩ e.source` the zero set of the normal coordinate `(e ·).2`, and `y ∈ e.source`. These are the
hypotheses `he`, `hS`, `hy` of `transport_supportedClass_eq_chartNormalProjectionCoclass`
(rung `cycle-class-germ`), in its spelling, with `E = ℂ^{d-p}`.

The chart is upstream's `closedImmersionHolomorphicFlatteningChart` of the smooth locus of `Z`
inside the open subscheme `X ∖ Z_sing`, extended to `X(ℂ)` along upstream's open embedding
`cycleComponentSmoothClosedLiftAmbientMap`. The same chart is built inside the proof of
`germ_smoothSupportSection_eq` (`HodgeLadder/Normalization/Germ.lean`, not edited: 20 downstream modules, below the frozen-hub share), where only
its analytic transitions at one point are used; this module duplicates the construction and proves
the full atlas condition. Route: the flattening chart is the local chart followed by the
bi-analytic restriction of upstream's normal coordinate change, restricted to an open set; the
bi-analytic restriction followed by `L` is in the analytic groupoid
(`biAnalyticRestrict_trans_mem_contDiffGroupoid`), so the chart followed by `L` is in the maximal
atlas of `(X ∖ Z_sing)(ℂ)`, and the chart step `lift_mem_maximalAtlas_smoothSupportAmbient` moves
it to `X(ℂ)`. The normal dimension `d - (d - p)` is cast to `p` by upstream's
`cycleComponentSmoothClosedLift_codimension`.

No sign enters: the statement is an existence statement of charts, and the chart is holomorphic
for upstream's complex structure (`docs/conventions.md`, row "Holomorphic adapted chart").

## Main results

* `HodgeLadder.Normalization.exists_holomorphicAdaptedChart`: the rung.
* `HodgeLadder.Normalization.exists_adaptedChart_of_smoothLocus`: the same at any tangent
  dimension `m` for which the smooth locus of `Z` has relative dimension `m`, normal dimension `q`.
* `HodgeLadder.Normalization.biAnalyticRestrict_trans_mem_contDiffGroupoid`: upstream's
  bi-analytic restriction of a partial homeomorphism, followed by a continuous linear
  equivalence, is in the analytic groupoid.
* `HodgeLadder.Normalization.exists_mem_source_not_mem_of_adapted`: degeneracy test; in positive
  codimension the source of an adapted chart meets the complement of `Z`.
* `HodgeLadder.Normalization.exists_mem_support_inter_smoothSupportAmbientOpen`: `Z ∩ U` has a
  point, for every component.
* `HodgeLadder.Normalization.exists_transport_supportedClass_eq_chartNormalProjectionCoclass`:
  non-vacuity of `cycle-class-germ` in every codimension: at every `y ∈ Z ∩ U` some holomorphic
  adapted chart meets its hypotheses, so its identity holds near `y`.
-/
@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicTopology.Singular Topology Filter
open scoped Manifold ContDiff

namespace HodgeLadder.Normalization

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

/-- Upstream's bi-analytic restriction of a partial homeomorphism `A : F ⇀ G` of complex Banach
spaces (the restriction to the points where `A` and `A⁻¹` are analytic), followed by a continuous
`ℂ`-linear equivalence `G ≃ F`, is in the analytic groupoid of `F`. -/
theorem biAnalyticRestrict_trans_mem_contDiffGroupoid {F G : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (A : OpenPartialHomeomorph F G) (L : G ≃L[ℂ] F) :
    A.biAnalyticRestrict.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
      contDiffGroupoid ω 𝓘(ℂ, F) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  constructor
  · have h : AnalyticOnNhd ℂ (L ∘ A) A.biAnalyticRestrict.source := by
      intro v hv
      have hv' := (OpenPartialHomeomorph.biAnalyticRestrict_mem_source_iff A v).mp hv
      exact (L.toContinuousLinearMap.analyticAt _).comp hv'.2.1
    have h2 := h.contDiffOn_of_completeSpace (n := ω)
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id]
    have hs : (A.biAnalyticRestrict.trans L.toHomeomorph.toOpenPartialHomeomorph).source =
        A.biAnalyticRestrict.source := by
      simp
    rw [hs]
    exact h2
  · have h : AnalyticOnNhd ℂ (A.biAnalyticRestrict.symm ∘ L.symm)
        (A.biAnalyticRestrict.trans L.toHomeomorph.toOpenPartialHomeomorph).target := by
      intro v hv
      have hv1 : L.symm v ∈ A.biAnalyticRestrict.target := by
        simpa using hv.2
      have hs : A.biAnalyticRestrict.symm (L.symm v) ∈ A.biAnalyticRestrict.source :=
        A.biAnalyticRestrict.map_target hv1
      have hs' := (OpenPartialHomeomorph.biAnalyticRestrict_mem_source_iff A _).mp hs
      have he : A (A.symm (L.symm v)) = L.symm v :=
        A.biAnalyticRestrict.right_inv hv1
      rw [OpenPartialHomeomorph.biAnalyticRestrict_symm_apply, he] at hs'
      exact hs'.2.2.comp (g := A.symm) (L.symm.toContinuousLinearMap.analyticAt _)
    have h2 := h.contDiffOn_of_completeSpace (n := ω)
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id]
    exact h2

/-- Degeneracy test (red team on `holomorphic-adapted-chart`, finding 6). For `p ≥ 1`, a chart
`e : M ⇀ E × ℂ^p` adapted to a set `S` (`S ∩ e.source` the zero set of `(e ·).2`) with a point
`y` in its source has a source point off `S`: the target is open around `e y`, so it contains
`e y + (0, t • 1)` for some small `t ≠ 0`. So an adapted chart in positive codimension is not
supported on `S`. -/
theorem exists_mem_source_not_mem_of_adapted {M : Type} [TopologicalSpace M] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℕ} (hp : 1 ≤ p)
    (e : OpenPartialHomeomorph M (E × (Fin p → ℂ))) (S : Set M)
    (hS : ∀ z ∈ e.source, z ∈ S ↔ (e z).2 = 0) (y : M) (hy : y ∈ e.source) :
    ∃ z ∈ e.source, z ∉ S := by
  by_cases h0 : (e y).2 = 0
  · set w : Fin p → ℂ := fun _ => 1
    have hw : w ≠ 0 := fun h => by
      have := congrFun h ⟨0, hp⟩
      simp [w] at this
    have hc : Continuous fun t : ℂ => e y + ((0 : E), t • w) := by fun_prop
    have hT : ∀ᶠ t in 𝓝 (0 : ℂ), e y + ((0 : E), t • w) ∈ e.target := by
      have h1 : e y + ((0 : E), (0 : ℂ) • w) = e y := by simp
      have := hc.continuousAt (x := (0 : ℂ))
      rw [ContinuousAt, h1] at this
      exact this (e.open_target.mem_nhds (e.map_source hy))
    obtain ⟨t, ht, ht0⟩ :=
      ((hT.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    refine ⟨e.symm (e y + ((0 : E), t • w)), e.map_target ht, fun hz => ?_⟩
    have h2 := (hS _ (e.map_target ht)).mp hz
    rw [e.right_inv ht, Prod.snd_add, h0, zero_add] at h2
    exact (smul_ne_zero ht0 hw) h2
  · exact ⟨y, hy, fun h => h0 ((hS y hy).mp h)⟩

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- A holomorphic chart of `X(ℂ)` adapted to `Z` at every `y ∈ Z ∩ U`, at tangent dimension `m`
(the relative dimension of the smooth locus of `Z`) and normal dimension `q = dim X - m`. The chart
is upstream's holomorphic flattening chart of the smooth locus of `Z` in `X ∖ Z_sing`, extended
along `cycleComponentSmoothClosedLiftAmbientMap`, and `L` is any linear identification
`ℂ^m × ℂ^q ≃ ℂ^d` (`ContinuousLinearEquiv.ofFinrankEq`). -/
theorem exists_adaptedChart_of_smoothLocus (x : X.left) (m q : ℕ) (hm : m ≤ dim X.left)
    (hq : dim X.left - m = q)
    [SmoothOfRelativeDimension m (cycleComponentSmoothLocusOver X x).hom]
    (y : ComplexPoint X) (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen X x)
    (hyZ : y ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X))) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin m → ℂ) × (Fin q → ℂ)))
      (L : ((Fin m → ℂ) × (Fin q → ℂ)) ≃L[ℂ] (Fin (dim X.left) → ℂ)),
      e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X) ∧
      (∀ z ∈ e.source,
        z ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ↔ (e z).2 = 0) ∧
      y ∈ e.source := by
  subst hq
  set X' := cycleComponentSmoothLocusAmbientOpenOver X x
  set Y := cycleComponentSmoothLocusOver X x
  set i := cycleComponentSmoothLocusClosedLiftOver X x
  set ιT := cycleComponentSmoothClosedLiftAmbientMap X x
  have hι := cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x
  set B := Set.range (Point.map i)
  have hB : ιT ⁻¹' cycleComponentSupport X x = B :=
    cycleComponentSmoothClosedLiftAmbientMap_support X x
  have hU : hι.functor.obj ⊤ = cycleComponentSmoothSupportAmbientOpen X x :=
    cycleComponentSmoothClosedLiftAmbientMap_imageOpen X x
  have hyU' : y ∈ hι.functor.obj ⊤ := hU ▸ hyU
  obtain ⟨y', -, hy'⟩ := hyU'
  have hy'B : y' ∈ B := by
    rw [← hB]; change ιT y' ∈ cycleComponentSupport X x; rw [hy']; exact hyZ
  obtain ⟨z0, hz0⟩ := hy'B
  set f0 := closedImmersionHolomorphicFlatteningChart X' Y i m (dim X.left) z0
  set f1 := f0.lift_openEmbedding hι
  have hrank : Module.finrank ℂ ((Fin m → ℂ) × (Fin (dim X.left - m) → ℂ)) =
      Module.finrank ℂ (Fin (dim X.left) → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    omega
  set L := ContinuousLinearEquiv.ofFinrankEq hrank
  refine ⟨f1, L, ?_, ?_, ?_⟩
  · set c := localChart X' (dim X.left) (Point.map i z0)
    set A := closedImmersionNormalCoordinateChange X' Y i m (dim X.left) z0
    set S := (closedImmersionStandardFlatteningChart X' Y i m (dim X.left) z0).source
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X') :=
      IsManifold.chart_mem_maximalAtlas (Point.map i z0)
    have hg0 : (c.trans (A.biAnalyticRestrict.trans L.toHomeomorph.toOpenPartialHomeomorph)).restr
        S ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X') :=
      restr_mem_maximalAtlas _ (trans_mem_maximalAtlas hc
        (biAnalyticRestrict_trans_mem_contDiffGroupoid A L))
        (closedImmersionStandardFlatteningChart X' Y i m (dim X.left) z0).open_source
    have hg : f0.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X') := by
      refine StructureGroupoid.mem_maximalAtlas_of_eqOnSource (G := contDiffGroupoid ω 𝓘(ℂ, Fin (dim X.left) → ℂ)) ?_ hg0
      constructor
      · simp only [f0, closedImmersionHolomorphicFlatteningChart, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.restrOpen_source,
          Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]
        rw [(closedImmersionStandardFlatteningChart X' Y i m (dim X.left) z0).open_source.interior_eq]
      · intro w _
        rfl
    have hl := lift_mem_maximalAtlas_smoothSupportAmbient X x hg
    refine StructureGroupoid.mem_maximalAtlas_of_eqOnSource (G := contDiffGroupoid ω 𝓘(ℂ, Fin (dim X.left) → ℂ)) ?_ hl
    constructor
    · simp [f1, OpenPartialHomeomorph.lift_openEmbedding_source, mfld_simps]
    · intro w hw
      obtain ⟨⟨q, -, rfl⟩, -⟩ := hw
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, f1,
        OpenPartialHomeomorph.lift_openEmbedding_apply]
  · rintro w ⟨q, hq, rfl⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply,
      ← closedImmersionHolomorphicFlatteningChart_mem_range_iff X' Y i m (dim X.left) z0 q hq]
    change q ∈ ιT ⁻¹' cycleComponentSupport X x ↔ q ∈ B
    rw [hB]
  · refine ⟨y', ?_, hy'⟩
    rw [← hz0]
    exact closedImmersionHolomorphicFlatteningChart_mem_source X' Y i m (dim X.left) z0

/-- Rung `holomorphic-adapted-chart`. Let `x` have coheight `p`, `Z` its closed analytic support
and `U = X(ℂ) ∖ Z_sing(ℂ)`. At every `y ∈ Z ∩ U` there is a chart `e : X(ℂ) ⇀ ℂ^{d-p} × ℂ^p` and
a continuous `ℂ`-linear `L : ℂ^{d-p} × ℂ^p ≃ ℂ^d` such that `e` followed by `L` is in the maximal
analytic atlas of `X(ℂ)`, `Z` is the zero set of the normal coordinate `(e ·).2` on `e.source`,
and `y ∈ e.source`: a holomorphic chart adapted to `Z` in the format of `cycle-class-germ`
(`docs/conventions.md`, row "Holomorphic adapted chart"). -/
theorem exists_holomorphicAdaptedChart (x : X.left) {p : ℕ} (hx : Order.coheight x = p)
    (y : ComplexPoint X)
    (hyZ : y ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)))
    (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen X x) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin (dim X.left - p) → ℂ) × (Fin p → ℂ)))
      (L : ((Fin (dim X.left - p) → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin (dim X.left) → ℂ)),
      e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X) ∧
      (∀ z ∈ e.source,
        z ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ↔ (e z).2 = 0) ∧
      y ∈ e.source := by
  let := cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension X x hx
  exact exists_adaptedChart_of_smoothLocus X x (dim X.left - p) p (Nat.sub_le _ _)
    (cycleComponentSmoothClosedLift_codimension X x hx) y hyU hyZ

/-- `Z ∩ U` has a point, for every component: the image in `X(ℂ)` of a complex point of the smooth
locus of `Z` (upstream `cycleComponentSmoothLocusOver_nonempty`), through the closed lift into
`X ∖ Z_sing` and the open embedding into `X`. -/
theorem exists_mem_support_inter_smoothSupportAmbientOpen (x : X.left) :
    ∃ y : ComplexPoint X,
      y ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ∧
      y ∈ cycleComponentSmoothSupportAmbientOpen X x := by
  obtain ⟨z⟩ := cycleComponentSmoothLocusOver_nonempty X x
  set ιT := cycleComponentSmoothClosedLiftAmbientMap X x
  have hι := cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding X x
  have hB : ιT ⁻¹' cycleComponentSupport X x =
      Set.range (Point.map (cycleComponentSmoothLocusClosedLiftOver X x)) :=
    cycleComponentSmoothClosedLiftAmbientMap_support X x
  have hU : hι.functor.obj ⊤ = cycleComponentSmoothSupportAmbientOpen X x :=
    cycleComponentSmoothClosedLiftAmbientMap_imageOpen X x
  set y' := Point.map (cycleComponentSmoothLocusClosedLiftOver X x) z
  refine ⟨ιT y', ?_, ?_⟩
  · have h : y' ∈ ιT ⁻¹' cycleComponentSupport X x := by rw [hB]; exact ⟨z, rfl⟩
    exact h
  · rw [← hU]
    exact ⟨y', trivial, rfl⟩

/-- Non-vacuity of `cycle-class-germ` in every codimension. At every `y ∈ Z ∩ U` some holomorphic
chart `e` adapted to `Z` has an open `W ∋ y` inside `e.source` on which the restriction of
upstream's singular transport of the supported cycle class `[Z]` is `chartNormalProjectionCoclass`
of `e`; exact, no sign. `adaptedChart_closedPoint` and `adaptedChart_genericPoint` cover `p = dim X`
and `p = 0`; `exists_mem_support_inter_smoothSupportAmbientOpen` gives a `y` on every component. -/
theorem exists_transport_supportedClass_eq_chartNormalProjectionCoclass (x : X.left) {p : ℕ}
    (hx : Order.coheight x = p) (y : ComplexPoint X)
    (hyZ : y ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)))
    (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen X x) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint X) ((Fin (dim X.left - p) → ℂ) × (Fin p → ℂ)))
      (hS : ∀ z ∈ e.source,
        z ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ↔ (e z).2 = 0)
      (W : Opens (ComplexPoint X)) (hW : (W : Set (ComplexPoint X)) ⊆ e.source), y ∈ W ∧
      relativeCohomologyMap ℚ (2 * p)
          (neighborhoodSupportInclusionPairMap
            (W := (W : Set (ComplexPoint X)))
            (V := ((⊤ : Opens (ComplexPoint X)) : Set (ComplexPoint X))) (fun _ _ => trivial)
            (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)))
          (complexSupportInjectiveSectionCohomologyEquiv X (cycleComponentAnalyticClosedSupport X x)
            ⊤ (2 * p)
            (rationalSupportAddEquivSupportedInjectiveHomology X
              (cycleComponentAnalyticClosedSupport X x) (2 * p)
              (cycleComponentSupportedInjectiveClass X x hx))) =
        chartNormalProjectionCoclass (Fin (dim X.left - p) → ℂ) p e
          (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) hS W hW := by
  obtain ⟨e, L, he, hS, hy⟩ := exists_holomorphicAdaptedChart X x hx y hyZ hyU
  obtain ⟨W, hW, hyW, h⟩ :=
    transport_supportedClass_eq_chartNormalProjectionCoclass X x hx e L he hS y hy hyU
  exact ⟨e, hS, W, hW, hyW, h⟩

end HodgeLadder.Normalization
