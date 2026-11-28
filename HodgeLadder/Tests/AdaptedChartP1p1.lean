module

public import HodgeLadder.Normalization.AdaptedChart
public import HodgeLadder.Tests.P1p1Fibres

/-!
# Holomorphic adapted charts along the fibre `{∞} × ℙ¹` of ℙ¹ × ℙ¹

Test of rung `holomorphic-adapted-chart` in the codimension the earlier non-vacuity lemmas of
`cycle-class-germ` leave out: `adaptedChart_closedPoint` covers `p = dim X` and
`adaptedChart_genericPoint` covers `p = 0`, and here `p = 1` on the surface `p1p1`. The smooth
ambient open of the fibre `{∞} × ℙ¹` contains every point of the fibre (its reduced closure is
smooth, `smooth_cycleComponentι_p1p1FibreFst`), so the rung gives a holomorphic chart adapted to
the fibre at every point of the fibre, and the identity of `cycle-class-germ` near each of them.

## Main results

* `HodgeLadder.Tests.mem_smoothSupportAmbientOpen_p1p1FibreFst`: every complex point of `p1p1` is
  in the smooth ambient open of `{∞} × ℙ¹`.
* `HodgeLadder.Tests.exists_holomorphicAdaptedChart_p1p1FibreFst`: a holomorphic chart
  `p1p1(ℂ) ⇀ ℂ^{2-1} × ℂ^1` adapted to `{∞} × ℙ¹` at every point of the fibre.
* `HodgeLadder.Tests.exists_holomorphicAdaptedChart_p1p1CornerPoint`: the same at `(∞, ∞)`.
* `HodgeLadder.Tests.exists_holomorphicAdaptedChart_p1p1CornerPoint_nondegenerate`: the chart at
  `(∞, ∞)` also has a source point off the fibre (degeneracy test).
* `HodgeLadder.Tests.exists_transport_eq_chartNormalProjectionCoclass_p1p1FibreFst`: the identity
  of `cycle-class-germ` for `[{∞} × ℙ¹]` near every point of the fibre.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeLadder.Tests

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLadder.Normalization

/-- Every complex point of `p1p1` lies in the smooth ambient open of the fibre `{∞} × ℙ¹`: the
reduced closure of the fibre is smooth over `ℂ`, so its singular locus is empty. -/
theorem mem_smoothSupportAmbientOpen_p1p1FibreFst (y : ComplexPoint p1p1) :
    y ∈ cycleComponentSmoothSupportAmbientOpen p1p1 p1p1FibreFst := by
  have := smooth_cycleComponentι_p1p1FibreFst
  rintro ⟨z, hz, -⟩
  exact hz (by rw [Scheme.Hom.smoothLocus_eq_top]; trivial)

/-- Rung `holomorphic-adapted-chart` on `p1p1` at the fibre `{∞} × ℙ¹` (coheight `1`): at every
point `y` of the fibre a chart `e : p1p1(ℂ) ⇀ ℂ^{d-1} × ℂ^1` (`d = dim p1p1 = 2`), holomorphic
after a `ℂ`-linear `L`, with the fibre the zero set of `(e ·).2` on `e.source`, and `y ∈ e.source`. -/
theorem exists_holomorphicAdaptedChart_p1p1FibreFst (y : ComplexPoint p1p1)
    (hy : y ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1))) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint p1p1)
        ((Fin (dim p1p1.left - 1) → ℂ) × (Fin 1 → ℂ)))
      (L : ((Fin (dim p1p1.left - 1) → ℂ) × (Fin 1 → ℂ)) ≃L[ℂ] (Fin (dim p1p1.left) → ℂ)),
      e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim p1p1.left) → ℂ) ω (ComplexPoint p1p1) ∧
      (∀ z ∈ e.source,
        z ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) ↔
          (e z).2 = 0) ∧
      y ∈ e.source :=
  exists_holomorphicAdaptedChart p1p1 p1p1FibreFst coheight_p1p1FibreFst y hy
    (mem_smoothSupportAmbientOpen_p1p1FibreFst y)

/-- The corner `(∞, ∞)` lies on the fibre `{∞} × ℙ¹`. -/
theorem p1p1CornerPoint_mem_p1p1FibreFst :
    p1p1CornerPoint ∈
      (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) := by
  have h : p1p1CornerPoint ∈
      (cycleComponentAnalyticClosedSupport p1p1 p1p1Corner : Set (ComplexPoint p1p1)) := by
    rw [p1p1Corner_support_eq_singleton]; rfl
  rw [p1p1Corner_support_eq_inter] at h
  exact h.1

/-- A holomorphic chart adapted to `{∞} × ℙ¹` at the corner `(∞, ∞)`. -/
theorem exists_holomorphicAdaptedChart_p1p1CornerPoint :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint p1p1)
        ((Fin (dim p1p1.left - 1) → ℂ) × (Fin 1 → ℂ)))
      (L : ((Fin (dim p1p1.left - 1) → ℂ) × (Fin 1 → ℂ)) ≃L[ℂ] (Fin (dim p1p1.left) → ℂ)),
      e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim p1p1.left) → ℂ) ω (ComplexPoint p1p1) ∧
      (∀ z ∈ e.source,
        z ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) ↔
          (e z).2 = 0) ∧
      p1p1CornerPoint ∈ e.source :=
  exists_holomorphicAdaptedChart_p1p1FibreFst _ p1p1CornerPoint_mem_p1p1FibreFst

/-- Degeneracy test at `(∞, ∞)`: the holomorphic chart adapted to `{∞} × ℙ¹` given by the rung
also has a source point off the fibre (`exists_mem_source_not_mem_of_adapted` at `p = 1`). -/
theorem exists_holomorphicAdaptedChart_p1p1CornerPoint_nondegenerate :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint p1p1)
        ((Fin (dim p1p1.left - 1) → ℂ) × (Fin 1 → ℂ)))
      (L : ((Fin (dim p1p1.left - 1) → ℂ) × (Fin 1 → ℂ)) ≃L[ℂ] (Fin (dim p1p1.left) → ℂ)),
      e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈
        IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim p1p1.left) → ℂ) ω (ComplexPoint p1p1) ∧
      (∀ z ∈ e.source,
        z ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) ↔
          (e z).2 = 0) ∧
      p1p1CornerPoint ∈ e.source ∧
      ∃ z ∈ e.source,
        z ∉ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) := by
  obtain ⟨e, L, he, hS, hy⟩ := exists_holomorphicAdaptedChart_p1p1CornerPoint
  exact ⟨e, L, he, hS, hy, exists_mem_source_not_mem_of_adapted le_rfl e _ hS _ hy⟩

/-- The identity of `cycle-class-germ` for `[{∞} × ℙ¹]` near every point `y` of the fibre, in a
holomorphic adapted chart from the rung: exact, no sign. -/
theorem exists_transport_eq_chartNormalProjectionCoclass_p1p1FibreFst (y : ComplexPoint p1p1)
    (hy : y ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1))) :
    ∃ (e : OpenPartialHomeomorph (ComplexPoint p1p1)
        ((Fin (dim p1p1.left - 1) → ℂ) × (Fin 1 → ℂ)))
      (hS : ∀ z ∈ e.source,
        z ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) ↔
          (e z).2 = 0)
      (W : Opens (ComplexPoint p1p1)) (hW : (W : Set (ComplexPoint p1p1)) ⊆ e.source), y ∈ W ∧
      relativeCohomologyMap ℚ (2 * 1)
          (neighborhoodSupportInclusionPairMap
            (W := (W : Set (ComplexPoint p1p1)))
            (V := ((⊤ : Opens (ComplexPoint p1p1)) : Set (ComplexPoint p1p1))) (fun _ _ => trivial)
            (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)))
          (complexSupportInjectiveSectionCohomologyEquiv p1p1
            (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) ⊤ (2 * 1)
            (rationalSupportAddEquivSupportedInjectiveHomology p1p1
              (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) (2 * 1)
              (cycleComponentSupportedInjectiveClass p1p1 p1p1FibreFst coheight_p1p1FibreFst))) =
        chartNormalProjectionCoclass (Fin (dim p1p1.left - 1) → ℂ) 1 e
          (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) hS W
          hW :=
  exists_transport_supportedClass_eq_chartNormalProjectionCoclass p1p1 p1p1FibreFst
    coheight_p1p1FibreFst y hy (mem_smoothSupportAmbientOpen_p1p1FibreFst y)

end HodgeLadder.Tests
