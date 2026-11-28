module

public import HodgeLadder.Supported.PullbackTransport
public import HodgeLadder.Tests.P1p1FstPullback
public import HodgeLadder.Tests.SupportedPullback

/-!
# The supported pullback of `[∞]` along pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹ is nonzero in degree 2

Rung `supported-pullback-transport-test`. Along `pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹`, the supported pullback of
the supported cycle class `[∞] ∈ H^2_{∞}(ℙ¹; ℚ)` to `H^2_{{∞} × ℙ¹}(ℙ¹ × ℙ¹; ℚ)` is nonzero.

Proof. Read the pullback through upstream's transport at the neighborhood `⊤` on both sides
(`transport_supportedPullback`): it is `relativeCohomologyMap` along the pullback map of pairs
given by `pr₁`. Restricted to the product chart source, that is the chart coclass of
`p1p1FstChart` (`restrict_pullback_eq_chartNormalProjectionCoclass`, fed with
`infty_transport_eq_lineAdaptedChart_coclass`), which is nonzero
(`p1p1Fst_chartNormalProjectionCoclass_pullback` and
`p1p1Fst_chartNormalProjectionCoclass_pullback_source_ne_zero`). A vanishing pullback would give
a vanishing restriction.

The same lemmas, closed by `p1p1FibreFst_transport_eq_p1p1FstChart_coclass`, give the exact
identity on that chart source: the restriction of the transport of pr₁^*[∞] is the restriction
of the transport of `[{∞} × ℙ¹]`, sign +. It is a step toward rung `fibre-class-pullback`.

## Main results

* `HodgeLadder.Tests.supportedPullback_fst_infty_ne_zero`
* `HodgeLadder.Tests.restrict_transport_supportedPullback_fst_infty`: on `p1p1FstChart.source`,
  the restriction of the transport of pr₁^*[∞] is the restriction of the transport of
  `[{∞} × ℙ¹]`. Exact, sign +.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry ComplexPoint
  AlgebraicTopology.Singular
open HodgeLadder.Cup HodgeLadder.Supported HodgeLadder.LocalClassPullback

namespace HodgeLadder.Tests

attribute [local instance] p1p1_openParacompactSpace

/-- **Non-vacuity of the supported pullback in degree 2 with proper support.** Along
pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, the supported pullback of `[∞] ∈ H^2_{∞}(ℙ¹; ℚ)` to
`H^2_{{∞} × ℙ¹}(ℙ¹ × ℙ¹; ℚ)` is nonzero. -/
theorem supportedPullback_fst_infty_ne_zero : supportedPullback (prod.fst : p1p1 ⟶ projectiveLine)
    (cycleComponentAnalyticClosedSupport projectiveLine infty)
    (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst)
    (fun z hz => (map_fst_mem_infty_support_iff z).mp hz) (2 * 1)
    (cycleComponentSupportedInjectiveClass projectiveLine infty
      (by rw [Nat.cast_one]; exact coheight_infty)) ≠ 0 := by
  have : ∀ U : Opens (ComplexPoint projectiveLine), ParacompactSpace U :=
    openParacompactSpace projectiveLine
  intro h
  have ht := transport_supportedPullback (X' := p1p1) (X := projectiveLine) prod.fst
    (cycleComponentAnalyticClosedSupport projectiveLine infty)
    (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst)
    (fun z hz => (map_fst_mem_infty_support_iff z).mp hz) (2 * 1)
    (cycleComponentSupportedInjectiveClass projectiveLine infty
      (by rw [Nat.cast_one]; exact coheight_infty))
  simp only [h, map_zero] at ht
  have hr := restrict_pullback_eq_chartNormalProjectionCoclass (Point.map prod.fst)
    (Point.continuous_map _) lineAdaptedChart _ lineAdaptedChart_adapted p1p1FstChart _
    mem_p1p1FibreFst_support_iff'
    (V := ((⊤ : Opens (ComplexPoint projectiveLine)) : Set (ComplexPoint projectiveLine)))
    (V' := ((⊤ : Opens (ComplexPoint p1p1)) : Set (ComplexPoint p1p1))) (fun _ _ => trivial)
    (fun z _ h => (map_fst_mem_infty_support_iff z).mp h) lineAdaptedChart.source subset_rfl
    (fun _ _ => trivial)
    p1p1FstChart.source subset_rfl (fun _ _ => trivial) mapsTo_fst_p1p1FstChart_source
    (fun z _ => (p1p1FstChart_apply_snd z).symm) _ infty_transport_eq_lineAdaptedChart_coclass
  rw [← ht, map_zero] at hr
  apply p1p1Fst_chartNormalProjectionCoclass_pullback_source_ne_zero
  rw [p1p1Fst_chartNormalProjectionCoclass_pullback (hW' := subset_rfl)]
  exact hr.symm

/-- **The exact local identity pr₁^*[∞] = [{∞} × ℙ¹] on the product chart.** On
`p1p1FstChart.source`, the restriction of the transport of the supported pullback of `[∞]` along
pr₁ is the restriction of the transport of `[{∞} × ℙ¹]`. Exact, sign +; a step toward
`fibre-class-pullback`. -/
theorem restrict_transport_supportedPullback_fst_infty :
    relativeCohomologyMap ℚ (2 * 1)
        (neighborhoodSupportInclusionPairMap
          (W := p1p1FstChart.source)
          (V := ((⊤ : Opens (ComplexPoint p1p1)) : Set (ComplexPoint p1p1)))
          (fun _ _ => trivial)
          (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)))
        (complexSupportInjectiveSectionCohomologyEquiv p1p1
          (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) ⊤ (2 * 1)
          (rationalSupportAddEquivSupportedInjectiveHomology p1p1
            (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) (2 * 1)
            (supportedPullback (prod.fst : p1p1 ⟶ projectiveLine)
              (cycleComponentAnalyticClosedSupport projectiveLine infty)
              (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst)
              (fun z hz => (map_fst_mem_infty_support_iff z).mp hz) (2 * 1)
              (cycleComponentSupportedInjectiveClass projectiveLine infty
                (by rw [Nat.cast_one]; exact coheight_infty))))) =
      relativeCohomologyMap ℚ (2 * 1)
        (neighborhoodSupportInclusionPairMap
          (W := p1p1FstChart.source)
          (V := ((⊤ : Opens (ComplexPoint p1p1)) : Set (ComplexPoint p1p1)))
          (fun _ _ => trivial)
          (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)))
        (complexSupportInjectiveSectionCohomologyEquiv p1p1
          (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) ⊤ (2 * 1)
          (rationalSupportAddEquivSupportedInjectiveHomology p1p1
            (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) (2 * 1)
            (cycleComponentSupportedInjectiveClass p1p1 p1p1FibreFst coheight_p1p1FibreFst))) := by
  have : ∀ U : Opens (ComplexPoint projectiveLine), ParacompactSpace U :=
    openParacompactSpace projectiveLine
  have ht := transport_supportedPullback (X' := p1p1) (X := projectiveLine) prod.fst
    (cycleComponentAnalyticClosedSupport projectiveLine infty)
    (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst)
    (fun z hz => (map_fst_mem_infty_support_iff z).mp hz) (2 * 1)
    (cycleComponentSupportedInjectiveClass projectiveLine infty
      (by rw [Nat.cast_one]; exact coheight_infty))
  have hr := restrict_pullback_eq_chartNormalProjectionCoclass (Point.map prod.fst)
    (Point.continuous_map _) lineAdaptedChart _ lineAdaptedChart_adapted p1p1FstChart _
    mem_p1p1FibreFst_support_iff'
    (V := ((⊤ : Opens (ComplexPoint projectiveLine)) : Set (ComplexPoint projectiveLine)))
    (V' := ((⊤ : Opens (ComplexPoint p1p1)) : Set (ComplexPoint p1p1))) (fun _ _ => trivial)
    (fun z _ h => (map_fst_mem_infty_support_iff z).mp h) lineAdaptedChart.source subset_rfl
    (fun _ _ => trivial)
    p1p1FstChart.source subset_rfl (fun _ _ => trivial) mapsTo_fst_p1p1FstChart_source
    (fun z _ => (p1p1FstChart_apply_snd z).symm) _ infty_transport_eq_lineAdaptedChart_coclass
  simp only [ht]
  exact hr.trans p1p1FibreFst_transport_eq_p1p1FstChart_coclass.symm

end HodgeLadder.Tests

end
