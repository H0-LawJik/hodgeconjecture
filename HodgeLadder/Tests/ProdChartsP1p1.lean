module

public import HodgeLadder.Fibre.ProdCharts
public import HodgeLadder.Tests.P1p1FibrePreimage
public import HodgeLadder.Tests.AdaptedChartP1p1
public import HodgeLadder.Tests.P1p1FibrePullback

/-!
# `prod-fst-tied-charts` on `ℙ¹ × ℙ¹` at the fibre `{∞} × ℙ¹`

Test of rung `prod-fst-tied-charts` at `X = Y = ℙ¹`, `x = ∞`, `x' = p1p1FibreFst`, `d = e = 1`,
`p = 1`. The scheme-level hypothesis is `preimage_fst_closure_infty` (rung
`prod-fibre-point-preimage`) and every point of `ℙ¹ × ℙ¹` is in the smooth ambient open of the
fibre (`mem_smoothSupportAmbientOpen_p1p1FibreFst`), so the general theorem gives the tied pair at
every point of `{∞} × ℙ¹` with no further input. This re-derives the hand-built
`HodgeLadder.Tests.tiedChartPair_prodFst` of `fibre-class-pullback-p1p1`, and through
`pullbackCoh_cycleComponentSheafClass_of_charts` re-derives `pr₁^*[∞] = [{∞} × ℙ¹]`, an equality
of nonzero classes (`p1p1FibreFst_class_ne_zero`), so a sign `−1` would force the class to vanish.

## Main results

* `HodgeLadder.Tests.tiedChartPair_prodFst_of_general`
* `HodgeLadder.Tests.pullbackCoh_prodFst_infty_of_general`
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.Cup

namespace HodgeLadder.Tests

/-- The tied chart pair for `pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹` at every point of `{∞} × ℙ¹`, from the general
`HodgeLadder.Fibre.tiedChartPair_prodFst`. -/
theorem tiedChartPair_prodFst_of_general (y : ComplexPoint p1p1)
    (hy : y ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1))) :
    HodgeLadder.Fibre.TiedChartPair (prod.fst : p1p1 ⟶ projectiveLine) 1 2 1
      (cycleComponentAnalyticClosedSupport projectiveLine infty)
      (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) y :=
  HodgeLadder.Fibre.tiedChartPair_prodFst (d := 1) (e := 1) infty p1p1FibreFst coheight_infty'
    preimage_fst_closure_infty y hy (mem_smoothSupportAmbientOpen_p1p1FibreFst y)

/-- `pr₁^*[∞] = [{∞} × ℙ¹]` in `H²(ℙ¹ × ℙ¹; ℚ)`, exact, sign `+`, with the charts from the general
theorem in place of the hand-built ones. -/
theorem pullbackCoh_prodFst_infty_of_general :
    pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst :=
  HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_charts (d := 1) (d' := 2)
    _ _ _ _ _ (fun z h => (map_fst_mem_infty_support_iff z).mp h)
    (fun y hy _ => tiedChartPair_prodFst_of_general y hy)

end HodgeLadder.Tests
