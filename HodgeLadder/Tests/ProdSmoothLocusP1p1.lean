module

public import HodgeLadder.Fibre.ProdSmoothLocus
public import HodgeLadder.Tests.P1p1FibrePreimage
public import HodgeLadder.Tests.AdaptedChartP1p1

/-!
# `prod-fst-smooth-locus` on `ℙ¹ × ℙ¹` at the fibre `{∞} × ℙ¹`

Test of rung `prod-fst-smooth-locus` at a proper `Z`: `x = ∞`, `x' = p1p1FibreFst`, with the
scheme-level `hpre` of `prod-fibre-point-preimage` and `Z'_sing = ∅` from the smoothness of the
fibre. The conclusion, that `pr₁` maps `{∞} × ℙ¹` into the smooth ambient open of `{∞} ⊆ ℙ¹`,
is checked nowhere else at the pin. `Z_sing = ∅` here, so the test cannot catch a false
statement (`docs/gaps.md`, known weakness).

## Main results

* `HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst`
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeLadder.Tests

/-- Rung `prod-fst-smooth-locus` at `{∞} × ℙ¹ ⊆ ℙ¹ × ℙ¹`: every complex point of the fibre maps
under `pr₁` into `ℙ¹(ℂ) ∖ {∞}_sing(ℂ)`. No hypothesis beyond the point being on the fibre. -/
theorem map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst (y : ComplexPoint p1p1)
    (hy : y ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst :
      Set (ComplexPoint p1p1))) :
    Point.map (prod.fst : p1p1 ⟶ projectiveLine) y ∈
      cycleComponentSmoothSupportAmbientOpen projectiveLine infty :=
  HodgeLadder.Fibre.map_fst_mem_smoothSupportAmbientOpen infty p1p1FibreFst
    preimage_fst_closure_infty y hy (mem_smoothSupportAmbientOpen_p1p1FibreFst y)

end HodgeLadder.Tests
