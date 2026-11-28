module

public import HodgeLadder.Fibre.ProdSnd
public import HodgeLadder.Tests.P1p1FibrePreimage
public import HodgeLadder.Tests.ProjectiveLineTest

/-!
# `fibre-class-pullback-prod-snd` on `ℙ¹ × ℙ¹` at the fibre `ℙ¹ × {∞}`

Test of rung `fibre-class-pullback-prod-snd` at `X = Y = ℙ¹`, `w = ∞`, `x' = p1p1FibreSnd`,
`p = 1`. The only input is the scheme-level hypothesis `preimage_snd_closure_infty` (rung
`prod-fibre-point-preimage`); no chart and no support hypothesis is supplied, and the result
agrees with the chart-form `pullbackCoh_prodSnd_infty` of rung `fibre-class-pullback-p1p1`. The
right side `[ℙ¹ × {∞}]` is nonzero (`p1p1FibreSnd_class_ne_zero`), and over `ℚ` a class equal to
its negative is zero, so a sign `−1` in the identity would force the class to vanish.

## Main results

* `HodgeLadder.Tests.pullbackCoh_prodSnd_infty_of_prodSnd`
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.Cup

namespace HodgeLadder.Tests

/-- `pr₂^*[∞] = [ℙ¹ × {∞}]` in `H²(ℙ¹ × ℙ¹; ℚ)` from ST7, with no hypothesis beyond
`preimage_snd_closure_infty`; the right side is nonzero (`p1p1FibreSnd_class_ne_zero`), so a sign
`−1` would force it to vanish. -/
theorem pullbackCoh_prodSnd_infty_of_prodSnd :
    pullbackCoh (prod.snd : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd :=
  HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_prodSnd infty p1p1FibreSnd
    coheight_infty' coheight_p1p1FibreSnd preimage_snd_closure_infty

end HodgeLadder.Tests
