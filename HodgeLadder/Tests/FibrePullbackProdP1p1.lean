module

public import HodgeLadder.Fibre.Prod
public import HodgeLadder.Tests.P1p1FibrePreimage
public import HodgeLadder.Tests.ProjectiveLineTest

/-!
# `fibre-class-pullback-prod` on `ℙ¹ × ℙ¹` at the fibre `{∞} × ℙ¹`

Test of rung `fibre-class-pullback-prod` at `X = Y = ℙ¹`, `x = ∞`, `x' = p1p1FibreFst`, `p = 1`.
The only input is the scheme-level hypothesis `preimage_fst_closure_infty` (rung
`prod-fibre-point-preimage`); no chart and no support hypothesis is supplied. The right side
`[{∞} × ℙ¹]` is nonzero (`p1p1FibreFst_class_ne_zero`, from `p1p1Fibres_cup_ne_zero` of
`p1p1-point-class-nonzero`), and over `ℚ` a class equal to its negative is zero, so a sign `−1`
in the identity would force the class to vanish.

## Main results

* `HodgeLadder.Tests.pullbackCoh_prodFst_infty_of_prod`
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.Cup

namespace HodgeLadder.Tests

/-- `pr₁^*[∞] = [{∞} × ℙ¹]` in `H²(ℙ¹ × ℙ¹; ℚ)` from ST5, with no hypothesis; the right side is
nonzero (`p1p1FibreFst_class_ne_zero`), so a sign `−1` would force it to vanish. -/
theorem pullbackCoh_prodFst_infty_of_prod :
    pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst :=
  HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_prodFst infty p1p1FibreFst
    coheight_infty' coheight_p1p1FibreFst preimage_fst_closure_infty

end HodgeLadder.Tests
