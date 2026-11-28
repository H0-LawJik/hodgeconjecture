module

public import HodgeLadder.Hodge.CurveOneFormClass
public import HodgeLadder.Tests.EllipticOmega

/-!
# The class of `ω = dx/y` in `ℍ¹(E; F¹Ω^•)`

Test of rung `curve-one-form-class` on the plane cubic `E : y²z = x³ − xz²`
(`HodgeLadder.Tests.ellipticCurve`). The global form `ω = dx/y` of rung `elliptic-omega` has a
class `curveOneFormClass E dim_ellipticCurve ω` in `ℍ¹(E; F¹Ω^•)`; it is nonzero by
`curveOneFormClass_ne_zero` and `ellipticOmega_ne_zero`, so `ℍ¹(E; F¹Ω^•)` is a nontrivial
group. The image of the class in `H_dR^1(E)` and `F¹H¹_dR(E) ≠ ⊥` are rungs
`curve-hodge-filtration-section` and `elliptic-curve-holomorphic-form`.

No sign enters: the conclusion is a nonvanishing claim.

## Main results

* `HodgeLadder.Tests.curveOneFormClass_ellipticOmega_ne_zero`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.ComplexPoint

namespace HodgeLadder.Tests

/-- The class of `ω = dx/y` in `ℍ¹(E; F¹Ω^•)` is nonzero. -/
theorem curveOneFormClass_ellipticOmega_ne_zero :
    curveOneFormClass ellipticCurve dim_ellipticCurve ellipticOmega ≠ 0 :=
  curveOneFormClass_ne_zero ellipticCurve dim_ellipticCurve ellipticOmega_ne_zero

end HodgeLadder.Tests
