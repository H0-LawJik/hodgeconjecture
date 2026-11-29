module

public import HodgeLadder.Hodge.HolomorphicFunctionPullback
public import HodgeLadder.Tests.EllipticCurveCMPoints
public import HodgeLadder.Tests.EllipticCurveSmooth

/-!
# Test: pulling back holomorphic functions along `[i]` on the elliptic curve

Test of rung `holomorphic-function-pullback` at a concrete non-identity map. For the
automorphism `ellipticI` of `E : y²z = x³ − xz²`, given on affine points by the pinned
`[i](x, y) = (−x, iy)` (conventions row "Complex multiplication on E"), the pullback of a
holomorphic function `f` on an open `V ⊆ E(ℂ)` takes at the affine point `(x, y)` the value of
`f` at `(−x, iy)`.

## Main results

* `HodgeLadder.Tests.holomorphicFunctionPullback_ellipticI_affinePoint`: the value at an affine
  point.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite

namespace HodgeLadder.Tests

/-- The image `(−x, iy)` of an affine point `(x, y)` in `[i]⁻¹ V` lies in `V`. -/
theorem affinePoint_affineI_mem {V : Opens (TopCat.of (ComplexPoint ellipticCurve))}
    {p : affineCurve} (hp : affinePoint p ∈ (Opens.map (Cup.pointMap ellipticI)).obj V) :
    affinePoint ⟨_, affineI_mem p⟩ ∈ V := by
  rw [← affinePoint_comp_ellipticI]
  exact hp

/-- **Pullback along `[i]` at an affine point.** For a holomorphic function `f` on
`V ⊆ E(ℂ)` and an affine point `(x, y)` with `[i](x, y) ∈ V`, the pullback `[i]^* f` takes at
`(x, y)` the value of `f` at `(−x, iy)`. -/
theorem holomorphicFunctionPullback_ellipticI_affinePoint
    (V : Opens (TopCat.of (ComplexPoint ellipticCurve)))
    (f : OpenHolomorphicFunctions ellipticCurve 1 (op V)) (p : affineCurve)
    (hp : affinePoint p ∈ (Opens.map (Cup.pointMap ellipticI)).obj V) :
    (holomorphicFunctionPullback (d := 1) ellipticI V f).1 ⟨affinePoint p, hp⟩ =
      f.1 ⟨affinePoint ⟨_, affineI_mem p⟩, affinePoint_affineI_mem hp⟩ := by
  rw [holomorphicFunctionPullback_apply]
  exact congrArg f.1 (Subtype.ext (affinePoint_comp_ellipticI p))

end HodgeLadder.Tests
