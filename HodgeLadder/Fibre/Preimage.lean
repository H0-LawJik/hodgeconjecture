module

public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Component.SmoothClosedLift

/-!
# Preimages of cycle supports on complex points

Rung `fibre-preimage-support` (sketch `docs/sketches/smooth-tied-charts.md`, ST0; red team
`docs/sketches/smooth-tied-charts.redteam.md`). Let `g : X' ⟶ X` be a morphism over `Spec ℂ` of
smooth integral projective varieties, and let `x`, `x'` be scheme points of `X` and `X'` with
`g⁻¹ closure {x} = closure {x'}` on scheme points. Then on complex points
`g⁻¹ Z(ℂ) = Z'(ℂ)`, where `Z(ℂ)` is upstream's `cycleComponentAnalyticClosedSupport X x`. This is an
equality of sets, with no sign.

Proof. Upstream defines `Z(ℂ)` as the complex points whose underlying scheme point lies in
`closure {x}`, and `Point.underlying_map` says the underlying scheme point of `g ∘ z` is
`g.left z.underlying`, by `rfl`. The statement is then `hpre` read pointwise.

This supplies the hypothesis `hZ` of `fibre-class-pullback-charts`.

## Main results

* `HodgeLadder.Fibre.preimage_cycleComponentAnalyticClosedSupport`: `g⁻¹ Z(ℂ) = Z'(ℂ)` from
  `g⁻¹ closure {x} = closure {x'}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeLadder.Fibre

variable {X X' : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]

/-- ST0 `fibre-preimage-support`: if `g⁻¹ closure {x} = closure {x'}` on scheme points, then
`g⁻¹ Z(ℂ) = Z'(ℂ)` on complex points, with `Z(ℂ) = cycleComponentAnalyticClosedSupport X x` and
`Z'(ℂ) = cycleComponentAnalyticClosedSupport X' x'`. An equality of sets. -/
theorem preimage_cycleComponentAnalyticClosedSupport (g : X' ⟶ X) (x : X.left) (x' : X'.left)
    (hpre : ⇑g.left ⁻¹' closure {x} = closure {x'}) :
    ⇑(Point.continuousMap g) ⁻¹'
        (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) =
      cycleComponentAnalyticClosedSupport X' x' := by
  ext z
  change g.left z.underlying ∈ closure {x} ↔ z.underlying ∈ closure {x'}
  rw [← hpre]
  rfl

/-- Non-vacuity at codimension zero: for any `g`, the generic points satisfy `hpre`, and the
conclusion reads `g⁻¹ X(ℂ) = X'(ℂ)`. -/
example (g : X' ⟶ X) :
    ⇑(Point.continuousMap g) ⁻¹'
        (cycleComponentAnalyticClosedSupport X (genericPoint X.left) : Set (ComplexPoint X)) =
      cycleComponentAnalyticClosedSupport X' (genericPoint X'.left) :=
  preimage_cycleComponentAnalyticClosedSupport g _ _ (by
    rw [genericPoint_closure, genericPoint_closure, Set.preimage_univ])

end HodgeLadder.Fibre
