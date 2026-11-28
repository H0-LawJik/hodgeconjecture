module

public import HodgeLadder.Normalization.ChartStep
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap

/-!
# Morphisms of smooth complex schemes are holomorphic on complex points

Upstream gives the complex points of a smooth complex scheme a charted space built from its
étale coordinates (`localChart`), and proves the chartwise statement: a morphism `f : X ⟶ Y` over
`Spec ℂ`, read from `localChart X d z` into `localChart Y e (f z)`, is analytic
(`analyticAt_localChart_symm_map`, `Lemmas/AlgebraicGeometry/ComplexPoint/AnalyticMap.lean`).
This file states the manifold form, `ContMDiff … ω`, through
`HodgeLadder.Normalization.contMDiffAt_of_analyticAt_chart`, and its consequence for an
isomorphism: composing a chart of the maximal analytic atlas of `X(ℂ)` with `φ : X' ≅ X` gives a
chart of the maximal analytic atlas of `X'(ℂ)`.

Kept in a low-layer leaf (red team of `fibre-class-pullback-iso`, optional change O2) so that
rungs below `HodgeLadder.Fibre.Iso` can use it.

## Main results

* `HodgeLadder.contMDiff_pointMap`: `Point.map f` is holomorphic.
* `HodgeLadder.isoMapHomeomorph_trans_mem_maximalAtlas`: chart transport along an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeLadder

/-- **A morphism of smooth complex schemes is holomorphic on complex points:** for `f : X ⟶ Y`
over `Spec ℂ` with `X` and `Y` smooth of relative dimensions `d` and `e`, `Point.map f` is
analytic (`ContMDiff … ω`) for upstream's charted spaces built from `localChart`. In charts this
is upstream's `analyticAt_localChart_symm_map`. -/
theorem contMDiff_pointMap {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) {d e : ℕ}
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom] :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω
      (Point.map f : ComplexPoint X → ComplexPoint Y) := by
  intro z
  apply HodgeLadder.Normalization.contMDiffAt_of_analyticAt_chart
    (Point.continuous_map f).continuousAt
  change AnalyticAt ℂ (fun v => localChart Y e (Point.map f z)
    (Point.map f ((localChart X d z).symm v))) (localChart X d z z)
  apply analyticAt_localChart_symm_map X Y f d e z
  · exact (localChart X d z).map_source (mem_localChart_source X d z)
  · rw [(localChart X d z).left_inv (mem_localChart_source X d z)]
    exact mem_localChart_source Y e _

/-- **Chart transport along an isomorphism.** For `φ : X' ≅ X` over `Spec ℂ`, with `X` and `X'`
both smooth of relative dimension `d`, and a chart `c` of the maximal analytic atlas of `X(ℂ)`,
the chart `c ∘ φ` of `X'(ℂ)` (upstream's `Point.isoMapHomeomorph φ` followed by `c`) lies in the
maximal analytic atlas of `X'(ℂ)`: `Point.map φ.hom` and `Point.map φ.inv` are holomorphic
(`contMDiff_pointMap`). -/
theorem isoMapHomeomorph_trans_mem_maximalAtlas {X X' : Over (Spec ↧ℂ)} (φ : X' ≅ X) {d : ℕ}
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension d X'.hom]
    {c : OpenPartialHomeomorph (ComplexPoint X) (Fin d → ℂ)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)) :
    (Point.isoMapHomeomorph φ).toOpenPartialHomeomorph.trans c ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X') := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas hc).comp (contMDiff_pointMap φ.hom).contMDiffOn
      (fun z hz => hz.2)
  · exact (contMDiff_pointMap φ.inv).comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono (fun z hz => hz.1))

end HodgeLadder
