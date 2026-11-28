module

public import HodgeLadder.Supported.PullbackTransport
public import HodgeLadder.Cup.OddDegree
public import HodgeLadder.Cup.WindingPullback

/-!
# Naturality of the sheaf-singular comparison Ψ under pullback

Rung `pullback-singular-naturality` (plan `docs/notes/2026-11-27-t1-plan.md`, node C5). For a
morphism `g : X ⟶ Y` over `Spec ℂ` of integral smooth varieties whose complex points are
Hausdorff with every open paracompact, upstream's comparison
`Ψ = rationalCohomologyAddEquivSingularCohomology` commutes with pullback:
`Ψ_X (g^* α) = cohomologyMap ℚ n (pointMap g) (Ψ_Y α)` for `α ∈ Hⁿ(Y; ℚ)`, with `g^*` the
pullback `pullbackCoh` of rung `cup-pullback`. Exact: sign `+`, no scalar, no degree twist.

The content was proved in rung `supported-pullback-transport` as the absolute case
`HodgeLadder.Supported.singular_pullbackCoh` (supports `Z = Z' = ⊤`), with the same hypotheses
and the source and target named `X'`, `X` there; the theorem here is that result under the name
and variable order of node C5 (target `X`, source `Y`). No hypothesis is added or dropped: in
particular no projectivity enters.

Two consequences for the consumer `elliptic-curve-cohomology` (node C7), where classes are
written through `Ψ⁻¹`:

* `pullbackCoh_symm_rationalCohomologyAddEquivSingularCohomology`: `g^* (Ψ_Y⁻¹ a) =
  Ψ_X⁻¹ (cohomologyMap ℚ n (pointMap g) a)`;
* `pullbackCoh_sheafWindingClass`: `g^* [f] = [f ∘ g]` on sheaf winding classes, from the
  singular `windingClass_comp` of rung `winding-class-pullback`.

## Main results

* `HodgeLadder.Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh`
* `HodgeLadder.Pullback.pullbackCoh_symm_rationalCohomologyAddEquivSingularCohomology`
* `HodgeLadder.Pullback.pullbackCoh_sheafWindingClass`
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry ComplexPoint

namespace HodgeLadder.Pullback

variable {X Y : Over (Spec ↧ℂ)}
  [IsIntegral X.left] [Smooth X.hom] [T2Space (ComplexPoint X)]
  [∀ U : Opens (ComplexPoint X), ParacompactSpace U]
  [IsIntegral Y.left] [Smooth Y.hom] [T2Space (ComplexPoint Y)]
  [∀ U : Opens (ComplexPoint Y), ParacompactSpace U]

/-- **Ψ is natural.** For `g : X ⟶ Y`, through upstream's comparison
`rationalCohomologyAddEquivSingularCohomology` on both sides, the pullback `Cup.pullbackCoh g n`
of sheaf cohomology is `cohomologyMap ℚ n (Cup.pointMap g)` of singular cohomology. Exact: sign
`+`, no scalar. Proved as `HodgeLadder.Supported.singular_pullbackCoh` (rung
`supported-pullback-transport`). -/
theorem rationalCohomologyAddEquivSingularCohomology_pullbackCoh (g : X ⟶ Y) (n : ℕ)
    (α : H^n(Y; ℚ)) :
    rationalCohomologyAddEquivSingularCohomology X n (Cup.pullbackCoh g n α) =
      AlgebraicTopology.Singular.cohomologyMap ℚ n (Cup.pointMap g)
        (rationalCohomologyAddEquivSingularCohomology Y n α) :=
  Supported.singular_pullbackCoh g n α

/-- **Ψ⁻¹ is natural.** `g^* (Ψ_Y⁻¹ a) = Ψ_X⁻¹ (cohomologyMap ℚ n (pointMap g) a)` for a singular
class `a ∈ Hⁿ(Y(ℂ); ℚ)`. Exact: sign `+`, no scalar. -/
theorem pullbackCoh_symm_rationalCohomologyAddEquivSingularCohomology (g : X ⟶ Y) (n : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) n) :
    Cup.pullbackCoh g n ((rationalCohomologyAddEquivSingularCohomology Y n).symm a) =
      (rationalCohomologyAddEquivSingularCohomology X n).symm
        (AlgebraicTopology.Singular.cohomologyMap ℚ n (Cup.pointMap g) a) := by
  rw [AddEquiv.eq_symm_apply, rationalCohomologyAddEquivSingularCohomology_pullbackCoh,
    AddEquiv.apply_symm_apply]

/-- **Pullback of a sheaf winding class.** For a nowhere vanishing `f : C(Y(ℂ), ℂ)`,
`g^* [f] = [f ∘ g]` in `H¹(X; ℚ)`, with `[·]` the sheaf winding class
`Cup.sheafWindingClass` (`Ψ⁻¹` of the singular winding class). Exact: sign `+`, no scalar. -/
theorem pullbackCoh_sheafWindingClass (g : X ⟶ Y) (f : C(ComplexPoint Y, ℂ))
    (hf : ∀ y, f y ≠ 0) :
    Cup.pullbackCoh g 1 (Cup.sheafWindingClass Y f hf) =
      Cup.sheafWindingClass X (f.comp (Cup.pointMap g).hom) (fun _ => hf _) := by
  rw [Cup.sheafWindingClass, pullbackCoh_symm_rationalCohomologyAddEquivSingularCohomology,
    Cup.windingClass_comp]
  rfl

end HodgeLadder.Pullback
