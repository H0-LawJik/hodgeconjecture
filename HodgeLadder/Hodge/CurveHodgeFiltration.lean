module

public import HodgeLadder.Hodge.CurveOneFormClass

/-!
# On a compact curve, `F¹H¹_dR(X) = Γ(X(ℂ), Ω¹)`

Sub-rung S6 of `elliptic-curve-holomorphic-form` (rung `curve-hodge-filtration-section`). Let `X`
be a smooth integral complex scheme whose complex points form a compact space, with
`dim X.left = 1` taken as a hypothesis `hX`. Two checked steps compose to an additive bijection
from global holomorphic one-forms onto the first piece of the Hodge filtration on `H¹_dR(X)`.

1. `curveOneFormAddEquiv` (rung `curve-one-form-class`):
   `Γ(X(ℂ), Ω¹) ≃+ ℍ¹(X; F¹Ω^•)`, valid on any curve.
2. `filteredOneOneEquivHodgeFiltrationComplexSubmodule` (rung `filtered-one-injective`):
   `ℍ¹(X; F¹Ω^•) ≃+ F^1 H_dR^1(X)`, given that `H⁰_dR(X) → H⁰(X, 𝒪)` is onto, which
   `deRhamToHolomorphicFunctionCohomology_zero_surjective` (rung
   `de-rham-functions-surjective-zero`) proves from compactness.

The composite is `curveHodgeFiltrationOneAddEquiv`; its value in `H_dR^1(X)` is, by `rfl`,
upstream's `filteredToDeRhamCohomology X 1 1` applied to `curveOneFormClass X hX s`. This is the
identification `F¹H¹(X) = H⁰(X, Ω¹)` of a compact curve (`Voisin2002`, locator unverified). The
named consequence `hodgeFiltration_one_one_ne_bot_of_section` says that a nonzero global
holomorphic one-form makes `F^1 H_dR^1(X)` nontrivial.

**Signs.** None: both steps carry no sign (conventions row "Curve one-form class" and the
`filtered-one-injective` row), and the composite is plain composition of additive bijections.

**Tests.** The hypotheses ask for a compact curve together with a nonzero global holomorphic
one-form. The plane cubic `E` with `ω = dx/y` supplies both, and that specialization is rung
`elliptic-curve-holomorphic-form` (D5), its own module; this file carries no separate test.

## Main definitions

* `HodgeLadder.curveHodgeFiltrationOneAddEquiv`

## Main results

* `HodgeLadder.curveHodgeFiltrationOneAddEquiv_apply`
* `HodgeLadder.hodgeFiltration_one_one_ne_bot_of_section`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry ComplexPoint Opposite TopologicalSpace

namespace HodgeLadder

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [CompactSpace (ComplexPoint X)]

/-- **On a compact curve, `Γ(X(ℂ), Ω¹) ≃+ F¹H¹_dR(X)`**: `curveOneFormAddEquiv` followed by
`filteredOneOneEquivHodgeFiltrationComplexSubmodule`, whose hypothesis is
`deRhamToHolomorphicFunctionCohomology_zero_surjective`. -/
def curveHodgeFiltrationOneAddEquiv (hX : dim X.left = 1) :
    (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤) ≃+ F^1 H_dR^1(X) :=
  (curveOneFormAddEquiv X hX).trans
    (filteredOneOneEquivHodgeFiltrationComplexSubmodule X
      (deRhamToHolomorphicFunctionCohomology_zero_surjective X))

/-- The class in `H_dR^1(X)` of a global holomorphic one-form `s` on a compact curve is upstream's
`filteredToDeRhamCohomology X 1 1` applied to `curveOneFormClass X hX s`, by `rfl`. -/
theorem curveHodgeFiltrationOneAddEquiv_apply (hX : dim X.left = 1)
    (s : (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤)) :
    ((curveHodgeFiltrationOneAddEquiv X hX s : F^1 H_dR^1(X)) : H_dR^1(X)) =
      filteredToDeRhamCohomology X 1 1 (curveOneFormClass X hX s) := rfl

/-- **On a compact curve, a nonzero global holomorphic one-form gives `F^1 H_dR^1(X) ≠ ⊥`.**
If `F^1 H_dR^1(X)` were zero, the injective map `curveHodgeFiltrationOneAddEquiv` would send `s`
and `0` to the same element, so `s = 0`. -/
theorem hodgeFiltration_one_one_ne_bot_of_section (hX : dim X.left = 1)
    (s : (holomorphicDeRhamSheaf X (dim X.left) 1).presheaf.obj (op ⊤)) (hs : s ≠ 0) :
    F^1 H_dR^1(X) ≠ ⊥ := by
  intro h
  apply hs
  apply (curveHodgeFiltrationOneAddEquiv X hX).injective
  rw [map_zero]
  exact (Submodule.eq_bot_iff _).1 h _ (curveHodgeFiltrationOneAddEquiv X hX s).2 |> Subtype.ext

end HodgeLadder
