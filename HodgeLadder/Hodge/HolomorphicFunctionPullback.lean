module

public import HodgeLadder.General.PointMapAnalytic
public import HodgeLadder.Cup.PullbackVariety
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.AnalyticDifferentialForms

/-!
# Pullback of holomorphic functions along a morphism of smooth complex schemes

For `g : X ⟶ Y` over `Spec ℂ`, with `X` and `Y` smooth of relative dimensions `d` and `e`, and an
open `V ⊆ Y(ℂ)`, composing with `Point.map g` sends upstream's holomorphic functions on `V`
(`OpenHolomorphicFunctions Y e (op V)`) to holomorphic functions on the preimage
`(Opens.map (Cup.pointMap g)).obj V`, the open at which Mathlib's
`TopCat.Presheaf.pushforward` evaluates. This is sub-rung H1 of `holomorphic-form-pullback`.

Analyticity of `x ↦ f ⟨g x, _⟩` comes from `HodgeLadder.contMDiff_pointMap` and
`contMDiffAt_subtype_iff`, through the extension of `f` by zero off `V`. Mathlib has no codomain
restriction of `ContMDiff` into an open subset, so the function is written directly.

## Main definitions

* `HodgeLadder.holomorphicFunctionPullback g V`: the `ℂ`-algebra map `f ↦ f ∘ Point.map g`.

## Main results

* `HodgeLadder.holomorphicFunctionPullback_apply`: the values, pointwise.
* `HodgeLadder.holomorphicFunctionPullback_restriction`: compatibility with restriction.
* `HodgeLadder.holomorphicFunctionPullback_id`: along `𝟙 X` the map is the identity, with no
  cast (the preimage along `𝟙 X` is `V` by `rfl`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeLadder

variable {X Y : Over (Spec ↧ℂ)} (g : X ⟶ Y) {d e : ℕ}
  [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]

/-- For a holomorphic function `f` on `V ⊆ Y(ℂ)`, the function `x ↦ f (g x)` on the preimage
`g⁻¹ V ⊆ X(ℂ)` is holomorphic. -/
theorem contMDiff_comp_pointMap (V : Opens (TopCat.of (ComplexPoint Y)))
    (f : OpenHolomorphicFunctions Y e (op V)) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
      (fun x : ((Opens.map (Cup.pointMap g)).obj V : Opens (ComplexPoint X)) =>
        f.1 ⟨Point.map g x.1, x.2⟩) := by
  intro x
  -- the extension of `f` by zero off `V` is holomorphic at every point of `V`
  set F : ComplexPoint Y → ℂ := Function.extend Subtype.val f.1 0
  have hFv : ∀ y : (V : Opens (ComplexPoint Y)), F y.1 = f.1 y := fun y =>
    Subtype.val_injective.extend_apply _ _ y
  have hf : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω
      (fun y : (V : Opens (ComplexPoint Y)) => F y.1) := by
    have h0 : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω f.1 := f.2
    exact h0.congr fun y => hFv y
  have hFx : ContMDiffAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω F (Point.map g x.1) :=
    contMDiffAt_subtype_iff.mp (hf ⟨Point.map g x.1, x.2⟩)
  have hcomp : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (F ∘ Point.map g) x.1 :=
    hFx.comp x.1 ((contMDiff_pointMap (d := d) (e := e) g) x.1)
  have heq : (fun x : ((Opens.map (Cup.pointMap g)).obj V : Opens (ComplexPoint X)) =>
      f.1 ⟨Point.map g x.1, x.2⟩) = fun x => (F ∘ Point.map g) x.1 :=
    funext fun x => (hFv ⟨Point.map g x.1, x.2⟩).symm
  rw [heq]
  exact contMDiffAt_subtype_iff.mpr hcomp

/-- **Pullback of holomorphic functions.** For `g : X ⟶ Y` and an open `V ⊆ Y(ℂ)`, the
`ℂ`-algebra map from holomorphic functions on `V` to holomorphic functions on the preimage
`(Opens.map (Cup.pointMap g)).obj V`, `f ↦ f ∘ Point.map g`. -/
def holomorphicFunctionPullback (V : Opens (TopCat.of (ComplexPoint Y))) :
    OpenHolomorphicFunctions Y e (op V) →ₐ[ℂ]
      OpenHolomorphicFunctions X d (op ((Opens.map (Cup.pointMap g)).obj V)) where
  toFun f := (⟨fun x => f.1 ⟨Point.map g x.1, x.2⟩, contMDiff_comp_pointMap g V f⟩ :
    C^ω⟮𝓘(ℂ, Fin d → ℂ), ((Opens.map (Cup.pointMap g)).obj V : Opens (ComplexPoint X)); ℂ⟯)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The pullback `holomorphicFunctionPullback g V f` takes the value `f (g x)` at `x ∈ g⁻¹ V`. -/
theorem holomorphicFunctionPullback_apply (V : Opens (TopCat.of (ComplexPoint Y)))
    (f : OpenHolomorphicFunctions Y e (op V)) (x : (Opens.map (Cup.pointMap g)).obj V) :
    (holomorphicFunctionPullback (d := d) g V f).1 x = f.1 ⟨Point.map g x.1, x.2⟩ := rfl

/-- Pullback commutes with restriction: for `W ≤ V`, restricting `g^* f` from `g⁻¹ V` to `g⁻¹ W`
equals the pullback of the restriction of `f` to `W`. -/
theorem holomorphicFunctionPullback_restriction {V W : Opens (TopCat.of (ComplexPoint Y))}
    (h : W ≤ V) (f : OpenHolomorphicFunctions Y e (op V)) :
    holomorphicRestrictionAlgHom X d ((Opens.map (Cup.pointMap g)).map (homOfLE h)).op
        (holomorphicFunctionPullback g V f) =
      holomorphicFunctionPullback g W (holomorphicRestrictionAlgHom Y e (homOfLE h).op f) := rfl

/-- **Identity law.** Along `𝟙 X` the pullback is the identity of `OpenHolomorphicFunctions X d
(op V)`; the preimage of `V` along `𝟙 X` is `V` by `rfl`, so no cast appears. -/
theorem holomorphicFunctionPullback_id (V : Opens (TopCat.of (ComplexPoint X))) :
    holomorphicFunctionPullback (𝟙 X) V = AlgHom.id ℂ (OpenHolomorphicFunctions X d (op V)) := rfl

end HodgeLadder
