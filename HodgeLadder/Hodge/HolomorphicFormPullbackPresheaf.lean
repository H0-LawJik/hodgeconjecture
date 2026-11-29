module

public import HodgeLadder.Hodge.HolomorphicFormChainRule
public import HodgeLadder.Hodge.WedgePresheaf
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.AnalyticDifferentialForms

/-!
# Pullback of holomorphic forms on the presheaf level

For `g : X ⟶ Y` between smooth complex schemes of relative dimensions `d` and `e` and an open
`V ⊆ Y(ℂ)`, upstream's holomorphic `p`-forms on `V` are Kähler forms of `𝒪(V)` modulo
`chartEvaluationKernel`. The map `Algebra.DeRham.map (holomorphicFunctionPullback g V) p` carries
that kernel into the kernel over the preimage `(Opens.map (Cup.pointMap g)).obj V`
(`map_holomorphicFunctionPullback_mem_chartEvaluationKernel`, sub-rung H2), so it descends to
`HolomorphicForm`. This is sub-rung H3 of `holomorphic-form-pullback`.

## Main definitions

* `HodgeLadder.holomorphicFormPullback g V p`: the `ℂ`-linear pullback
  `HolomorphicForm Y e (op V) p →ₗ[ℂ] HolomorphicForm X d (op g⁻¹V) p`.
* `HodgeLadder.holomorphicDeRhamPresheafPullback g p`: the morphism of presheaves
  `holomorphicDeRhamPresheaf Y e p ⟶ g_* holomorphicDeRhamPresheaf X d p`.

## Main results

* `HodgeLadder.holomorphicFormPullback_mk`: on representatives, `Algebra.DeRham.map` (`rfl`).
* `HodgeLadder.formRestriction_map_holomorphicFunctionPullback`: the restriction square on
  Kähler forms, by `Algebra.DeRham.mk_induction` and H1's `holomorphicFunctionPullback_restriction`.
* `HodgeLadder.holomorphicFormPullback_restriction`, `_differential`, `_ofConstant`, `_wedge`:
  the pullback commutes exactly with restriction, the exterior derivative, the unit and the
  wedge; no sign enters. `_ofFunction`: a function read as a zero-form pulls back to the
  pulled-back function.
* `HodgeLadder.holomorphicDeRhamPresheafPullback_app`: its component at `V` (`rfl`).
* `HodgeLadder.holomorphicFormPullback_eq_restriction`: along a morphism `X ⟶ X` fixing every
  complex point, the pullback is restriction from `V` to `g⁻¹ V`.
* `HodgeLadder.holomorphicFormPullback_id`: the identity law, the case `g = 𝟙 X`.

The identity law is stated in restriction form. A statement `holomorphicFormPullback (𝟙 X) V p =
LinearMap.id` sets a form over the preimage of `V` along `𝟙 X` against one over `V`; the
comparison of their `Algebra ℂ` instances times out in elaboration (red team
`docs/sketches/holomorphic-form-chain-rule.redteam.md`, finding 6). At chart level the identity
law is `chartEvaluation_map_holomorphicFunctionPullback_id_left` (H2); the restriction form below
replaces it on the quotient.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeLadder

section Pullback

variable {X Y : Over (Spec ↧ℂ)} (g : X ⟶ Y) {d e : ℕ}
  [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]

/-- **Pullback of holomorphic forms.** For `g : X ⟶ Y` and an open `V ⊆ Y(ℂ)`, the `ℂ`-linear map
from holomorphic `p`-forms on `V` to holomorphic `p`-forms on the preimage
`(Opens.map (Cup.pointMap g)).obj V`, induced by `Algebra.DeRham.map` along
`holomorphicFunctionPullback g V` on representatives. -/
def holomorphicFormPullback (V : Opens (TopCat.of (ComplexPoint Y))) (p : ℕ) :
    HolomorphicForm Y e (op V) p →ₗ[ℂ]
      HolomorphicForm X d (op ((Opens.map (Cup.pointMap g)).obj V)) p :=
  (chartEvaluationKernel Y e (op V) p).liftQ
    ((chartEvaluationKernel X d (op ((Opens.map (Cup.pointMap g)).obj V)) p).mkQ.comp
      (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p)) (by
        intro θ hθ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact map_holomorphicFunctionPullback_mem_chartEvaluationKernel g V p hθ)

/-- On representatives, the pullback of the class of `θ` is the class of
`Algebra.DeRham.map (holomorphicFunctionPullback g V) p θ`. -/
theorem holomorphicFormPullback_mk (V : Opens (TopCat.of (ComplexPoint Y))) (p : ℕ)
    (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions Y e (op V)) p) :
    holomorphicFormPullback (d := d) g V p (Submodule.Quotient.mk θ) =
      Submodule.Quotient.mk (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p θ) := rfl

/-- Pullback of Kähler forms commutes with restriction: for `W ≤ V`, `formRestriction` from
`g⁻¹ V` to `g⁻¹ W` after the pullback along `V` equals the pullback along `W` after
`formRestriction` from `V` to `W`. -/
theorem formRestriction_map_holomorphicFunctionPullback
    {V W : Opens (TopCat.of (ComplexPoint Y))} (h : W ≤ V) (p : ℕ)
    (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions Y e (op V)) p) :
    formRestriction X d ((Opens.map (Cup.pointMap g)).map (homOfLE h)).op p
        (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p θ) =
      Algebra.DeRham.map ℂ (holomorphicFunctionPullback g W) p
        (formRestriction Y e (homOfLE h).op p θ) := by
  induction θ using Algebra.DeRham.mk_induction with
  | mk a₀ v =>
      rw [formRestriction_mk, Algebra.DeRham.map_mk, Algebra.DeRham.map_mk, formRestriction_mk]
      rfl
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]

/-- **Naturality under restriction.** For `W ≤ V`, restricting `g^* a` from `g⁻¹ V` to `g⁻¹ W`
equals the pullback of the restriction of `a` to `W`. -/
theorem holomorphicFormPullback_restriction {V W : Opens (TopCat.of (ComplexPoint Y))}
    (h : W ≤ V) (p : ℕ) (a : HolomorphicForm Y e (op V) p) :
    holomorphicFormRestriction X d ((Opens.map (Cup.pointMap g)).map (homOfLE h)).op p
        (holomorphicFormPullback g V p a) =
      holomorphicFormPullback g W p (holomorphicFormRestriction Y e (homOfLE h).op p a) := by
  induction a using Submodule.Quotient.induction_on with | _ θ => ?_
  exact congrArg Submodule.Quotient.mk (formRestriction_map_holomorphicFunctionPullback g h p θ)

/-- **Compatibility with the exterior derivative.** `d (g^* a) = g^* (d a)`, exactly. -/
theorem holomorphicFormPullback_differential (V : Opens (TopCat.of (ComplexPoint Y))) (p : ℕ)
    (a : HolomorphicForm Y e (op V) p) :
    holomorphicFormDifferential X d (op ((Opens.map (Cup.pointMap g)).obj V)) p
        (holomorphicFormPullback g V p a) =
      holomorphicFormPullback g V (p + 1) (holomorphicFormDifferential Y e (op V) p a) := by
  obtain ⟨θ, rfl⟩ := Submodule.mkQ_surjective _ a
  change Submodule.Quotient.mk (Algebra.DeRham.differential ℂ _ p
      (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p θ)) =
    Submodule.Quotient.mk (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) (p + 1)
      (Algebra.DeRham.differential ℂ _ p θ))
  rw [Algebra.DeRham.map_differential]

/-- **Compatibility with the unit.** The pullback of the constant zero-form `c` is the constant
zero-form `c`. -/
theorem holomorphicFormPullback_ofConstant (V : Opens (TopCat.of (ComplexPoint Y))) (c : ℂ) :
    holomorphicFormPullback (d := d) g V 0 (holomorphicFormOfConstant Y e (op V) c) =
      holomorphicFormOfConstant X d (op ((Opens.map (Cup.pointMap g)).obj V)) c := by
  change Submodule.Quotient.mk (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) 0
      (Algebra.DeRham.ofConstant ℂ _ c)) = Submodule.Quotient.mk (Algebra.DeRham.ofConstant ℂ _ c)
  rw [Algebra.DeRham.map_ofConstant]

/-- A function, read as a zero-form, pulls back to the pulled-back function read as a
zero-form. -/
theorem holomorphicFormPullback_ofFunction (V : Opens (TopCat.of (ComplexPoint Y)))
    (f : OpenHolomorphicFunctions Y e (op V)) :
    holomorphicFormPullback (d := d) g V 0
        (Submodule.Quotient.mk (Algebra.DeRham.ofFunction ℂ _ f)) =
      Submodule.Quotient.mk
        (Algebra.DeRham.ofFunction ℂ _ (holomorphicFunctionPullback (d := d) g V f)) :=
  congrArg Submodule.Quotient.mk
    (Algebra.DeRham.map_ofFunction ℂ (holomorphicFunctionPullback (d := d) g V) f)

/-- **Compatibility with the wedge.** `g^* (a ∧ b) = g^* a ∧ g^* b`, exactly, with no sign. -/
theorem holomorphicFormPullback_wedge (V : Opens (TopCat.of (ComplexPoint Y))) {p q : ℕ}
    (a : HolomorphicForm Y e (op V) p) (b : HolomorphicForm Y e (op V) q) :
    holomorphicFormPullback (d := d) g V (p + q) (holomorphicWedge Y e (op V) p q a b) =
      holomorphicWedge X d (op ((Opens.map (Cup.pointMap g)).obj V)) p q
        (holomorphicFormPullback g V p a) (holomorphicFormPullback g V q b) := by
  induction a using Submodule.Quotient.induction_on with | _ θ => ?_
  induction b using Submodule.Quotient.induction_on with | _ η => ?_
  exact (congrArg (holomorphicFormPullback (d := d) g V (p + q)) (holomorphicWedge_mk θ η)).trans
    (congrArg Submodule.Quotient.mk (map_formWedge (holomorphicFunctionPullback (d := d) g V) θ η))

/-- **The presheaf morphism.** The pullbacks `holomorphicFormPullback g V p`, for all opens
`V ⊆ Y(ℂ)`, form a morphism from `holomorphicDeRhamPresheaf Y e p` to the pushforward along
`Cup.pointMap g` of `holomorphicDeRhamPresheaf X d p`. -/
def holomorphicDeRhamPresheafPullback (p : ℕ) :
    holomorphicDeRhamPresheaf Y e p ⟶
      (TopCat.Presheaf.pushforward AddCommGrpCat (Cup.pointMap g)).obj
        (holomorphicDeRhamPresheaf X d p) where
  app V := AddCommGrpCat.ofHom (holomorphicFormPullback g V.unop p).toAddMonoidHom
  naturality U V i := by
    apply AddCommGrpCat.hom_ext
    ext a
    exact (holomorphicFormPullback_restriction g (leOfHom i.unop) p a).symm

/-- The component of `holomorphicDeRhamPresheafPullback g p` at `V` is
`holomorphicFormPullback g V p`. -/
theorem holomorphicDeRhamPresheafPullback_app (p : ℕ) (V : Opens (TopCat.of (ComplexPoint Y))) :
    (holomorphicDeRhamPresheafPullback (d := d) (e := e) g p).app (op V) =
      AddCommGrpCat.ofHom (holomorphicFormPullback g V p).toAddMonoidHom := rfl

end Pullback

section Identity

variable {X : Over (Spec ↧ℂ)} {d : ℕ} [SmoothOfRelativeDimension d X.hom]

/-- A morphism `g : X ⟶ X` that fixes every complex point has `g⁻¹ V ≤ V`. -/
theorem pointMap_preimage_le {g : X ⟶ X} (hg : ∀ x, Point.map g x = x)
    (V : Opens (TopCat.of (ComplexPoint X))) : (Opens.map (Cup.pointMap g)).obj V ≤ V :=
  fun x hx => by
    have : Point.map g x ∈ (V : Set (ComplexPoint X)) := hx
    rwa [hg x] at this

/-- Pullback of functions along a morphism fixing every complex point is restriction. -/
theorem holomorphicFunctionPullback_eq_restriction {g : X ⟶ X}
    (hg : ∀ x, Point.map g x = x) (V : Opens (TopCat.of (ComplexPoint X))) :
    holomorphicFunctionPullback (d := d) (e := d) g V =
      holomorphicRestrictionAlgHom X d (homOfLE (pointMap_preimage_le hg V)).op := by
  apply AlgHom.ext
  intro f
  apply ContMDiffMap.ext
  intro x
  exact congrArg f.1 (Subtype.ext (hg x.1))

/-- Pullback of Kähler forms along a morphism fixing every complex point is restriction. -/
theorem map_holomorphicFunctionPullback_eq_formRestriction {g : X ⟶ X}
    (hg : ∀ x, Point.map g x = x) (V : Opens (TopCat.of (ComplexPoint X))) (p : ℕ) :
    Algebra.DeRham.map ℂ (holomorphicFunctionPullback (d := d) (e := d) g V) p =
      formRestriction X d (homOfLE (pointMap_preimage_le hg V)).op p := by
  rw [formRestriction, holomorphicFunctionPullback_eq_restriction hg V]

/-- Pullback of holomorphic forms along a morphism fixing every complex point is
restriction. -/
theorem holomorphicFormPullback_eq_restriction {g : X ⟶ X}
    (hg : ∀ x, Point.map g x = x) (V : Opens (TopCat.of (ComplexPoint X))) (p : ℕ) :
    holomorphicFormPullback (d := d) (e := d) g V p =
      holomorphicFormRestriction X d (homOfLE (pointMap_preimage_le hg V)).op p := by
  apply Submodule.linearMap_qext
  unfold holomorphicFormPullback holomorphicFormRestriction
  rw [Submodule.liftQ_mkQ, Submodule.liftQ_mkQ,
    map_holomorphicFunctionPullback_eq_formRestriction hg V]

/-- **Identity law.** Along `𝟙 X`, pullback of holomorphic forms is restriction from `V` to
its preimage along the identity, which is `V` as a set. -/
theorem holomorphicFormPullback_id (V : Opens (TopCat.of (ComplexPoint X))) (p : ℕ) :
    holomorphicFormPullback (d := d) (e := d) (𝟙 X) V p =
      holomorphicFormRestriction X d
        (homOfLE (pointMap_preimage_le (g := 𝟙 X) (fun x => Point.map_id x) V)).op p :=
  holomorphicFormPullback_eq_restriction (fun x => Point.map_id x) V p

end Identity

end HodgeLadder
