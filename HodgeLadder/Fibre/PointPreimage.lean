module

public import HodgeLadder.General.ComplexPointProd
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The fibre of a projection over a closed complex point

Rung `prod-fibre-point-preimage`: for `X Y : Over (Spec ℂ)` with `Y` integral and a complex point
`a` of `X` (its underlying point is closed, `isClosed_singleton_underlying`), the preimage of
`closure {a}` under the first projection `X ⨯ Y ⟶ X` is the closure of the image of the generic
point of `Y` under the section `b ↦ (a, b)`, on scheme points. The mirror statement holds for the
second projection. This is the scheme-level hypothesis `hpre` of the track P rungs of
`docs/sketches/smooth-tied-charts.md` at a complex point.

Route. The square formed by the section `s : Y ⟶ X ⨯ Y`, the structure map `Y ⟶ Spec ℂ`, the first
projection and `a` is a pullback: pasted with the product square (`isPullback_prod`) it gives the
square of identities of `Y` over `Spec ℂ` (Mathlib `IsPullback.of_right`). A point `z` of `X ⨯ Y`
over `a` therefore lies in the range of `s` (Mathlib `Scheme.exists_preimage_of_isPullback`), and
that range lies in the closure of the image of the generic point by continuity. Conversely the
preimage of the closed point is closed and contains that image. No sign or normalization enters.

## Main results

* `HodgeLadder.Fibre.preimage_closure_eq_closure_of_isPullback`: general form, for a pullback
  square over a scheme `S` all of whose points map to one closed point
* `HodgeLadder.Fibre.isPullback_prodLift_fst`, `isPullback_prodLift_snd`: the section squares are
  pullbacks
* `HodgeLadder.Fibre.preimage_fst_closure_underlying`, `preimage_snd_closure_underlying`
* `HodgeLadder.Fibre.isClosed_singleton_underlying`: every complex point is closed
* `HodgeLadder.Fibre.preimage_fst_closure_point`, `preimage_snd_closure_point`: the same with no
  closedness hypothesis

Positive-dimensional `Z` (where the irreducibility of `Z × Y` enters) is not covered.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Topology AlgebraicGeometry

namespace HodgeLadder.Fibre

open HodgeLadder.ComplexPointProd

/-- In a pullback square `B ⟶ P`, `B ⟶ S`, `q : P ⟶ X`, `a : S ⟶ X` of schemes with `B`
irreducible, if `a` sends every point of `S` to a closed point `x`, then `q⁻¹ closure {x}` is the
closure of the image of the generic point of `B`. General lemma kept local (decision 0011). -/
theorem preimage_closure_eq_closure_of_isPullback {B P X S : Scheme} [IrreducibleSpace B]
    {s : B ⟶ P} {c : B ⟶ S} {q : P ⟶ X} {a : S ⟶ X} (h : IsPullback s c q a) (x : X)
    (hx : IsClosed ({x} : Set X)) (ha : ∀ t, a t = x) :
    ⇑q ⁻¹' closure {x} = closure {s (genericPoint B)} := by
  rw [hx.closure_eq]
  have hs : q (s (genericPoint B)) = x := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply, ha]
  refine subset_antisymm (fun z hz => ?_) ?_
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback h z (c (genericPoint B))
      (by rw [ha]; exact hz)
    rw [← hp]
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes p).map s.continuous)
  · exact closure_minimal (Set.singleton_subset_iff.mpr hs) (hx.preimage q.continuous)

variable {X Y : Over (Spec ↧ℂ)}

/-- The section `b ↦ (a, b)` of the second projection, the structure map of `Y`, the first
projection and the complex point `a` form a pullback square of schemes. -/
theorem isPullback_prodLift_fst (a : ComplexPoint X) :
    IsPullback (prod.lift ((Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ a) (𝟙 Y)).left
      Y.hom (prod.fst : X ⨯ Y ⟶ X).left a.left := by
  have h₁ : (prod.lift ((Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ a) (𝟙 Y)).left ≫
      (prod.snd : X ⨯ Y ⟶ Y).left = 𝟙 Y.left := by
    rw [← Over.comp_left, prod.lift_snd]
    rfl
  have h₂ : a.left ≫ X.hom = 𝟙 _ := Over.w a
  refine IsPullback.of_right (h₁₂ := (prod.snd : X ⨯ Y ⟶ Y).left) (h₂₂ := X.hom) ?_ ?_
    (isPullback_prod X Y).flip
  · rw [h₁, h₂]
    exact IsPullback.id_horiz Y.hom
  · rw [← Over.comp_left, prod.lift_fst]
    rfl

/-- The section `a ↦ (a, b)` of the first projection, the structure map of `X`, the second
projection and the complex point `b` form a pullback square of schemes. -/
theorem isPullback_prodLift_snd (b : ComplexPoint Y) :
    IsPullback (prod.lift (𝟙 X) ((Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ b)).left
      X.hom (prod.snd : X ⨯ Y ⟶ Y).left b.left := by
  have h₁ : (prod.lift (𝟙 X) ((Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ b)).left ≫
      (prod.fst : X ⨯ Y ⟶ X).left = 𝟙 X.left := by
    rw [← Over.comp_left, prod.lift_fst]
    rfl
  have h₂ : b.left ≫ Y.hom = 𝟙 _ := Over.w b
  refine IsPullback.of_right (h₁₂ := (prod.fst : X ⨯ Y ⟶ X).left) (h₂₂ := Y.hom) ?_ ?_
    (isPullback_prod X Y)
  · rw [h₁, h₂]
    exact IsPullback.id_horiz X.hom
  · rw [← Over.comp_left, prod.lift_snd]
    rfl

/-- The fibre of the first projection `X ⨯ Y ⟶ X` over a closed complex point `a` is the closure
of the image of the generic point of `Y` under the section `b ↦ (a, b)`, on scheme points. -/
theorem preimage_fst_closure_underlying {X Y : Over (Spec ↧ℂ)} [IsIntegral Y.left]
    (a : ComplexPoint X) (ha : IsClosed ({a.underlying} : Set X.left)) :
    ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {a.underlying} =
      closure {(prod.lift ((Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ a)
        (𝟙 Y)).left (genericPoint Y.left)} :=
  preimage_closure_eq_closure_of_isPullback (isPullback_prodLift_fst a) _ ha
    (fun t => by
      obtain rfl := Subsingleton.elim t (IsLocalRing.closedPoint ℂ)
      rfl)

/-- The fibre of the second projection `X ⨯ Y ⟶ Y` over a closed complex point `b` is the closure
of the image of the generic point of `X` under the section `a ↦ (a, b)`, on scheme points. -/
theorem preimage_snd_closure_underlying {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    (b : ComplexPoint Y) (hb : IsClosed ({b.underlying} : Set Y.left)) :
    ⇑(prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' closure {b.underlying} =
      closure {((prod.lift (𝟙 X) ((Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ b)).left
        (genericPoint X.left))} :=
  preimage_closure_eq_closure_of_isPullback (isPullback_prodLift_snd b) _ hb
    (fun t => by
      obtain rfl := Subsingleton.elim t (IsLocalRing.closedPoint ℂ)
      rfl)

/-- Every complex point of a scheme over `Spec ℂ` is closed: `a.left` is a section of `X.hom` over
the one-point scheme `Spec ℂ`, hence a closed immersion (Mathlib
`isClosedImmersion_of_comp_eq_id`), whose range is `{a.underlying}`. -/
theorem isClosed_singleton_underlying {X : Over (Spec ↧ℂ)} (a : ComplexPoint X) :
    IsClosed ({a.underlying} : Set X.left) := by
  have : IsClosedImmersion a.left := isClosedImmersion_of_comp_eq_id X.hom a.left (Over.w a)
  convert a.left.isClosedEmbedding.isClosed_range
  ext z
  constructor
  · rintro rfl
    exact ⟨IsLocalRing.closedPoint ℂ, rfl⟩
  · rintro ⟨p, rfl⟩
    obtain rfl := Subsingleton.elim (α := Spec ↧ℂ) p (IsLocalRing.closedPoint ℂ)
    rfl

/-- `preimage_fst_closure_underlying` with no closedness hypothesis: the fibre of the first
projection over any complex point `a`. -/
theorem preimage_fst_closure_point {X Y : Over (Spec ↧ℂ)} [IsIntegral Y.left]
    (a : ComplexPoint X) :
    ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {a.underlying} =
      closure {(prod.lift ((Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ a)
        (𝟙 Y)).left (genericPoint Y.left)} :=
  preimage_fst_closure_underlying a (isClosed_singleton_underlying a)

/-- `preimage_snd_closure_underlying` with no closedness hypothesis: the fibre of the second
projection over any complex point `b`. -/
theorem preimage_snd_closure_point {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    (b : ComplexPoint Y) :
    ⇑(prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' closure {b.underlying} =
      closure {((prod.lift (𝟙 X) ((Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ b)).left
        (genericPoint X.left))} :=
  preimage_snd_closure_underlying b (isClosed_singleton_underlying b)

end HodgeLadder.Fibre
