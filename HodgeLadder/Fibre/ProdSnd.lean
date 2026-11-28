module

public import HodgeLadder.Fibre.Prod
public import HodgeLadder.Fibre.Iso
public import HodgeLadder.Pullback.Functorial

/-!
# Cycle classes pull back exactly along the second projection of a product

Rung `fibre-class-pullback-prod-snd` (ST7 of sketch `docs/sketches/smooth-tied-charts.md`; red
team `docs/sketches/smooth-tied-charts.redteam.md`, findings 9 and 16, change 4, and
`docs/sketches/fibre-class-pullback-iso.redteam.md`, finding 8). Let `X`, `Y` be smooth integral
projective varieties over `ℂ` with `X ⨯ Y` integral, `W = closure {w} ⊆ Y` of codimension `p` and
`W' = closure {x'} ⊆ X ⨯ Y` with `pr₂⁻¹ closure {w} = closure {x'}` on scheme points. Then
`pr₂^*[W] = [W']` in `H^{2p}((X ⨯ Y)(ℂ); ℚ)`.

Proof. Let `σ = prod.braiding X Y : X ⨯ Y ≅ Y ⨯ X`, so `pr₂ = σ ≫ pr₁` (Mathlib's
`prod.braiding_hom`, `σ.hom = prod.lift prod.snd prod.fst`, and `prod.lift_fst`), and let
`t = σ x'`. Then

* `Y ⨯ X` is integral: it is nonempty and `σ⁻¹` is an open immersion into the integral
  `X ⨯ Y` (Mathlib `isIntegral_of_isOpenImmersion`; red team change 4);
* `coheight t = coheight x' = p` (`coheight_inv_left` for `σ.symm`);
* `σ⁻¹ closure {t} = closure {x'}` (`preimage_closure_singleton_of_iso`);
* `pr₁⁻¹ closure {w} = closure {t}` on `Y ⨯ X`: both sides pull back along the bijection `σ` to
  `pr₂⁻¹ closure {w} = closure {x'}`, and preimage along a surjection is injective.

`Pullback.pullbackCoh_comp` (rung `pullback-functorial`) splits `pr₂^*` as `σ^* ∘ pr₁^*`, rung
`fibre-class-pullback-prod` gives `pr₁^*[W] = [closure {t}]` on `Y ⨯ X`, and rung
`fibre-class-pullback-iso` gives `σ^*[closure {t}] = [W']`.

Signs. The identity is exact, sign `+`, with no scalar: it is a composite of the two exact
identities of ST5 and ST6 and the exact functoriality `pullbackCoh_comp`.

## Main results

* `HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_prodSnd`
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.Cup

namespace HodgeLadder.Fibre

/-- **Rung `fibre-class-pullback-prod-snd` (ST7).** For smooth integral projective `X`, `Y` over
`ℂ` with integral product, `W = closure {w}` of codimension `p` in `Y` and `W' = closure {x'}`
with `pr₂⁻¹ closure {w} = closure {x'}` on scheme points, `pr₂^*[W] = [W']` in
`H^{2p}((X ⨯ Y)(ℂ); ℚ)`. Exact, sign `+`, no scalar: `pr₂ = σ ≫ pr₁` for the braiding
`σ : X ⨯ Y ≅ Y ⨯ X`, then ST5 on `Y ⨯ X` at `σ x'` and ST6 for `σ`. No binder
`[IsIntegral (Y ⨯ X).left]`; it is derived from `[IsIntegral (X ⨯ Y).left]`. -/
theorem pullbackCoh_cycleComponentSheafClass_prodSnd {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral (X ⨯ Y).left] (w : Y.left) (x' : (X ⨯ Y).left) {p : ℕ}
    (hw : Order.coheight w = p) (hx' : Order.coheight x' = p)
    (hpre : ⇑(prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' closure {w} = closure {x'}) :
    pullbackCoh (prod.snd : X ⨯ Y ⟶ Y) (2 * p) (cycleComponentSheafClass Y w hw) =
      cycleComponentSheafClass (X ⨯ Y) x' hx' := by
  have : IsIntegral (Y ⨯ X).left := by
    have : Nonempty (Y ⨯ X).left :=
      ⟨(prod.braiding Y X).inv.left (Nonempty.some (inferInstance : Nonempty (X ⨯ Y).left))⟩
    exact isIntegral_of_isOpenImmersion (prod.braiding Y X).hom.left
  let σ : X ⨯ Y ≅ Y ⨯ X := prod.braiding X Y
  have hinv' : ∀ z, σ.inv.left (σ.hom.left z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, σ.hom_inv_id]; rfl
  have hsurj : Function.Surjective σ.hom.left := fun z => ⟨σ.inv.left z, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, σ.inv_hom_id]; rfl⟩
  have hsnd : (prod.snd : X ⨯ Y ⟶ Y) = σ.hom ≫ prod.fst := by simp [σ]
  have ht : Order.coheight (σ.hom.left x') = p := (coheight_inv_left σ.symm x').trans hx'
  have hσpre : ⇑σ.hom.left ⁻¹' closure {σ.hom.left x'} = closure {x'} := by
    rw [preimage_closure_singleton_of_iso σ, hinv']
  have hpre₁ : ⇑(prod.fst : Y ⨯ X ⟶ Y).left ⁻¹' closure {w} = closure {σ.hom.left x'} := by
    apply Set.preimage_injective.mpr hsurj
    rw [hσpre, ← hpre, ← Set.preimage_comp, hsnd]
    rfl
  rw [hsnd, Pullback.pullbackCoh_comp, pullbackCoh_cycleComponentSheafClass_prodFst w _ hw ht hpre₁,
    pullbackCoh_cycleComponentSheafClass_of_iso σ _ x' ht hx' hσpre]

end HodgeLadder.Fibre
