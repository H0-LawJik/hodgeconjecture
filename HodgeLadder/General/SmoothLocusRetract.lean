module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness at a point passes to a retract

If `σ : Z ⟶ Z'` is a section of `q : Z' ⟶ Z` (so `σ ≫ q = 𝟙 Z`) and `q ≫ f` is smooth at
`σ a` in Mathlib's sense (the stalk map is formally smooth), then `f` is smooth at `a`. The
algebra behind it: formal smoothness passes to a retract, by the lifting property.

## Main results

* `HodgeLadder.formallySmooth_of_retract`: if `r ∘ i = id` and `i ∘ g` is formally smooth, then
  `g` is formally smooth (ring homomorphisms).
* `HodgeLadder.mem_smoothLocus_of_retract`: the scheme form, on Mathlib's
  `Scheme.Hom.smoothLocus`.
* `HodgeLadder.mem_smoothLocus_of_retract_of_comp_eq`: the same with the composite `q ≫ f` named
  as `g`, for callers whose `q` has no finite-presentation instance.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeLadder

universe u

/-- **Formal smoothness passes to a retract.** If `g : R →+* A`, `i : A →+* B` and
`r : B →+* A` satisfy `r ∘ i = id`, and `i ∘ g` is formally smooth, then `g` is formally
smooth. -/
theorem formallySmooth_of_retract {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (g : R →+* A) (i : A →+* B) (r : B →+* A) (h : r.comp i = RingHom.id A)
    (H : (i.comp g).FormallySmooth) : g.FormallySmooth := by
  algebraize [g, i.comp g]
  have hr : ∀ x, r (i x) = x := fun x ↦ congr($h x)
  let i' : A →ₐ[R] B := { i with commutes' := fun _ ↦ rfl }
  let r' : B →ₐ[R] A := { r with commutes' := fun x ↦ hr (g x) }
  have hri : r'.comp i' = AlgHom.id R A := AlgHom.ext hr
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI φ ↦ ?_
  obtain ⟨ψ, hψ⟩ := Algebra.FormallySmooth.comp_surjective R B I hI (φ.comp r')
  refine ⟨ψ.comp i', ?_⟩
  rw [← AlgHom.comp_assoc, hψ, AlgHom.comp_assoc, hri, AlgHom.comp_id]

/-- **Smoothness at a point passes to a retract.** If `σ ≫ q = 𝟙 Z` and `σ a` lies in the
smooth locus of `q ≫ f`, then `a` lies in the smooth locus of `f`. -/
theorem mem_smoothLocus_of_retract {Z Z' B : Scheme} (f : Z ⟶ B)
    [LocallyOfFinitePresentation f]
    (q : Z' ⟶ Z) [LocallyOfFinitePresentation (q ≫ f)] (σ : Z ⟶ Z') (hσ : σ ≫ q = 𝟙 Z) (a : Z)
    (ha : σ a ∈ (q ≫ f).smoothLocus) : a ∈ f.smoothLocus := by
  have e : q (σ a) = a := by rw [← Scheme.Hom.comp_apply, hσ]; rfl
  rw [Scheme.Hom.mem_smoothLocus] at ha ⊢
  rw [Scheme.Hom.stalkMap_comp] at ha
  rw [← e]
  refine formallySmooth_of_retract _ (q.stalkMap (σ a)).hom
    (σ.stalkMap a ≫ (Z.presheaf.stalkCongr (.of_eq e.symm)).hom).hom ?_ ha
  rw [← CommRingCat.hom_comp, ← Category.assoc, ← Scheme.Hom.stalkMap_comp,
    Scheme.Hom.stalkMap_congr_hom _ _ hσ, Scheme.Hom.stalkMap_id]
  erw [Category.comp_id, TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkCongr_hom,
    TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- **Smoothness at a point passes to a retract, composite named.** The form of
`mem_smoothLocus_of_retract` for a morphism `g` equal to `q ≫ f`, so that a caller whose
`q` carries no `LocallyOfFinitePresentation` instance can supply the smooth locus of `g`. -/
theorem mem_smoothLocus_of_retract_of_comp_eq {Z Z' B : Scheme} (f : Z ⟶ B)
    [LocallyOfFinitePresentation f] (q : Z' ⟶ Z) (g : Z' ⟶ B)
    [LocallyOfFinitePresentation g] (hg : q ≫ f = g) (σ : Z ⟶ Z') (hσ : σ ≫ q = 𝟙 Z) (a : Z)
    (ha : σ a ∈ g.smoothLocus) : a ∈ f.smoothLocus := by
  subst hg
  exact mem_smoothLocus_of_retract f q σ hσ a ha

end HodgeLadder
