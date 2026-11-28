module

public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Lifting a morphism through a cycle component

Upstream's `AlgebraicGeometry.cycleComponent T t` is the closed subscheme of `T` cut out by the
vanishing ideal of `closure {t}`, with closed immersion `cycleComponentι T t`. A morphism
`f : W ⟶ T` from a reduced scheme whose range lies in `closure {t}` factors through it.

The proof checks that the vanishing ideal of a closed set `Z` lies in the kernel of `f` whenever
`Set.range f ⊆ Z` and `W` is reduced: a section `a` over an affine open `U` that vanishes at every
prime of `Spec Γ(T, U)` over `Z` pulls back to a section of `W` whose basic open is empty, hence
to zero. Mathlib's `IsClosedImmersion.lift` then gives the factorization. No quasi-compactness of
`f` is used.

## Main results

* `HodgeLadder.vanishingIdeal_le_ker_of_range_subset`: the kernel inclusion.
* `HodgeLadder.exists_lift_cycleComponentι`: the lift of a morphism from a reduced scheme with
  range in `closure {t}`.
* `HodgeLadder.existsUnique_lift_cycleComponentι`: the lift is unique, `cycleComponentι T t` being
  a monomorphism.
* `HodgeLadder.exists_cycleComponent_lift`: a morphism mapping `closure {s}` into `closure {t}`
  restricts to the cycle components.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeLadder

/-- **The vanishing ideal of a closed set lies in the kernel of a morphism from a reduced scheme
whose range lies in that set.** -/
theorem vanishingIdeal_le_ker_of_range_subset {W T : Scheme} [IsReduced W] (f : W ⟶ T)
    (Z : TopologicalSpace.Closeds T) (h : Set.range f ⊆ Z) :
    Scheme.IdealSheafData.vanishingIdeal Z ≤ f.ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U a ha => ?_
  rw [RingHom.mem_ker]
  apply eq_zero_of_basicOpen_eq_bot
  rw [← Scheme.preimage_basicOpen, eq_bot_iff]
  intro w hw
  obtain ⟨p, hp⟩ : f w ∈ Set.range U.2.fromSpec := by
    rw [U.2.range_fromSpec]
    exact T.basicOpen_le a hw
  have hpZ : p ∈ U.2.fromSpec ⁻¹' (Z : Set T) := by
    rw [Set.mem_preimage, hp]
    exact h ⟨w, rfl⟩
  have hpa : p ∈ U.2.fromSpec ⁻¹ᵁ T.basicOpen a := by
    change U.2.fromSpec p ∈ T.basicOpen a
    rw [hp]
    exact hw
  rw [U.2.fromSpec_preimage_basicOpen] at hpa
  simp only [Scheme.IdealSheafData.vanishingIdeal_ideal] at ha
  exact hpa ((PrimeSpectrum.mem_vanishingIdeal _ _).mp ha p hpZ)

/-- **A morphism from a reduced scheme with range in `closure {t}` factors through the cycle
component `cycleComponentι T t`.** -/
theorem exists_lift_cycleComponentι {W T : Scheme} [IsReduced W] (f : W ⟶ T) (t : T)
    (h : Set.range f ⊆ closure {t}) :
    ∃ l : W ⟶ cycleComponent T t, l ≫ cycleComponentι T t = f := by
  have hker : (cycleComponentι T t).ker ≤ f.ker := by
    change (Scheme.IdealSheafData.vanishingIdeal _).subschemeι.ker ≤ _
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact vanishingIdeal_le_ker_of_range_subset f _ h
  exact ⟨IsClosedImmersion.lift _ f hker, IsClosedImmersion.lift_fac _ _ _⟩

/-- **The lift through the cycle component is unique:** a morphism from a reduced scheme with
range in `closure {t}` has exactly one lift through `cycleComponentι T t`, a monomorphism. -/
theorem existsUnique_lift_cycleComponentι {W T : Scheme} [IsReduced W] (f : W ⟶ T) (t : T)
    (h : Set.range f ⊆ closure {t}) :
    ∃! l : W ⟶ cycleComponent T t, l ≫ cycleComponentι T t = f := by
  obtain ⟨l, hl⟩ := exists_lift_cycleComponentι f t h
  exact ⟨l, hl, fun l' hl' => (cancel_mono (cycleComponentι T t)).mp (hl'.trans hl.symm)⟩

/-- **A morphism mapping `closure {s}` into `closure {t}` restricts to the cycle components:**
there is `l : cycleComponent S s ⟶ cycleComponent T t` with `l ≫ ι_t = ι_s ≫ f`. -/
theorem exists_cycleComponent_lift {S T : Scheme} (f : S ⟶ T) (s : S) (t : T)
    (h : ⇑f '' closure {s} ⊆ closure {t}) :
    ∃ l : cycleComponent S s ⟶ cycleComponent T t,
      l ≫ cycleComponentι T t = cycleComponentι S s ≫ f := by
  refine exists_lift_cycleComponentι _ t ?_
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, range_cycleComponentι]
  exact h

end HodgeLadder
