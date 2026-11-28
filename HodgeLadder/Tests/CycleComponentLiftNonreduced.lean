module

public import HodgeLadder.General.CycleComponentLift
public import Mathlib.Algebra.DualNumber

/-!
# The reduced hypothesis of `exists_lift_cycleComponentι` is needed

On `T = Spec ℂ[ε]` (`DualNumber ℂ`) the scheme has a single point `t`, so the identity of `T`
has range in `closure {t}`. It does not factor through `cycleComponentι T t`: a lift `l` with
`l ≫ ι = 𝟙` makes `ι` a split epimorphism and a monomorphism, hence an isomorphism, so `T` would
be reduced as upstream's `cycleComponent T t` is, while `ε * ε = 0` and `ε ≠ 0`.

The test guards the reduced structure of upstream's `cycleComponent` against drift between pins,
and shows that `[IsReduced W]` in `HodgeLadder.exists_lift_cycleComponentι` is used (red team of
`cycle-component-lift`, finding 3).

## Main results

* `HodgeLadder.Tests.not_exists_lift_cycleComponentι_dualNumber`
* `HodgeLadder.Tests.mem_prime_dualNumber_iff`, `subsingleton_primeSpectrum_dualNumber`: the only
  prime of `ℂ[ε]` is the kernel of `TrivSqZeroExt.fst`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry DualNumber

namespace HodgeLadder.Tests

/-- Every prime of `ℂ[ε]` is the kernel of `TrivSqZeroExt.fst`. -/
theorem mem_prime_dualNumber_iff (p : PrimeSpectrum (DualNumber ℂ)) (x : DualNumber ℂ) :
    x ∈ p.asIdeal ↔ x.fst = 0 := by
  constructor
  · intro hx
    by_contra h
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)))
  · intro hx
    have hε : (ε : DualNumber ℂ) ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem 2 (by rw [sq, eps_mul_eps]; exact p.asIdeal.zero_mem)
    have : x = TrivSqZeroExt.inl x.snd * (ε : DualNumber ℂ) := by
      ext
      · simpa using hx
      · simp
    rw [this]
    exact p.asIdeal.mul_mem_left _ hε

/-- `Spec ℂ[ε]` has a single point. -/
theorem subsingleton_primeSpectrum_dualNumber : Subsingleton (PrimeSpectrum (DualNumber ℂ)) :=
  ⟨fun p q => PrimeSpectrum.ext (Ideal.ext fun x => by
    rw [mem_prime_dualNumber_iff, mem_prime_dualNumber_iff])⟩

/-- **A nonreduced source need not lift.** On `T = Spec ℂ[ε]` the identity has range in
`closure {t}` for the only point `t`, and does not factor through `cycleComponentι T t`. -/
theorem not_exists_lift_cycleComponentι_dualNumber :
    ∃ (T : Scheme.{0}) (t : T), Set.range (𝟙 T : T ⟶ T) ⊆ closure {t} ∧
      ¬ ∃ l : T ⟶ cycleComponent T t, l ≫ cycleComponentι T t = 𝟙 T := by
  let T : Scheme.{0} := Spec (CommRingCat.of (DualNumber ℂ))
  have hT : Subsingleton T := subsingleton_primeSpectrum_dualNumber
  obtain ⟨t⟩ : Nonempty T := inferInstanceAs (Nonempty (PrimeSpectrum (DualNumber ℂ)))
  refine ⟨T, t, fun x _ => ?_, ?_⟩
  · rw [Subsingleton.elim x t]
    exact subset_closure rfl
  · rintro ⟨l, hl⟩
    have : IsSplitEpi (cycleComponentι T t) := ⟨⟨l, hl⟩⟩
    have : IsIso (cycleComponentι T t) := isIso_of_mono_of_isSplitEpi _
    have : IsReduced T := isReduced_of_isOpenImmersion (inv (cycleComponentι T t))
    have hR : _root_.IsReduced (DualNumber ℂ) := (affine_isReduced_iff _).mp this
    have h0 : (ε : DualNumber ℂ) = 0 :=
      hR.eq_zero _ ⟨2, by rw [sq, eps_mul_eps]⟩
    have h1 := congrArg TrivSqZeroExt.snd h0
    simp at h1

end HodgeLadder.Tests
