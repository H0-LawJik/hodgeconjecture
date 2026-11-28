module

public import HodgeLadder.General.SmoothLocusRetract
public import Mathlib.Analysis.Complex.Basic

/-!
# The retract lemma on a ring that is not formally smooth

`ℂ[X] ⧸ (X²)` is not formally smooth over `ℂ[X]`: the structure map is surjective and its kernel
`(X²)` is not idempotent. By `HodgeLadder.formallySmooth_of_retract`, no ring `B` that retracts
onto `ℂ[X] ⧸ (X²)` is formally smooth over `ℂ[X]` through the retract; the instance
`B = (ℂ[X] ⧸ (X²))[Y]` with evaluation at `0` is the first test of the retract direction on an
object that is not formally smooth.

## Main results

* `HodgeLadder.Tests.not_formallySmooth_dualNumbers`
* `HodgeLadder.Tests.not_formallySmooth_of_retract_dualNumbers`
* `HodgeLadder.Tests.not_formallySmooth_polynomial_dualNumbers`
-/

@[expose] public section

open Polynomial

namespace HodgeLadder.Tests

/-- The ring `ℂ[X] ⧸ (X²)`, an algebra over `ℂ[X]` by the quotient map. -/
abbrev DualNumbersX : Type := ℂ[X] ⧸ Ideal.span {(X : ℂ[X]) ^ 2}

/-- **`ℂ[X] ⧸ (X²)` is not formally smooth over `ℂ[X]`.** -/
theorem not_formallySmooth_dualNumbers : ¬ (algebraMap ℂ[X] DualNumbersX).FormallySmooth := by
  rw [RingHom.formallySmooth_algebraMap,
    Algebra.FormallySmooth.iff_of_surjective Ideal.Quotient.mk_surjective,
    Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
  intro h
  have hX : (X : ℂ[X]) ^ 2 ∈ Ideal.span {(X : ℂ[X]) ^ 2} := Ideal.subset_span rfl
  rw [← h.eq, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, ← pow_add,
    pow_dvd_pow_iff X_ne_zero not_isUnit_X] at hX
  omega

/-- **No ring retracting onto `ℂ[X] ⧸ (X²)` is formally smooth over `ℂ[X]`.** If `r ∘ i = id`
with `i : ℂ[X] ⧸ (X²) →+* B`, then `B` is not formally smooth over `ℂ[X]` through `i`. -/
theorem not_formallySmooth_of_retract_dualNumbers {B : Type} [CommRing B]
    (i : DualNumbersX →+* B) (r : B →+* DualNumbersX) (h : r.comp i = RingHom.id _) :
    ¬ (i.comp (algebraMap ℂ[X] DualNumbersX)).FormallySmooth := fun H ↦
  not_formallySmooth_dualNumbers (formallySmooth_of_retract _ i r h H)

/-- **`(ℂ[X] ⧸ (X²))[Y]` is not formally smooth over `ℂ[X]`**, by the retract `Y ↦ 0`. -/
theorem not_formallySmooth_polynomial_dualNumbers :
    ¬ Algebra.FormallySmooth ℂ[X] DualNumbersX[X] := by
  have e : algebraMap ℂ[X] DualNumbersX[X] = C.comp (algebraMap ℂ[X] DualNumbersX) :=
    RingHom.ext fun _ ↦ Polynomial.algebraMap_apply _
  rw [← RingHom.formallySmooth_algebraMap, e]
  refine not_formallySmooth_of_retract_dualNumbers (B := DualNumbersX[X]) C (evalRingHom 0) ?_
  exact RingHom.ext fun _ ↦ eval_C

end HodgeLadder.Tests
