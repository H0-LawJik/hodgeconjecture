module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

/-!
# Single complexes: a named isomorphism and the shift in degree zero

General lemmas for rung `curve-one-form-class`, kept local (decision 0011).

## Main definitions

* `HodgeLadder.cochainIsoSingleOfIsZero`

## Main results

* `HodgeLadder.singleFunctors_shiftIso_one_zero_hom_f_zero`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeLadder

section General

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- A cochain complex whose terms vanish outside degree `n` is the single complex on its
degree-`n` term. -/
def cochainIsoSingleOfIsZero (K : CochainComplex C ℤ) (n : ℤ)
    (hK : ∀ i, i ≠ n → IsZero (K.X i)) :
    K ≅ (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (K.X n) where
  hom := HomologicalComplex.mkHomToSingle (𝟙 _) (fun i (hi : i + 1 = n) ↦
    (hK i (by omega)).eq_of_src _ _)
  inv := HomologicalComplex.mkHomFromSingle (𝟙 _) (fun i (hi : n + 1 = i) ↦
    (hK i (by omega)).eq_of_tgt _ _)
  hom_inv_id := by
    ext i
    by_cases hi : i = n
    · subst hi
      simp
    · exact (hK i hi).eq_of_src _ _
  inv_hom_id := by
    apply HomologicalComplex.from_single_hom_ext
    simp

set_option backward.isDefEq.respectTransparency.types false in
/-- **No sign in the shift of a single complex.** Mathlib's isomorphism
`(single 1 A)[1] ≅ single 0 A` of cochain complexes (`CochainComplex.singleFunctors`) is, in
degree zero, the identity of `A` read through the equality of objects
`(single 1 A)[1]^0 = A = (single 0 A)^0`. -/
theorem singleFunctors_shiftIso_one_zero_hom_f_zero (A : C) :
    ((((CochainComplex.singleFunctors C).shiftIso 1 0 1 (by norm_num)).hom.app A).f 0) =
      eqToHom (by simp [HomologicalComplex.single_obj_X_self]) := rfl

end General

end HodgeLadder
