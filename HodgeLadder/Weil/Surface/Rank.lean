module

public import HodgeLadder.Weil.Surface.Reduction
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The rank of the Weil space under the reduction's hypotheses

Rung `weil-surface-rank` (option O2 of `docs/sketches/weil-surface-statement.redteam.md`). For a
smooth projective integral `A` over `Spec ℂ` with an endomorphism `f` of Weil type for `d`, if
`finrank ℂ H_dR^1(A) = 4`, `finrank ℂ H_dR^2(A) = 6` and the products `deRhamCup x y` of classes
in `H_dR^1(A)` span `H_dR^2(A)`, then `finrank ℚ (weilSpace A f d) = 2`
(`finrank_weilSpace_of_rank_span`). So wherever the hypotheses of `weil-surface-reduction` hold
together with the rank-6 hypothesis, the inclusion `weilSpace A f d ≤ Hdg^1(A; ℚ)` of that rung
holds on a space of rank 2, and is not the inclusion of `⊥`. The span hypothesis alone gives
only `≤ 2`; rank 6 makes the products of a basis of `H¹` independent (`H² ≅ ∧²H¹`). No dimension
hypothesis on `A` is used, as in `weil-surface-reduction`. The balance clause of
`IsWeilTypeSurface` is not used either: `finrank_weilSpace_of_sq` gives both counts from
`0 < d` and `(f^*)² = −d` on `H¹(A; ℚ)` alone, and
`weilSpace_le_hodge_and_finrank_of_rank_span` pairs the count with the inclusion of
`weil-surface-reduction`.

## The argument

Write `T = deRhamPullback f 1`, `S = deRhamPullback f 2`, `s = i√d`, `V± = ker (T ∓ s)`.

* `V₊` and `V₋` both have rank 2 (`finrank_ker_eq_two_of_conj`, the conjugation argument of
  `ker_sub_smul_le_of_isBalanced`).
* The products `B x y` with `x, y ∈ V₊`, or `x, y ∈ V₋`, span a space `E₊` of rank at most
  `1 + 1` (`finrank_span_image2_self_le_one`: on a plane an alternating `B` has one product up to
  scalars); the mixed products span `E₋` of rank at most `2 · 2`
  (`finrank_span_image2_le_mul`, through `U ⊗ U'`). Every product lies in `E₊ ⊔ E₋`, so with
  rank 6 both bounds are equalities.
* `E₊` lies in the `s²`-eigenspace of `S` and `E₋` in the `−s²`-eigenspace; the two eigenspaces
  are disjoint, so their ranks are exactly 2 and 4 (`finrank_ker_sub_smul_eq_two`).
* `S − s² = e ∘ (f^* + d)_ℂ ∘ e⁻¹` for `e = deRhamBaseChangeEquiv A 2`, and kernels commute with
  the flat base change `ℚ → ℂ` (`ker_baseChange_eq`, `finrank_ker_baseChange`), so the rank over
  `ℂ` of the `s²`-eigenspace is the rank over `ℚ` of `weilSpace A f d`.

## Conventions

The eigenvalue on `H²` is `−d` (row "Weil space" of `docs/conventions.md`), entering as
`s * s` with `weilRoot_sq : (i√d)² = −d`. With the opposite eigenvalue `+d` the same hypotheses
give rank 4 (`finrank_weilSpace_neg_of_rank_span`, at `weilSpace A f (−d)`): the two counts
separate the sign. The graded-commutativity sign `(−1)^(1·1) = −1` enters through
`deRhamCup_self_of_odd`. No scalar enters.

## Checks

The linear-algebra statement is checked on the model of `weil-surface-reduction`
(`V = ℂ⁴`, `W = ∧²ℂ⁴`, `T = modelEndo`, `s = i`): `finrank_ker_modelWedgeEndo` gives rank 2 for
the `−1`-eigenspace of `∧² modelEndo` and `finrank_ker_modelWedgeEndo_add` rank 4 for the
`+1`-eigenspace.

## Main results

* `HodgeLadder.Weil.finrank_weilSpace_of_rank_span`: `finrank ℚ (weilSpace A f d) = 2`.
* `HodgeLadder.Weil.finrank_weilSpace_neg_of_rank_span`: `finrank ℚ (weilSpace A f (−d)) = 4`.
* `HodgeLadder.Weil.finrank_weilSpace_of_sq`: both counts from `0 < d` and `(f^*)² = −d` alone,
  with `deRhamPullback_sq_of_sq`; balance is not used.
* `HodgeLadder.Weil.weilSpace_le_hodge_and_finrank_of_rank_span`: the inclusion of
  `weil-surface-reduction` and the rank 2 in one declaration.
* `HodgeLadder.Weil.finrank_ker_sub_smul_eq_two`: the linear algebra on abstract spaces.
* `HodgeLadder.Weil.finrank_ker_deRhamPullback_two`: ranks 2 and 4 of the `∓d`-eigenspaces of
  `deRhamPullback f 2`.
* `HodgeLadder.Weil.finrank_weilSpace_eq`, `deRhamPullback_add_smul_eq`: the transport to `ℚ`.
* `HodgeLadder.Weil.finrank_ker_eq_two_of_conj`, `finrank_span_image2_self_le_one`,
  `finrank_span_image2_le_mul`, `ker_baseChange_eq`, `finrank_ker_baseChange`,
  `finrank_ker_conj`, `conj_baseChange_add_smul`: steps.
* `HodgeLadder.Weil.finrank_ker_modelWedgeEndo_both`, `finrank_ker_modelWedgeEndo`,
  `finrank_ker_modelWedgeEndo_add`: model checks.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry ComplexPoint TopologicalSpace Module
open scoped TensorProduct

namespace HodgeLadder.Weil

section LinearAlgebra

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- On a plane `U`, an alternating bilinear `B` has all its products `B x y` (`x, y ∈ U`) on one
line: with a basis `u₀, u₁` of `U`, `B x y` is a multiple of `B u₀ u₁`. -/
theorem finrank_span_image2_self_le_one (B : V →ₗ[K] V →ₗ[K] W) (hB : ∀ x, B x x = 0)
    (U : Submodule K V) (hU : finrank K U = 2) :
    finrank K (Submodule.span K (Set.image2 (fun x y => B x y) (U : Set V) U)) ≤ 1 := by
  have : FiniteDimensional K U := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq K U hU
  have hanti : B (b 1 : V) (b 0 : V) = -B (b 0 : V) (b 1 : V) := by
    have h0 := hB ((b 0 : V) + (b 1 : V))
    simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hcomb : ∀ z ∈ U, ∃ α β : K, α • (b 0 : V) + β • (b 1 : V) = z := fun z hz => by
    refine ⟨b.repr ⟨z, hz⟩ 0, b.repr ⟨z, hz⟩ 1, ?_⟩
    have h := b.sum_repr ⟨z, hz⟩
    rw [Fin.sum_univ_two] at h
    calc _ = ((b.repr ⟨z, hz⟩ 0 • b 0 + b.repr ⟨z, hz⟩ 1 • b 1 : U) : V) := by
          simp only [Submodule.coe_add, Submodule.coe_smul]
      _ = z := by rw [h]
  have hmem : ∀ i j : Fin 2, B (b i : V) (b j : V) ∈ Submodule.span K {B (b 0 : V) (b 1 : V)} := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hB, hanti, Submodule.mem_span_singleton_self]
  have hle : Submodule.span K (Set.image2 (fun x y => B x y) (U : Set V) U) ≤
      Submodule.span K {B (b 0 : V) (b 1 : V)} := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨α, β, rfl⟩ := hcomb x hx
    obtain ⟨γ, δ, rfl⟩ := hcomb y hy
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    apply_rules [Submodule.add_mem, Submodule.smul_mem, hmem]
  refine (Submodule.finrank_mono hle).trans ?_
  exact (finrank_span_le_card ({B (b 0 : V) (b 1 : V)} : Set W)).trans (by simp)

/-- The products `B x y` with `x ∈ U`, `y ∈ U'` span a space of rank at most
`finrank U * finrank U'`: they lie in the range of the induced map `U ⊗ U' → W`. -/
theorem finrank_span_image2_le_mul [FiniteDimensional K W] (B : V →ₗ[K] V →ₗ[K] W)
    (U U' : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K U'] :
    finrank K (Submodule.span K (Set.image2 (fun x y => B x y) (U : Set V) U')) ≤
      finrank K U * finrank K U' := by
  let L : U ⊗[K] U' →ₗ[K] W := TensorProduct.lift (B.domRestrict₁₂ U U')
  have hle : Submodule.span K (Set.image2 (fun x y => B x y) (U : Set V) U') ≤
      LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨(⟨x, hx⟩ : U) ⊗ₜ (⟨y, hy⟩ : U'), by rw [TensorProduct.lift.tmul]; rfl⟩
  refine (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le L).trans ?_)
  rw [Module.finrank_tensorProduct]

/-- **The rank count.** Let `B : V × V → W` be bilinear and alternating, `V = P ⊔ N` with
`T = s` on `P` and `T = −s` on `N`, both of rank 2, `S (B x y) = B (T x) (T y)`, `s * s ≠ 0`,
`2 ≠ 0`, `finrank W = 6` and the products `B x y` spanning `W`. Then the `s²`-eigenspace of `S`
has rank 2 and the `−s²`-eigenspace rank 4. -/
theorem finrank_ker_sub_smul_eq_two (B : V →ₗ[K] V →ₗ[K] W) (T : V →ₗ[K] V) (S : W →ₗ[K] W)
    {s : K} {P N : Submodule K V} (hS : ∀ x y, S (B x y) = B (T x) (T y)) (hPN : P ⊔ N = ⊤)
    (hTP : ∀ x ∈ P, T x = s • x) (hTN : ∀ x ∈ N, T x = -s • x) (hc : s * s ≠ 0)
    (h2 : (2 : K) ≠ 0) (hB : ∀ x, B x x = 0) (hP : finrank K P = 2) (hN : finrank K N = 2)
    (hW : finrank K W = 6)
    (hspan : Submodule.span K (Set.image2 (fun x y => B x y) Set.univ Set.univ) = ⊤) :
    finrank K (LinearMap.ker (S - (s * s) • LinearMap.id)) = 2 ∧
      finrank K (LinearMap.ker (S + (s * s) • LinearMap.id)) = 4 := by
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K P := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional K N := Module.finite_of_finrank_pos (by omega)
  have hanti : ∀ x y, B y x = -B x y := fun x y => by
    have h0 := hB (x + y)
    simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  set Epp := Submodule.span K (Set.image2 (fun x y => B x y) (P : Set V) P)
  set Enn := Submodule.span K (Set.image2 (fun x y => B x y) (N : Set V) N)
  set Epn := Submodule.span K (Set.image2 (fun x y => B x y) (P : Set V) N)
  set Kp := LinearMap.ker (S - (s * s) • LinearMap.id)
  set Km := LinearMap.ker (S + (s * s) • LinearMap.id)
  have hpp : finrank K Epp ≤ 1 := finrank_span_image2_self_le_one B hB P hP
  have hnn : finrank K Enn ≤ 1 := finrank_span_image2_self_le_one B hB N hN
  have hpn : finrank K Epn ≤ 4 := by
    have h := finrank_span_image2_le_mul B P N
    rwa [hP, hN] at h
  have hEp : Epp ⊔ Enn ≤ Kp := by
    refine sup_le ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨x, hx, y, hy, rfl⟩ <;>
      simp only [SetLike.mem_coe, Kp, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, hS]
    · rw [hTP x hx, hTP y hy]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, sub_self]
    · rw [hTN x hx, hTN y hy]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, neg_mul_neg, sub_self]
  have hEm : Epn ≤ Km := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [SetLike.mem_coe, Km, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply, hS]
    rw [hTP x hx, hTN y hy]
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    rw [← add_smul, neg_mul, neg_add_cancel, zero_smul]
  have htop : Epp ⊔ Enn ⊔ Epn = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    obtain ⟨p, hp, n, hn, rfl⟩ := Submodule.mem_sup.mp (hPN ▸ Submodule.mem_top : x ∈ P ⊔ N)
    obtain ⟨p', hp', n', hn', rfl⟩ :=
      Submodule.mem_sup.mp (hPN ▸ Submodule.mem_top : y ∈ P ⊔ N)
    simp only [map_add, LinearMap.add_apply, SetLike.mem_coe]
    rw [hanti p' n]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.subset_span ⟨p, hp, p', hp', rfl⟩))
    · exact Submodule.neg_mem _
        (Submodule.mem_sup_right (Submodule.subset_span ⟨p', hp', n, hn, rfl⟩))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨p, hp, n', hn', rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.subset_span ⟨n, hn, n', hn', rfl⟩))
  have h6 : 6 ≤ finrank K (Epp ⊔ Enn : Submodule K W) + finrank K Epn := by
    have := Submodule.finrank_add_le_finrank_add_finrank (Epp ⊔ Enn) Epn
    rw [htop, finrank_top, hW] at this
    exact this
  have h2' : finrank K (Epp ⊔ Enn : Submodule K W) ≤ 2 :=
    (Submodule.finrank_add_le_finrank_add_finrank Epp Enn).trans (by omega)
  have hdisj : Disjoint Kp Km := disjoint_ker_sub_smul_ker_add_smul S hc h2
  have hKsum : finrank K Kp + finrank K Km ≤ 6 := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero, ← hW]
    exact Submodule.finrank_le _
  have hp' := Submodule.finrank_mono hEp
  have hm' := Submodule.finrank_mono hEm
  omega

/-- **Both eigenspaces have rank 2.** If `T² = s²` on `V` with `s ≠ 0`, `finrank V = 4`, and an
injective conjugate-linear `J` commutes with `T`, where `conj s = −s`, then `J` maps
`ker (T − s)` into `ker (T + s)` and back, so both have rank 2. -/
theorem finrank_ker_eq_two_of_conj {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V)
    (J : V →ₛₗ[starRingEnd ℂ] V) {s : ℂ} (hT : ∀ x, T (T x) = (s * s) • x) (hs : s ≠ 0)
    (hconj : starRingEnd ℂ s = -s) (hJ : Function.Injective J) (hTJ : ∀ x, T (J x) = J (T x))
    (hrank : finrank ℂ V = 4) :
    finrank ℂ (LinearMap.ker (T - s • LinearMap.id)) = 2 ∧
      finrank ℂ (LinearMap.ker (T + s • LinearMap.id)) = 2 := by
  set P := LinearMap.ker (T - s • LinearMap.id) with hP
  set N := LinearMap.ker (T + s • LinearMap.id) with hN
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by omega)
  have hPN : IsCompl P N := isCompl_ker_sub_smul_ker_add_smul T s hs two_ne_zero hT
  have memP : ∀ x, x ∈ P ↔ T x = s • x := fun x => by
    rw [hP, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
  have memN : ∀ x, x ∈ N ↔ T x = -s • x := fun x => by
    rw [hN, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg, neg_smul]
  have JP : ∀ x ∈ P, J x ∈ N := fun x hx => by
    rw [memN, hTJ, (memP x).mp hx, LinearMap.map_smulₛₗ, hconj]
  have JN : ∀ x ∈ N, J x ∈ P := fun x hx => by
    rw [memP, hTJ, (memN x).mp hx, LinearMap.map_smulₛₗ, map_neg, hconj, neg_neg]
  have rk : ∀ U U' : Submodule ℂ V, (∀ x ∈ U, J x ∈ U') → finrank ℂ U ≤ finrank ℂ U' := by
    intro U U' hU
    let j : U →+ U' :=
      { toFun := fun x => ⟨J x, hU x x.2⟩
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp }
    have hj : Function.Injective j := fun x y hxy => by
      have := congrArg Subtype.val hxy
      exact Subtype.ext (hJ this)
    have h := rank_le_of_injective_injectiveₛ (starRingEnd ℂ) j (starRingEnd ℂ).injective hj
      (fun r m => by ext; simp [j])
    exact finrank_le_finrank_of_rank_le_rank (by simpa using h) (Module.rank_lt_aleph0 ℂ U')
  have hsum := Submodule.finrank_add_eq_of_isCompl hPN
  have h1 := rk P N JP
  have h2 := rk N P JN
  constructor <;> omega

/-- **Kernels commute with flat base change.** For `A` flat over a commutative ring `R` and
`φ : M →ₗ[R] N`, the kernel of `φ.baseChange A` is the base change of `ker φ` (Mathlib's
`Module.Flat.ker_lTensor_eq` in the `baseChange` spelling). -/
theorem ker_baseChange_eq {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) :
    LinearMap.ker (φ.baseChange A) = (LinearMap.ker φ).baseChange A :=
  Module.Flat.ker_lTensor_eq A A φ

/-- Over a field `R` and a field extension `A`, `ker (φ.baseChange A)` has the `A`-rank of
`ker φ` over `R`. -/
theorem finrank_ker_baseChange {R A M N : Type*} [Field R] [Field A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N) :
    finrank A (LinearMap.ker (φ.baseChange A)) = finrank R (LinearMap.ker φ) := by
  rw [ker_baseChange_eq, ← (Submodule.toBaseChange.toLinearEquiv A (LinearMap.ker φ)).finrank_eq,
    Module.finrank_baseChange]

/-- The kernel of a conjugate `e ∘ g ∘ e⁻¹` has the rank of `ker g`. -/
theorem finrank_ker_conj {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') (g : M →ₗ[R] M) :
    finrank R (LinearMap.ker (e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap)) =
      finrank R (LinearMap.ker g) := by
  rw [LinearEquiv.ker_comp, LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.symm_symm, LinearEquiv.finrank_map_eq]

/-- Conjugating `(g + c • id).baseChange A` by a linear equivalence `e` gives the conjugate of
`g.baseChange A` plus `c • id`. -/
theorem conj_baseChange_add_smul {R A M M' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module A M'] (e : A ⊗[R] M ≃ₗ[A] M')
    (g : M →ₗ[R] M) (c : R) :
    e.toLinearMap ∘ₗ (g + c • LinearMap.id).baseChange A ∘ₗ e.symm.toLinearMap =
      e.toLinearMap ∘ₗ g.baseChange A ∘ₗ e.symm.toLinearMap + algebraMap R A c • LinearMap.id := by
  rw [LinearMap.baseChange_add, LinearMap.baseChange_smul, LinearMap.baseChange_id,
    LinearMap.add_comp, LinearMap.comp_add]
  congr 1
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe]
  rw [← algebraMap_smul A c, map_smul, LinearEquiv.apply_symm_apply]

end LinearAlgebra

section Surface

variable (A : Over (Spec ↧ℂ)) [IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]

/-- `deRhamPullback f 2 + c • id` is the conjugate of `(f^* + c • id).baseChange ℂ` by
`deRhamBaseChangeEquiv A 2`, for `c : ℚ`. -/
theorem deRhamPullback_add_smul_eq (f : A ⟶ A) (c : ℚ) :
    deRhamPullback f 2 + (c : ℂ) • LinearMap.id =
      (deRhamBaseChangeEquiv A 2).toLinearMap ∘ₗ
        (Pullback.pullbackCohLinear f 2 + c • LinearMap.id).baseChange ℂ ∘ₗ
          (deRhamBaseChangeEquiv A 2).symm.toLinearMap := by
  rw [conj_baseChange_add_smul, eq_ratCast]
  rfl

/-- The rank over `ℂ` of the `−c`-eigenspace of `deRhamPullback f 2` is the rank over `ℚ` of
`weilSpace A f c`. -/
theorem finrank_weilSpace_eq (f : A ⟶ A) (c : ℚ) :
    finrank ℚ (weilSpace A f c) =
      finrank ℂ (LinearMap.ker (deRhamPullback f 2 + (c : ℂ) • LinearMap.id)) := by
  rw [deRhamPullback_add_smul_eq, finrank_ker_conj, finrank_ker_baseChange]
  rfl

/-- `(f^*)² = −d` on `H¹(A; ℚ)` gives `(deRhamPullback f 1)² = −d` on `H¹_dR(A)`: the proof of
`IsWeilTypeSurface.deRhamPullback_sq` with condition 2 alone. -/
theorem deRhamPullback_sq_of_sq {f : A ⟶ A} {d : ℕ}
    (hsq : ∀ x : H^1(A; ℚ), Cup.pullbackCoh f 1 (Cup.pullbackCoh f 1 x) = -(d : ℚ) • x)
    (x : H_dR^1(A)) :
    deRhamPullback f 1 (deRhamPullback f 1 x) = -(d : ℂ) • x := by
  have key : deRhamPullback f 1 ∘ₗ deRhamPullback f 1 = (-(d : ℂ)) • LinearMap.id := by
    refine LinearMap.ext_on (span_range_fieldToDeRhamCohomology_rat A 1) ?_
    rintro _ ⟨α, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      deRhamPullback_fieldToDeRhamCohomology, deRhamPullback_fieldToDeRhamCohomology, hsq α,
      fieldToDeRhamCohomology_smul]
    simp only [neg_smul, Nat.cast_smul_eq_nsmul]
  exact LinearMap.congr_fun key x

/-- The hypotheses of the rank count, at `B = deRhamCup`, `T = deRhamPullback f 1`,
`S = deRhamPullback f 2`, `s = i√d`: the `−d`-eigenspace of `S` has rank 2 and the
`d`-eigenspace rank 4. Only `0 < d` and `(f^*)² = −d` on `H¹(A; ℚ)` are used of the Weil-type
condition. -/
theorem finrank_ker_deRhamPullback_two (f : A ⟶ A) (d : ℕ) (hd : 0 < d)
    (hsq : ∀ x : H^1(A; ℚ), Cup.pullbackCoh f 1 (Cup.pullbackCoh f 1 x) = -(d : ℚ) • x)
    (hrank1 : finrank ℂ H_dR^1(A) = 4) (hrank2 : finrank ℂ H_dR^2(A) = 6)
    (hspan : Submodule.span ℂ
      (Set.image2 (fun x y : H_dR^1(A) => deRhamCup x y 2 (by norm_num)) Set.univ Set.univ) = ⊤) :
    finrank ℂ (LinearMap.ker (deRhamPullback f 2 - (weilRoot d * weilRoot d) • LinearMap.id)) =
        2 ∧
      finrank ℂ (LinearMap.ker (deRhamPullback f 2 + (weilRoot d * weilRoot d) • LinearMap.id)) =
        4 := by
  have hS : ∀ x y : H_dR^1(A), deRhamPullback f 2 (deRhamCupBilinear A 1 1 2 (by norm_num) x y) =
      deRhamCupBilinear A 1 1 2 (by norm_num) (deRhamPullback f 1 x) (deRhamPullback f 1 y) :=
    fun x y => LinearMap.congr_fun₂
      (deRhamPullback_cupBilinear f (a := 1) (b := 1) (n := 2) rfl) x y
  have hT : ∀ x : H_dR^1(A), deRhamPullback f 1 (deRhamPullback f 1 x) =
      (weilRoot d * weilRoot d) • x := fun x => by
    rw [deRhamPullback_sq_of_sq A hsq x, ← sq, weilRoot_sq]
  have hs := weilRoot_ne_zero hd
  have hconj : starRingEnd ℂ (weilRoot d) = -weilRoot d := by
    simp [weilRoot, Complex.conj_ofReal]
  have hJ : Function.Injective (deRhamConjSemilinear A 1) :=
    Function.LeftInverse.injective (deRhamConj_deRhamConj A 1)
  have hTJ : ∀ x : H_dR^1(A), deRhamPullback f 1 (deRhamConjSemilinear A 1 x) =
      deRhamConjSemilinear A 1 (deRhamPullback f 1 x) := fun x =>
    (deRhamPullback_conj f 1 x).symm
  have hB : ∀ x : H_dR^1(A), deRhamCupBilinear A 1 1 2 (by norm_num) x x = 0 := fun x =>
    deRhamCup_self_of_odd A odd_one rfl x
  obtain ⟨hP, hN⟩ := finrank_ker_eq_two_of_conj (deRhamPullback f 1) (deRhamConjSemilinear A 1)
    hT hs hconj hJ hTJ hrank1
  have hPN := isCompl_ker_sub_smul_ker_add_smul (deRhamPullback f 1) (weilRoot d) hs
    two_ne_zero hT
  refine finrank_ker_sub_smul_eq_two (deRhamCupBilinear A 1 1 2 (by norm_num))
    (deRhamPullback f 1) (deRhamPullback f 2) hS hPN.sup_eq_top (fun x hx => ?_) (fun x hx => ?_)
    (mul_ne_zero hs hs) two_ne_zero hB hP hN hrank2 hspan
  · have := LinearMap.mem_ker.mp hx
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
  · have := LinearMap.mem_ker.mp hx
    rwa [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
      ← neg_smul] at this

/-- **The rank of the Weil space without balance.** With `0 < d`, `(f^*)² = −d` on
`H¹(A; ℚ)`, `finrank ℂ H_dR^1(A) = 4`, `finrank ℂ H_dR^2(A) = 6` and the span hypothesis,
`finrank ℚ (weilSpace A f d) = 2` and `finrank ℚ (weilSpace A f (−d)) = 4`. The signature
condition of `IsWeilTypeSurface` is not needed: the rank of W_K is 2 in every signature. -/
theorem finrank_weilSpace_of_sq (f : A ⟶ A) (d : ℕ) (hd : 0 < d)
    (hsq : ∀ x : H^1(A; ℚ), Cup.pullbackCoh f 1 (Cup.pullbackCoh f 1 x) = -(d : ℚ) • x)
    (hrank1 : finrank ℂ H_dR^1(A) = 4) (hrank2 : finrank ℂ H_dR^2(A) = 6)
    (hspan : Submodule.span ℂ
      (Set.image2 (fun x y : H_dR^1(A) => deRhamCup x y 2 (by norm_num)) Set.univ Set.univ) = ⊤) :
    Module.finrank ℚ (weilSpace A f d) = 2 ∧ Module.finrank ℚ (weilSpace A f (-(d : ℚ))) = 4 := by
  obtain ⟨h1, h2⟩ := finrank_ker_deRhamPullback_two A f d hd hsq hrank1 hrank2 hspan
  rw [← sq, weilRoot_sq] at h1 h2
  rw [neg_smul, sub_neg_eq_add] at h1
  rw [finrank_weilSpace_eq, finrank_weilSpace_eq, Rat.cast_neg, Rat.cast_natCast]
  exact ⟨h1, h2⟩

/-- **The rank of the Weil space.** On a smooth projective integral `A` over `Spec ℂ` with an
endomorphism `f` of Weil type for `d`, if `finrank ℂ H_dR^1(A) = 4`, `finrank ℂ H_dR^2(A) = 6`
and the products `deRhamCup x y` of classes in `H_dR^1(A)` span `H_dR^2(A)`, then the Weil space
(the `−d`-eigenspace of `f^*` on `H²(A; ℚ)`) has rank 2 over `ℚ`. Its complexification is
spanned by one product from `∧²V₊` and one from `∧²V₋`. Balance is not used;
`finrank_weilSpace_of_sq` is the same count from `0 < d` and `(f^*)² = −d` alone. -/
theorem finrank_weilSpace_of_rank_span (f : A ⟶ A) (d : ℕ) (hW : IsWeilTypeSurface A f d)
    (hrank1 : finrank ℂ H_dR^1(A) = 4) (hrank2 : finrank ℂ H_dR^2(A) = 6)
    (hspan : Submodule.span ℂ
      (Set.image2 (fun x y : H_dR^1(A) => deRhamCup x y 2 (by norm_num)) Set.univ Set.univ) = ⊤) :
    Module.finrank ℚ (weilSpace A f d) = 2 :=
  (finrank_weilSpace_of_sq A f d hW.1 hW.2.1 hrank1 hrank2 hspan).1

/-- **Sign check.** Under the same hypotheses the `+d`-eigenspace, `weilSpace A f (−d)`, has rank
4: the mixed products `V₊ ∧ V₋`. With the eigenvalue convention reversed the count is 4, so the
rank 2 of `finrank_weilSpace_of_rank_span` separates the sign. -/
theorem finrank_weilSpace_neg_of_rank_span (f : A ⟶ A) (d : ℕ) (hW : IsWeilTypeSurface A f d)
    (hrank1 : finrank ℂ H_dR^1(A) = 4) (hrank2 : finrank ℂ H_dR^2(A) = 6)
    (hspan : Submodule.span ℂ
      (Set.image2 (fun x y : H_dR^1(A) => deRhamCup x y 2 (by norm_num)) Set.univ Set.univ) = ⊤) :
    Module.finrank ℚ (weilSpace A f (-(d : ℚ))) = 4 :=
  (finrank_weilSpace_of_sq A f d hW.1 hW.2.1 hrank1 hrank2 hspan).2

/-- **The inclusion of `weil-surface-reduction` on a rank-2 space.** Under the hypotheses of
`finrank_weilSpace_of_rank_span`, the Weil space consists of Hodge classes
(`weilSpace_le_hodge_of_rank_span`) and has rank 2 over `ℚ`. -/
theorem weilSpace_le_hodge_and_finrank_of_rank_span (f : A ⟶ A) (d : ℕ)
    (hW : IsWeilTypeSurface A f d) (hrank1 : finrank ℂ H_dR^1(A) = 4)
    (hrank2 : finrank ℂ H_dR^2(A) = 6)
    (hspan : Submodule.span ℂ
      (Set.image2 (fun x y : H_dR^1(A) => deRhamCup x y 2 (by norm_num)) Set.univ Set.univ) = ⊤) :
    weilSpace A f d ≤ Hdg^1(A; ℚ) ∧ Module.finrank ℚ (weilSpace A f d) = 2 :=
  ⟨weilSpace_le_hodge_of_rank_span A f d hW hrank1 hspan,
    finrank_weilSpace_of_rank_span A f d hW hrank1 hrank2 hspan⟩

end Surface

section Checks

/-- The rank count in the model of `weil-surface-reduction`: every hypothesis of
`finrank_ker_sub_smul_eq_two` discharged for `modelWedge`, `modelEndo`, `modelWedgeEndo` with
`s = i`, the eigenspaces of `modelEndo` of rank 2 by `finrank_ker_eq_two_of_conj` with
`modelConj`. -/
theorem finrank_ker_modelWedgeEndo_both :
    finrank ℂ (LinearMap.ker (modelWedgeEndo - (Complex.I * Complex.I) • LinearMap.id)) = 2 ∧
      finrank ℂ (LinearMap.ker (modelWedgeEndo + (Complex.I * Complex.I) • LinearMap.id)) = 4 := by
  obtain ⟨hP, hN⟩ := finrank_ker_eq_two_of_conj modelEndo modelConj modelEndo_modelEndo_I
    Complex.I_ne_zero Complex.conj_I modelConj_injective modelEndo_modelConj
    (Module.finrank_fin_fun ℂ)
  have hPN := isCompl_ker_sub_smul_ker_add_smul modelEndo Complex.I Complex.I_ne_zero
    two_ne_zero modelEndo_modelEndo_I
  refine finrank_ker_sub_smul_eq_two modelWedge modelEndo modelWedgeEndo modelWedgeEndo_modelWedge
    hPN.sup_eq_top (fun x hx => ?_) (fun x hx => ?_)
    (mul_ne_zero Complex.I_ne_zero Complex.I_ne_zero) two_ne_zero modelWedge_self hP hN
    (Module.finrank_fin_fun ℂ) span_modelWedge
  · have := LinearMap.mem_ker.mp hx
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
  · have := LinearMap.mem_ker.mp hx
    rwa [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
      ← neg_smul] at this

/-- **Model check.** In the model of `weil-surface-reduction` (`∧² modelEndo` on `∧²ℂ⁴`), the
`−1`-eigenspace has rank 2. -/
theorem finrank_ker_modelWedgeEndo :
    finrank ℂ (LinearMap.ker (modelWedgeEndo - (Complex.I * Complex.I) • LinearMap.id)) = 2 :=
  finrank_ker_modelWedgeEndo_both.1

/-- **Model check, sign.** In the same model the `+1`-eigenspace has rank 4. -/
theorem finrank_ker_modelWedgeEndo_add :
    finrank ℂ (LinearMap.ker (modelWedgeEndo + (Complex.I * Complex.I) • LinearMap.id)) = 4 :=
  finrank_ker_modelWedgeEndo_both.2

end Checks

end HodgeLadder.Weil
