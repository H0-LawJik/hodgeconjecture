module

public import HodgeLadder.Tests.EllipticSquareH2Rank
public import HodgeLadder.Weil.Surface.Rank

/-!
# Two explicit Weil classes on `E × E`

Rung `weil-elliptic-square-nonzero` (node F2 of `docs/notes/2026-11-27-t1-plan.md`), the
non-vacuity test of T1's first instance. On `ellipticSquare = E × E` with
`f = ellipticWeilEndo = [i] × [i]³` (rung `elliptic-square-witness`), write
`b = (b₀, b₁, b₂, b₃) = (pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂)` for the basis of
`H¹(E × E; ℚ)` of rung `elliptic-square-cohomology` and

  `w₁ = b₀ ∪ b₂ + b₁ ∪ b₃`,  `w₂ = b₀ ∪ b₃ − b₁ ∪ b₂`.

Then `finrank ℚ (weilSpace (E × E) f 1) = 2`, and `w₁, w₂` are a basis of this space.

* From `[i]^* x₁ = −x₂`, `[i]^* x₂ = x₁` (rung `elliptic-curve-cohomology`) and
  `pr₁ ∘ f = [i] ∘ pr₁`, `pr₂ ∘ f = [i]³ ∘ pr₂`: `f^* b₀ = −b₁`, `f^* b₁ = b₀`, `f^* b₂ = b₃`,
  `f^* b₃ = −b₂`. Multiplicativity of the pullback then gives `f^* w₁ = −w₁` and `f^* w₂ = −w₂`
  (`weilClassOne_mem`, `weilClassTwo_mem`, stated over free classes `a₀, …, a₃` of an arbitrary
  `Z`, so that no rewrite runs against the concrete pullback terms).
* `f ∘ f = [−1] × [−1]` acts by `−1` on `b`, so `(f^*)² = −1` on `H¹(E × E; ℚ)`, and
  `finrank_weilSpace_of_sq` (rung `weil-surface-rank`) at `d = 1`, with the rank and span facts
  of `elliptic-square-cohomology` and `elliptic-square-h2-rank`, gives rank 2 (and rank 4 for the
  `+1`-eigenspace). No balance hypothesis enters.
* In the basis `bᵢ ∪ bⱼ`, `i < j`, of `H²(E × E; ℚ)` (`ellipticSquareH2Basis`), `w₁` has
  coordinates on `{(0, 2), (1, 3)}` and `w₂` on `{(0, 3), (1, 2)}`; disjoint supports give
  independence (`linearIndependent_add_sub`), and rank 2 gives the span.

## Sign

`weilSpace X f 1` is the `−1`-eigenspace `ker (f^* + 1)` (row "Weil space" of
`docs/conventions.md`). Both memberships depend on the choice `f = [i] × [i]³`: for
`prod.map [i] [i]` one has `f^* b₂ = −b₃`, `f^* b₃ = b₂`, and `w₁` lies in the `+1`-eigenspace.
The tests `ellipticWeilClassOne_not_mem_neg`, `ellipticWeilClassTwo_not_mem_neg` place `w₁, w₂`
outside the `+1`-eigenspace of `f^*`. The sign of `Ψ (bᵢ ∪ bⱼ)` does not enter: membership is a
statement on upstream's `H²(E × E; ℚ)`, and independence is insensitive to signs of basis vectors.

## Main definitions

* `HodgeLadder.Tests.ellipticWeilClassOne`, `ellipticWeilClassTwo`: `w₁`, `w₂`.
* `HodgeLadder.Tests.ellipticWeilBasis`: the basis `w₁, w₂` of the Weil space.

## Main results

* `HodgeLadder.Tests.pullbackCoh_ellipticWeilEndo_sq`: `(f^*)² = −1` on `H¹(E × E; ℚ)`.
* `HodgeLadder.Tests.finrank_weilSpace_ellipticSquare`, `finrank_weilSpace_ellipticSquare_both`.
* `HodgeLadder.Tests.ellipticWeilClassOne_mem`, `ellipticWeilClassTwo_mem`,
  `linearIndependent_ellipticWeilClass`, `span_ellipticWeilClass`.
* `HodgeLadder.Tests.weil_elliptic_square_nonzero`: the rung as one `Prop`.
* Tests: `ellipticWeilClassOne_ne_zero`, `ellipticWeilClassTwo_ne_zero`,
  `weilSpace_ellipticSquare_ne_bot`, `weilSpace_ellipticSquare_ne_top`,
  `ellipticWeilClassOne_not_mem_neg`,
  `ellipticWeilClassTwo_not_mem_neg`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexPoint HodgeLadder.Cup HodgeLadder.Pullback
  HodgeLadder.Weil

namespace HodgeLadder.Tests

section Generic

variable {Z Z' : Over (Spec ↧ℂ)}

/-- Pullback commutes with negation. -/
theorem pullbackCoh_neg' (g : Z' ⟶ Z) (n : ℕ) (a : H^n(Z; ℚ)) :
    pullbackCoh g n (-a) = -pullbackCoh g n a :=
  map_neg (AddMonoidHom.mk' (pullbackCoh g n) (pullbackCoh_add g n)) a

/-- Pullback commutes with subtraction. -/
theorem pullbackCoh_sub' (g : Z' ⟶ Z) (n : ℕ) (a b : H^n(Z; ℚ)) :
    pullbackCoh g n (a - b) = pullbackCoh g n a - pullbackCoh g n b :=
  map_sub (AddMonoidHom.mk' (pullbackCoh g n) (pullbackCoh_add g n)) a b

/-- Cup with a negated left factor. -/
theorem neg_cup' {p q : ℕ} (a : H^p(Z; ℚ)) (b : H^q(Z; ℚ)) (n : ℕ) (h : p + q = n) :
    cup (-a) b n h = -cup a b n h :=
  map_neg (AddMonoidHom.mk' (fun a => cup a b n h) fun a a' => add_cup a a' b n h) a

/-- Cup with a negated right factor. -/
theorem cup_neg' {p q : ℕ} (a : H^p(Z; ℚ)) (b : H^q(Z; ℚ)) (n : ℕ) (h : p + q = n) :
    cup a (-b) n h = -cup a b n h :=
  map_neg (AddMonoidHom.mk' (fun b => cup a b n h) fun b b' => cup_add a b b' n h) b

/-- Membership in the Weil space at `d = 1`: `f^* w = −w`. -/
theorem mem_weilSpace_one_iff (f : Z ⟶ Z) (w : H^2(Z; ℚ)) :
    w ∈ weilSpace Z f 1 ↔ pullbackCoh f 2 w = -w := by
  rw [mem_weilSpace_iff, neg_smul, one_smul]

/-- **`w₁`-shape membership over free classes**: if `φ^*` sends `a₀ ↦ −a₁`, `a₁ ↦ a₀`,
`a₂ ↦ a₃`, `a₃ ↦ −a₂`, then `a₀ ∪ a₂ + a₁ ∪ a₃` lies in the `−1`-eigenspace of `φ^*`. -/
theorem weilClassOne_mem (φ : Z ⟶ Z) (a0 a1 a2 a3 : H^1(Z; ℚ))
    (h0 : pullbackCoh φ 1 a0 = -a1) (h1 : pullbackCoh φ 1 a1 = a0)
    (h2 : pullbackCoh φ 1 a2 = a3) (h3 : pullbackCoh φ 1 a3 = -a2) :
    cup a0 a2 2 rfl + cup a1 a3 2 rfl ∈ weilSpace Z φ 1 := by
  rw [mem_weilSpace_one_iff, pullbackCoh_add, pullbackCoh_cup, pullbackCoh_cup, h0, h1, h2, h3,
    neg_cup', cup_neg', neg_add_rev, add_comm]

/-- **`w₂`-shape membership over free classes**: under the same action,
`a₀ ∪ a₃ − a₁ ∪ a₂` lies in the `−1`-eigenspace of `φ^*`. -/
theorem weilClassTwo_mem (φ : Z ⟶ Z) (a0 a1 a2 a3 : H^1(Z; ℚ))
    (h0 : pullbackCoh φ 1 a0 = -a1) (h1 : pullbackCoh φ 1 a1 = a0)
    (h2 : pullbackCoh φ 1 a2 = a3) (h3 : pullbackCoh φ 1 a3 = -a2) :
    cup a0 a3 2 rfl - cup a1 a2 2 rfl ∈ weilSpace Z φ 1 := by
  rw [mem_weilSpace_one_iff, pullbackCoh_sub', pullbackCoh_cup, pullbackCoh_cup, h0, h1, h2, h3,
    neg_cup', cup_neg', neg_neg, neg_sub]

/-- Two combinations of an independent family on disjoint index pairs are linearly independent:
`![v i + v j, v k − v l]` when `i ≠ j`, `k ≠ l`, `i ≠ k`, `i ≠ l` and `j ≠ k`. The coefficients
at `i` and at `k` read off the two scalars. -/
theorem linearIndependent_add_sub {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : ι → V} (hv : LinearIndependent ℚ v) {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) :
    LinearIndependent ℚ ![v i + v j, v k - v l] := by
  classical
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h : Finsupp.single i s + Finsupp.single j s + Finsupp.single k t -
      Finsupp.single l t = 0 := by
    apply hv
    rw [map_zero, ← hst, map_sub, map_add, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, smul_add, smul_sub]
    abel
  have hi := congrArg (· i) h
  have hk := congrArg (· k) h
  simp [hij, hik, hik.symm, hil, hjk.symm, hkl] at hi hk
  exact ⟨hi, hk⟩

end Generic

/-! ### The action of `[i] × [i]³` on the basis of `H¹(E × E; ℚ)` -/

/-- `f^* b₀ = −b₁` for `f = ellipticWeilEndo`: `pr₁ ∘ f = [i] ∘ pr₁` and `[i]^* x₁ = −x₂`. -/
theorem pullbackCoh_ellipticWeilEndo_b0 :
    pullbackCoh ellipticWeilEndo 1
        (pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne) =
      -pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo := by
  rw [← pullbackCoh_comp, ellipticWeilEndo_fst, pullbackCoh_comp,
    pullbackCoh_ellipticI_windingOne, pullbackCoh_neg']

/-- `f^* b₁ = b₀`: `[i]^* x₂ = x₁`. -/
theorem pullbackCoh_ellipticWeilEndo_b1 :
    pullbackCoh ellipticWeilEndo 1
        (pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo) =
      pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne := by
  rw [← pullbackCoh_comp, ellipticWeilEndo_fst, pullbackCoh_comp,
    pullbackCoh_ellipticI_windingTwo]

/-- `f^* b₂ = b₃`: `pr₂ ∘ f = [i]³ ∘ pr₂` and `([i]³)^* x₁ = x₂`. -/
theorem pullbackCoh_ellipticWeilEndo_b2 :
    pullbackCoh ellipticWeilEndo 1
        (pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne) =
      pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo := by
  rw [← pullbackCoh_comp, ellipticWeilEndo_snd, pullbackCoh_comp, pullbackCoh_comp,
    pullbackCoh_comp, pullbackCoh_ellipticI_windingOne, pullbackCoh_neg',
    pullbackCoh_ellipticI_windingTwo, pullbackCoh_neg', pullbackCoh_ellipticI_windingOne,
    neg_neg]

/-- `f^* b₃ = −b₂`: `([i]³)^* x₂ = −x₁`. -/
theorem pullbackCoh_ellipticWeilEndo_b3 :
    pullbackCoh ellipticWeilEndo 1
        (pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo) =
      -pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne := by
  rw [← pullbackCoh_comp, ellipticWeilEndo_snd, pullbackCoh_comp, pullbackCoh_comp,
    pullbackCoh_comp, pullbackCoh_ellipticI_windingTwo, pullbackCoh_ellipticI_windingOne,
    pullbackCoh_neg', pullbackCoh_ellipticI_windingTwo, pullbackCoh_neg']

/-! ### `(f^*)² = −1` and the rank -/

/-- `[−1]^* = −1` on `H¹(E; ℚ)`: `[−1] = [i] ∘ [i]` and `([i]^*)² = −1`. -/
theorem pullbackCoh_ellipticNeg (a : H^1(ellipticCurve; ℚ)) :
    pullbackCoh ellipticNeg 1 a = -a := by
  rw [← ellipticI_comp_self, pullbackCoh_comp, pullbackCoh_ellipticI_sq]

/-- `([−1] × [−1])^* = −1` on a class pulled back along a map `g : E × E ⟶ E` with
`([−1] × [−1]) ≫ g = g ≫ [−1]` (the two projections). -/
theorem pullbackCoh_prodMap_ellipticNeg (g : ellipticSquare ⟶ ellipticCurve)
    (hg : (prod.map ellipticNeg ellipticNeg : ellipticSquare ⟶ ellipticSquare) ≫ g =
      g ≫ ellipticNeg) (a : H^1(ellipticCurve; ℚ)) :
    pullbackCoh (prod.map ellipticNeg ellipticNeg : ellipticSquare ⟶ ellipticSquare) 1
        (pullbackCoh g 1 a) = -pullbackCoh g 1 a := by
  rw [← pullbackCoh_comp, hg, pullbackCoh_comp, pullbackCoh_ellipticNeg, pullbackCoh_neg']

/-- **`(f^*)² = −1` on `H¹(E × E; ℚ)`** for `f = ellipticWeilEndo = [i] × [i]³`, in the
spelling `−(1 : ℕ) • x` of the hypothesis of `finrank_weilSpace_of_sq` at `d = 1`:
`f ∘ f = [−1] × [−1]`, which acts by `−1` on the basis `b`. -/
theorem pullbackCoh_ellipticWeilEndo_sq (x : H^1(ellipticSquare; ℚ)) :
    pullbackCoh ellipticWeilEndo 1 (pullbackCoh ellipticWeilEndo 1 x) =
      -((1 : ℕ) : ℚ) • x := by
  rw [← pullbackCoh_comp, ellipticWeilEndo_comp_self, Nat.cast_one, neg_smul, one_smul]
  have h : pullbackCohLinear
      (prod.map ellipticNeg ellipticNeg : ellipticSquare ⟶ ellipticSquare) 1 =
        -LinearMap.id := by
    refine ellipticSquareH1Basis.ext fun k => ?_
    rw [coe_ellipticSquareH1Basis, pullbackCohLinear_apply, LinearMap.neg_apply,
      LinearMap.id_apply]
    fin_cases k
    · exact pullbackCoh_prodMap_ellipticNeg prod.fst (prod.map_fst _ _) _
    · exact pullbackCoh_prodMap_ellipticNeg prod.fst (prod.map_fst _ _) _
    · exact pullbackCoh_prodMap_ellipticNeg prod.snd (prod.map_snd _ _) _
    · exact pullbackCoh_prodMap_ellipticNeg prod.snd (prod.map_snd _ _) _
  exact congrArg (· x) h

/-- **The ranks of the two eigenspaces**: `finrank ℚ (weilSpace (E × E) f 1) = 2` and
`finrank ℚ (weilSpace (E × E) f (−1)) = 4`, from `finrank_weilSpace_of_sq` at `d = 1`. -/
theorem finrank_weilSpace_ellipticSquare_both :
    Module.finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2 ∧
      Module.finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo (-1)) = 4 := by
  have h := finrank_weilSpace_of_sq ellipticSquare ellipticWeilEndo 1 one_pos
    pullbackCoh_ellipticWeilEndo_sq finrank_deRham_one_ellipticSquare
    finrank_deRham_two_ellipticSquare span_deRhamCup_ellipticSquare
  rwa [Nat.cast_one] at h

/-- **`finrank ℚ (weilSpace (E × E) ([i] × [i]³) 1) = 2`.** -/
theorem finrank_weilSpace_ellipticSquare :
    Module.finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2 :=
  finrank_weilSpace_ellipticSquare_both.1

/-! ### The two explicit Weil classes -/

/-- **`w₁ = pr₁^* x₁ ∪ pr₂^* x₁ + pr₁^* x₂ ∪ pr₂^* x₂`**, that is `b₀ ∪ b₂ + b₁ ∪ b₃`. -/
def ellipticWeilClassOne : H^2(ellipticSquare; ℚ) :=
  cup (pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne)
      (pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne) 2 rfl +
    cup (pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo)
      (pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo) 2 rfl

/-- **`w₂ = pr₁^* x₁ ∪ pr₂^* x₂ − pr₁^* x₂ ∪ pr₂^* x₁`**, that is `b₀ ∪ b₃ − b₁ ∪ b₂`. -/
def ellipticWeilClassTwo : H^2(ellipticSquare; ℚ) :=
  cup (pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne)
      (pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo) 2 rfl -
    cup (pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo)
      (pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne) 2 rfl

/-- **`w₁ ∈ weilSpace (E × E) ([i] × [i]³) 1`**: `f^* w₁ = −w₁`. -/
theorem ellipticWeilClassOne_mem :
    ellipticWeilClassOne ∈ weilSpace ellipticSquare ellipticWeilEndo 1 :=
  weilClassOne_mem ellipticWeilEndo _ _ _ _ pullbackCoh_ellipticWeilEndo_b0
    pullbackCoh_ellipticWeilEndo_b1 pullbackCoh_ellipticWeilEndo_b2
    pullbackCoh_ellipticWeilEndo_b3

/-- **`w₂ ∈ weilSpace (E × E) ([i] × [i]³) 1`**: `f^* w₂ = −w₂`. -/
theorem ellipticWeilClassTwo_mem :
    ellipticWeilClassTwo ∈ weilSpace ellipticSquare ellipticWeilEndo 1 :=
  weilClassTwo_mem ellipticWeilEndo _ _ _ _ pullbackCoh_ellipticWeilEndo_b0
    pullbackCoh_ellipticWeilEndo_b1 pullbackCoh_ellipticWeilEndo_b2
    pullbackCoh_ellipticWeilEndo_b3

/-- `w₁ = b₀ ∪ b₂ + b₁ ∪ b₃` in the cups `ellipticSquareH2` of rung `elliptic-square-cohomology`. -/
theorem ellipticWeilClassOne_eq :
    ellipticWeilClassOne = ellipticSquareH2 ⟨(0, 2), by decide⟩ +
      ellipticSquareH2 ⟨(1, 3), by decide⟩ :=
  rfl

/-- `w₂ = b₀ ∪ b₃ − b₁ ∪ b₂` in the cups `ellipticSquareH2`. -/
theorem ellipticWeilClassTwo_eq :
    ellipticWeilClassTwo = ellipticSquareH2 ⟨(0, 3), by decide⟩ -
      ellipticSquareH2 ⟨(1, 2), by decide⟩ :=
  rfl

/-- **`w₁, w₂` are linearly independent**: in the independent cups `bᵢ ∪ bⱼ`
(`linearIndependent_ellipticSquareH2`, the family of `ellipticSquareH2Basis`) they sit on the
disjoint index pairs `{(0, 2), (1, 3)}` and `{(0, 3), (1, 2)}`. -/
theorem linearIndependent_ellipticWeilClass :
    LinearIndependent ℚ ![ellipticWeilClassOne, ellipticWeilClassTwo] := by
  rw [ellipticWeilClassOne_eq, ellipticWeilClassTwo_eq]
  exact linearIndependent_add_sub linearIndependent_ellipticSquareH2 (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- `H²(E × E; ℚ)` is finite-dimensional (rank six), so its Weil space is. -/
instance finiteDimensional_ellipticSquareH2 : FiniteDimensional ℚ H^2(ellipticSquare; ℚ) :=
  Module.Finite.of_basis ellipticSquareH2Basis

/-- **`w₁, w₂` span the Weil space**: they are two independent vectors in a space of rank 2. -/
theorem span_ellipticWeilClass :
    Submodule.span ℚ {ellipticWeilClassOne, ellipticWeilClassTwo} =
      weilSpace ellipticSquare ellipticWeilEndo 1 := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ellipticWeilClassOne_mem, ellipticWeilClassTwo_mem⟩
  · have : Module.Free ℚ H^2(ellipticSquare; ℚ) := Module.Free.of_divisionRing ℚ _
    rw [finrank_weilSpace_ellipticSquare, ← Matrix.range_cons_cons_empty,
      finrank_span_eq_card linearIndependent_ellipticWeilClass, Fintype.card_fin]

/-- **The basis `w₁, w₂` of `weilSpace (E × E) ([i] × [i]³) 1`.** -/
def ellipticWeilBasis : Module.Basis (Fin 2) ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := ![⟨ellipticWeilClassOne, ellipticWeilClassOne_mem⟩,
      ⟨ellipticWeilClassTwo, ellipticWeilClassTwo_mem⟩])
    (LinearIndependent.of_comp (weilSpace ellipticSquare ellipticWeilEndo 1).subtype (by
      convert linearIndependent_ellipticWeilClass using 1
      funext k
      fin_cases k <;> rfl))
    (by rw [Fintype.card_fin, finrank_weilSpace_ellipticSquare])

/-- The basis `ellipticWeilBasis` is `w₁, w₂`. -/
theorem coe_ellipticWeilBasis (k : Fin 2) :
    ((ellipticWeilBasis k : weilSpace ellipticSquare ellipticWeilEndo 1) :
      H^2(ellipticSquare; ℚ)) = ![ellipticWeilClassOne, ellipticWeilClassTwo] k := by
  rw [ellipticWeilBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  fin_cases k <;> rfl

/-- **Rung `weil-elliptic-square-nonzero`** as one `Prop`: for `f = ellipticWeilEndo = [i] × [i]³`
on `E × E`, the Weil space at `d = 1` (the `−1`-eigenspace of `f^*` on `H²(E × E; ℚ)`) has rank
2, contains `w₁ = pr₁^* x₁ ∪ pr₂^* x₁ + pr₁^* x₂ ∪ pr₂^* x₂` and
`w₂ = pr₁^* x₁ ∪ pr₂^* x₂ − pr₁^* x₂ ∪ pr₂^* x₁`, and these two classes are linearly independent
and span it. -/
theorem weil_elliptic_square_nonzero :
    Module.finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2 ∧
      ellipticWeilClassOne ∈ weilSpace ellipticSquare ellipticWeilEndo 1 ∧
      ellipticWeilClassTwo ∈ weilSpace ellipticSquare ellipticWeilEndo 1 ∧
      LinearIndependent ℚ ![ellipticWeilClassOne, ellipticWeilClassTwo] ∧
      Submodule.span ℚ {ellipticWeilClassOne, ellipticWeilClassTwo} =
        weilSpace ellipticSquare ellipticWeilEndo 1 :=
  ⟨finrank_weilSpace_ellipticSquare, ellipticWeilClassOne_mem, ellipticWeilClassTwo_mem,
    linearIndependent_ellipticWeilClass, span_ellipticWeilClass⟩

/-! ### Tests -/

/-- Test: `w₁ ≠ 0`. -/
theorem ellipticWeilClassOne_ne_zero : ellipticWeilClassOne ≠ 0 :=
  linearIndependent_ellipticWeilClass.ne_zero 0

/-- Test: `w₂ ≠ 0`. -/
theorem ellipticWeilClassTwo_ne_zero : ellipticWeilClassTwo ≠ 0 :=
  linearIndependent_ellipticWeilClass.ne_zero 1

/-- Test: the Weil space at `d = 1` is nonzero. -/
theorem weilSpace_ellipticSquare_ne_bot : weilSpace ellipticSquare ellipticWeilEndo 1 ≠ ⊥ := by
  intro h
  have := finrank_weilSpace_ellipticSquare
  rw [h, finrank_bot] at this
  exact absurd this (by norm_num)

/-- Test: the Weil space at `d = 1` is not all of `H²(E × E; ℚ)` (rank 2 against 6). -/
theorem weilSpace_ellipticSquare_ne_top : weilSpace ellipticSquare ellipticWeilEndo 1 ≠ ⊤ := by
  intro h
  have := finrank_weilSpace_ellipticSquare
  rw [h, finrank_top, finrank_ellipticSquareH2] at this
  exact absurd this (by norm_num)

/-- A class in both eigenspaces `−1` and `+1` of the same `f^*` is zero. -/
theorem eq_zero_of_mem_weilSpace_one_neg_one {Z : Over (Spec ↧ℂ)} (f : Z ⟶ Z)
    (w : H^2(Z; ℚ)) (h1 : w ∈ weilSpace Z f 1) (h2 : w ∈ weilSpace Z f (-1)) : w = 0 := by
  rw [mem_weilSpace_one_iff] at h1
  rw [mem_weilSpace_iff, neg_neg, one_smul, h1] at h2
  have h3 : (2 : ℚ) • w = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel w
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- Sign test: `w₁` does not lie in the `+1`-eigenspace `weilSpace (E × E) f (−1)`. -/
theorem ellipticWeilClassOne_not_mem_neg :
    ellipticWeilClassOne ∉ weilSpace ellipticSquare ellipticWeilEndo (-1) := fun h =>
  ellipticWeilClassOne_ne_zero
    (eq_zero_of_mem_weilSpace_one_neg_one _ _ ellipticWeilClassOne_mem h)

/-- Sign test: `w₂` does not lie in the `+1`-eigenspace `weilSpace (E × E) f (−1)`. -/
theorem ellipticWeilClassTwo_not_mem_neg :
    ellipticWeilClassTwo ∉ weilSpace ellipticSquare ellipticWeilEndo (-1) := fun h =>
  ellipticWeilClassTwo_ne_zero
    (eq_zero_of_mem_weilSpace_one_neg_one _ _ ellipticWeilClassTwo_mem h)

end HodgeLadder.Tests
