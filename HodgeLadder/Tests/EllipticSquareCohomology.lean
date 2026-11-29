module

public import HodgeLadder.Tests.EllipticCurveCohomology
public import HodgeLadder.Tests.EllipticSquareWitness
public import HodgeLadder.Hodge.DeRhamRationalBaseChange
public import HodgeLadder.Hodge.DeRhamRationalSpan
public import HodgeLadder.Hodge.DeRhamCup

/-!
# The cohomology of `E × E` in degrees one and two

Rung `elliptic-square-cohomology` (node C8 of `docs/notes/2026-11-27-t1-plan.md`). On
`ellipticSquare = E ⨯ E` (rung `elliptic-square-witness`) with projections `pr₁ = prod.fst`,
`pr₂ = prod.snd`, write `b = (b₀, b₁, b₂, b₃) = (pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂)`, with
`x₁, x₂` the basis of `H¹(E; ℚ)` of rung `elliptic-curve-cohomology` and `^*` the ladder's
`Cup.pullbackCoh`.

* The chart `H = ellipticSquareTorusHomeo : (E × E)(ℂ) ≃ₜ T⁴` is `pointProdHomeomorph`
  (rung `complex-points-prod`, the pair of projections) followed by
  `prodTorusHomeo h h` for `h = ellipticTorusHomeo`, first factor first.
* `Ψ bₖ = homeoWinding H k` (`rationalCohomology_ellipticSquareH1`): Ψ naturality (rung
  `pullback-singular-naturality`) and `Ψ xⱼ = homeoWinding h (j − 1)` move `bₖ` to the singular
  pullback of `homeoWinding h` along `pr₁` or `pr₂`, which is the coordinate `castAdd` or `natAdd`
  of `H` (`homeoWinding_ellipticSquare_castAdd`, `_natAdd`).
* So `b` is a basis of `H¹(E × E; ℚ)` (transport of `torus-singular-cohomology` along `Ψ` and
  `H`), and the six cups `bᵢ ∪ bⱼ`, `i < j`, span `H²(E × E; ℚ)`, since
  `Ψ (bᵢ ∪ bⱼ) = −H^* (aᵢ ⌣ aⱼ)` (`cup_singular_comparison'`) and the `H^* (aᵢ ⌣ aⱼ)` span.
* Through `ι = fieldToDeRhamCohomology ℚ` and the base change `ℂ ⊗_ℚ H^n ≅ H_dR^n` (rung
  `de-rham-rational-base-change`): `finrank ℂ H_dR^1(E × E) = 4`, the four classes `ι bₖ` are a
  `ℂ`-basis of `H_dR^1`, and the products `deRhamCup x y` of classes `x, y ∈ H_dR^1` span
  `H_dR^2` (`ι (α ∪ β) = deRhamCup (ι α) (ι β)`, `fieldToDeRhamCohomology_cup`). These are the
  rank and span hypotheses of `weilSpace_le_hodge_of_rank_span` (rung `weil-surface-reduction`)
  at `A = ellipticSquare`, in the same spelling.

## Sign

Every statement of the rung except `rationalCohomology_ellipticSquareH2` is a basis or span
statement, insensitive to signs of individual vectors. The one sign that appears is
`Ψ (bᵢ ∪ bⱼ) = −H^* (aᵢ ⌣ aⱼ)` for every `i < j`, the `(−1)^{1·1}` of the cup comparison, the
same sign as `Ψ (x₁ ∪ x₂) = −h^* (a₀ ⌣ a₁)` on `E` (`rationalCohomology_cup_ellipticWinding`). The
index order is `b₀ ↔ Fin.castAdd 2 0`, `b₁ ↔ Fin.castAdd 2 1`, `b₂ ↔ Fin.natAdd 2 0`,
`b₃ ↔ Fin.natAdd 2 1`: first factor first, `x₁` before `x₂`.

## Main definitions

* `HodgeLadder.Tests.ellipticSquareTorusHomeo`: the chart `(E × E)(ℂ) ≃ₜ T⁴`.
* `HodgeLadder.Tests.ellipticSquareH1`: `![pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂]`.
* `HodgeLadder.Tests.ellipticSquareH2`: the cups `bᵢ ∪ bⱼ`, `i < j`.
* `HodgeLadder.Tests.ellipticSquarePsi`: `Ψ` on `E × E` as a `ℚ`-linear equivalence.
* `HodgeLadder.Tests.ellipticSquareH1Basis`: the basis `b` of `H¹(E × E; ℚ)`.

## Main results

* `HodgeLadder.Tests.rationalCohomology_ellipticSquareH1`, `symm_homeoWinding_ellipticSquare`.
* `HodgeLadder.Tests.linearIndependent_ellipticSquareH1`, `span_ellipticSquareH1`,
  `finrank_ellipticSquareH1`.
* `HodgeLadder.Tests.rationalCohomology_ellipticSquareH2`, `span_ellipticSquareH2`.
* `HodgeLadder.Tests.finrank_deRham_one_ellipticSquare`,
  `span_fieldToDeRhamCohomology_ellipticSquareH1`,
  `linearIndependent_fieldToDeRhamCohomology_ellipticSquareH1`, `span_deRhamCup_ellipticSquare`.
* `HodgeLadder.Tests.elliptic_square_cohomology`: the rung as one `Prop`.
* Test: `ellipticSquareH1_fst_ne_snd` (`pr₁^* x₁ ≠ pr₂^* x₁`).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexPoint HodgeLadder.Cup
  AlgebraicTopology.Singular

namespace HodgeLadder.Tests

open HodgeLadder.Weierstrass HodgeLadder.ComplexPointProd

/-- Every open subset of `E(ℂ)` is paracompact, as a local instance for `Ψ` on `E`. -/
local instance : ∀ U : TopologicalSpace.Opens (ComplexPoint ellipticCurve), ParacompactSpace U :=
  ellipticCurve_openParacompactSpace

/-- Every open subset of `(E × E)(ℂ)` is paracompact, as a local instance for `Ψ` on `E × E`. -/
local instance : ∀ U : TopologicalSpace.Opens (ComplexPoint ellipticSquare), ParacompactSpace U :=
  ellipticSquare_openParacompactSpace

/-- **The chart `H : (E × E)(ℂ) ≃ₜ T⁴`**: `pointProdHomeomorph` (the pair of projections) to
`E(ℂ) × E(ℂ)`, then `prodTorusHomeo h h` for `h = ellipticTorusHomeo`, first factor first. -/
def ellipticSquareTorusHomeo : TopCat.of (ComplexPoint ellipticSquare) ≃ₜ Torus.torus 4 :=
  (pointProdHomeomorph ellipticCurve ellipticCurve).trans
    (Torus.prodTorusHomeo ellipticTorusHomeo ellipticTorusHomeo)

/-- The four classes `pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂` of `H¹(E × E; ℚ)`. -/
abbrev ellipticSquareH1 : Fin 4 → H^1(ellipticSquare; ℚ) :=
  ![pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne,
    pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo,
    pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne,
    pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingTwo]

/-- `H` reads as `Fin.append (h (pr₁ z)) (h (pr₂ z))`: the coordinate `Fin.castAdd 2 i` of `H`
gives `pr₁^* (homeoWinding h i)` in singular `H¹`. -/
theorem homeoWinding_ellipticSquare_castAdd (i : Fin 2) :
    Torus.homeoWinding ellipticSquareTorusHomeo (Fin.castAdd 2 i) =
      cohomologyMap ℚ 1 (pointMap (prod.fst : ellipticSquare ⟶ ellipticCurve))
        (Torus.homeoWinding ellipticTorusHomeo i) := by
  rw [Torus.homeoWinding, Torus.homeoWinding, windingClass_comp]
  refine windingClass_ext _ _ fun y => ?_
  simp [ellipticSquareTorusHomeo, Torus.prodTorusHomeo, Torus.coordChar, Fin.appendHomeomorph,
    Fin.appendEquiv]
  rfl

/-- The coordinate `Fin.natAdd 2 i` of `H` gives `pr₂^* (homeoWinding h i)` in singular `H¹`. -/
theorem homeoWinding_ellipticSquare_natAdd (i : Fin 2) :
    Torus.homeoWinding ellipticSquareTorusHomeo (Fin.natAdd 2 i) =
      cohomologyMap ℚ 1 (pointMap (prod.snd : ellipticSquare ⟶ ellipticCurve))
        (Torus.homeoWinding ellipticTorusHomeo i) := by
  rw [Torus.homeoWinding, Torus.homeoWinding, windingClass_comp]
  refine windingClass_ext _ _ fun y => ?_
  simp [ellipticSquareTorusHomeo, Torus.prodTorusHomeo, Torus.coordChar, Fin.appendHomeomorph,
    Fin.appendEquiv, -Fin.natAdd_eq_addNat]
  rfl

/-- **`Ψ bₖ = homeoWinding H k`** for `b = (pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂)`: the four
classes are the transported torus classes, in this index order. Exact, sign `+`. -/
theorem rationalCohomology_ellipticSquareH1 (k : Fin 4) :
    rationalCohomologyAddEquivSingularCohomology ellipticSquare 1 (ellipticSquareH1 k) =
      Torus.homeoWinding ellipticSquareTorusHomeo k := by
  fin_cases k
  · show rationalCohomologyAddEquivSingularCohomology ellipticSquare 1
        (pullbackCoh prod.fst 1 ellipticWindingOne) = _
    rw [Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh,
      rationalCohomology_sheafWindingClass_angleOne]
    exact (homeoWinding_ellipticSquare_castAdd 0).symm
  · show rationalCohomologyAddEquivSingularCohomology ellipticSquare 1
        (pullbackCoh prod.fst 1 ellipticWindingTwo) = _
    rw [Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh,
      rationalCohomology_sheafWindingClass_angleTwo]
    exact (homeoWinding_ellipticSquare_castAdd 1).symm
  · show rationalCohomologyAddEquivSingularCohomology ellipticSquare 1
        (pullbackCoh prod.snd 1 ellipticWindingOne) = _
    rw [Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh,
      rationalCohomology_sheafWindingClass_angleOne]
    exact (homeoWinding_ellipticSquare_natAdd 0).symm
  · show rationalCohomologyAddEquivSingularCohomology ellipticSquare 1
        (pullbackCoh prod.snd 1 ellipticWindingTwo) = _
    rw [Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh,
      rationalCohomology_sheafWindingClass_angleTwo]
    exact (homeoWinding_ellipticSquare_natAdd 1).symm

/-- Upstream's comparison `Ψ : Hⁿ(E × E; ℚ) → Hⁿ((E × E)(ℂ); ℚ)` as a `ℚ`-linear equivalence
(`map_rat_smul`), the term of upstream's `rationalCohomologyLinearEquivSingularCohomology` at
`ellipticSquare`, restated as for `ellipticPsi` because that module is unbuilt in the package
cache. -/
abbrev ellipticSquarePsi (n : ℕ) :
    H^n(ellipticSquare; ℚ) ≃ₗ[ℚ] Cohomology ℚ (TopCat.of (ComplexPoint ellipticSquare)) n :=
  (rationalCohomologyAddEquivSingularCohomology ellipticSquare n).toLinearEquiv
    (map_rat_smul (rationalCohomologyAddEquivSingularCohomology ellipticSquare n))

/-- `Ψ⁻¹ ∘ homeoWinding H = ellipticSquareH1`. -/
theorem symm_homeoWinding_ellipticSquare :
    (ellipticSquarePsi 1).symm ∘ Torus.homeoWinding ellipticSquareTorusHomeo =
      ellipticSquareH1 := by
  funext k
  exact (LinearEquiv.symm_apply_eq _).2 (rationalCohomology_ellipticSquareH1 k).symm

/-- **The four classes are linearly independent** in `H¹(E × E; ℚ)`. -/
theorem linearIndependent_ellipticSquareH1 : LinearIndependent ℚ ellipticSquareH1 := by
  rw [← symm_homeoWinding_ellipticSquare]
  exact (Torus.linearIndependent_windingClass_of_homeomorph ellipticSquareTorusHomeo).map' _
    (ellipticSquarePsi 1).symm.ker

/-- **The four classes span** `H¹(E × E; ℚ)`. -/
theorem span_ellipticSquareH1 : Submodule.span ℚ (Set.range ellipticSquareH1) = ⊤ := by
  have h := Submodule.map_span (ellipticSquarePsi 1).symm.toLinearMap
    (Set.range (Torus.homeoWinding ellipticSquareTorusHomeo))
  rw [Torus.span_windingClass_of_homeomorph, Submodule.map_top, LinearEquiv.range] at h
  rw [← symm_homeoWinding_ellipticSquare, Set.range_comp]
  exact h.symm

/-- **The basis `pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂` of `H¹(E × E; ℚ)`.** -/
def ellipticSquareH1Basis : Module.Basis (Fin 4) ℚ H^1(ellipticSquare; ℚ) :=
  Module.Basis.mk linearIndependent_ellipticSquareH1 span_ellipticSquareH1.ge

/-- The basis `ellipticSquareH1Basis` is `ellipticSquareH1`. -/
theorem coe_ellipticSquareH1Basis : ⇑ellipticSquareH1Basis = ellipticSquareH1 :=
  Module.Basis.coe_mk _ _

/-- **`dim H¹(E × E; ℚ) = 4`.** -/
theorem finrank_ellipticSquareH1 : Module.finrank ℚ H^1(ellipticSquare; ℚ) = 4 := by
  rw [Module.finrank_eq_card_basis ellipticSquareH1Basis, Fintype.card_fin]

/-- The six cups `bᵢ ∪ bⱼ`, `i < j`, of the four classes `b = ellipticSquareH1`. -/
abbrev ellipticSquareH2 (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) : H^2(ellipticSquare; ℚ) :=
  cup (ellipticSquareH1 p.1.1) (ellipticSquareH1 p.1.2) 2 rfl

/-- **`Ψ (bᵢ ∪ bⱼ) = −H^* (aᵢ ⌣ aⱼ)`** for `i < j`, the sign `(−1)^{1·1}` of
`cup_singular_comparison'`. Exact. -/
theorem rationalCohomology_ellipticSquareH2 (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) :
    rationalCohomologyAddEquivSingularCohomology ellipticSquare 2 (ellipticSquareH2 p) =
      -Torus.homeoCup ellipticSquareTorusHomeo p := by
  rw [cup_singular_comparison' ellipticSquare (p := 1) (q := 1) (n := 2), 
    rationalCohomology_ellipticSquareH1, rationalCohomology_ellipticSquareH1, Torus.homeoCup]
  simp

/-- **The six cups `bᵢ ∪ bⱼ`, `i < j`, span `H²(E × E; ℚ)`.** Sign-insensitive: `Ψ⁻¹` carries
the spanning family `H^* (aᵢ ⌣ aⱼ)` to `−(bᵢ ∪ bⱼ)`. -/
theorem span_ellipticSquareH2 : Submodule.span ℚ (Set.range ellipticSquareH2) = ⊤ := by
  have h := Submodule.map_span (ellipticSquarePsi 2).symm.toLinearMap
    (Set.range (Torus.homeoCup ellipticSquareTorusHomeo))
  rw [Torus.span_cupWinding_of_homeomorph, Submodule.map_top, LinearEquiv.range] at h
  rw [eq_top_iff, h, Submodule.span_le]
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  have : (ellipticSquarePsi 2).symm (Torus.homeoCup ellipticSquareTorusHomeo p) =
      -ellipticSquareH2 p := by
    rw [LinearEquiv.symm_apply_eq, map_neg]
    exact (neg_eq_iff_eq_neg.2 (rationalCohomology_ellipticSquareH2 p)).symm
  rw [LinearEquiv.coe_coe, this]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨p, rfl⟩)

/-- **`finrank ℂ H_dR^1(E × E) = 4`**: `finrank ℂ H_dR^1 = finrank ℚ H¹(E × E; ℚ)`
(`finrank_deRham_eq_finrank_rat`), and `H¹(E × E; ℚ) ≅ H¹(T⁴; ℚ) = ℚ⁴` through `Ψ` and `H`. -/
theorem finrank_deRham_one_ellipticSquare : Module.finrank ℂ H_dR^1(ellipticSquare) = 4 := by
  refine (finrank_deRham_eq_finrank_rat ellipticSquare 1).trans ?_
  rw [(ellipticSquarePsi 1).finrank_eq,
    Torus.finrank_cohomology_one_of_homeomorph ellipticSquareTorusHomeo]

/-- **The four classes `ι bₖ` span `H_dR^1(E × E)` over `ℂ`**, for
`ι = fieldToDeRhamCohomology ℚ ellipticSquare 1`: `H_dR^1` is the `ℂ`-span of `ι (H¹(E × E; ℚ))`
and `ι` is `ℚ`-linear. -/
theorem span_fieldToDeRhamCohomology_ellipticSquareH1 :
    Submodule.span ℂ
      (Set.range fun k => fieldToDeRhamCohomology ℚ ellipticSquare 1 (ellipticSquareH1 k)) = ⊤ := by
  rw [eq_top_iff, ← span_range_fieldToDeRhamCohomology_rat ellipticSquare 1, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  have hα : α ∈ Submodule.span ℚ (Set.range ellipticSquareH1) := by
    rw [span_ellipticSquareH1]; trivial
  induction hα using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact Submodule.subset_span ⟨k, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx =>
    rw [fieldToDeRhamCohomology_smul]
    exact Submodule.smul_of_tower_mem _ q hx

/-- **The four classes `ι bₖ` are `ℂ`-linearly independent in `H_dR^1(E × E)`**: four vectors
spanning a space of dimension 4. With `span_fieldToDeRhamCohomology_ellipticSquareH1` they are a
`ℂ`-basis. -/
theorem linearIndependent_fieldToDeRhamCohomology_ellipticSquareH1 :
    LinearIndependent ℂ
      fun k => fieldToDeRhamCohomology ℚ ellipticSquare 1 (ellipticSquareH1 k) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank
    span_fieldToDeRhamCohomology_ellipticSquareH1.ge
    ((Fintype.card_fin 4).trans finrank_deRham_one_ellipticSquare.symm)

/-- **`H_dR^2(E × E)` is spanned over `ℂ` by the products `deRhamCup x y` of classes
`x, y ∈ H_dR^1(E × E)`**, the span hypothesis of `weilSpace_le_hodge_of_rank_span` at
`ellipticSquare`, in its spelling: `H_dR^2` is the `ℂ`-span of `ι (H²(E × E; ℚ))`, which is the
`ℚ`-span of the `ι (bᵢ ∪ bⱼ) = deRhamCup (ι bᵢ) (ι bⱼ)`. -/
theorem span_deRhamCup_ellipticSquare :
    Submodule.span ℂ (Set.image2 (fun x y : H_dR^1(ellipticSquare) => deRhamCup x y 2
      (by norm_num)) Set.univ Set.univ) = ⊤ := by
  rw [eq_top_iff, ← span_range_fieldToDeRhamCohomology_rat ellipticSquare 2, Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  have hα : α ∈ Submodule.span ℚ (Set.range ellipticSquareH2) := by
    rw [span_ellipticSquareH2]; trivial
  induction hα using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    rw [fieldToDeRhamCohomology_cup]
    exact Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul q x _ hx =>
    rw [fieldToDeRhamCohomology_smul]
    exact Submodule.smul_of_tower_mem _ q hx

/-- **Rung `elliptic-square-cohomology`** as one `Prop`: `pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂`
is a basis of `H¹(E × E; ℚ)`, the cups of these with `i < j` span `H²(E × E; ℚ)`,
`finrank ℂ H_dR^1(E × E) = 4`, and the products `deRhamCup x y` of `H_dR^1` classes span
`H_dR^2(E × E)`. -/
theorem elliptic_square_cohomology :
    LinearIndependent ℚ ellipticSquareH1 ∧
      Submodule.span ℚ (Set.range ellipticSquareH1) = ⊤ ∧
      Submodule.span ℚ (Set.range ellipticSquareH2) = ⊤ ∧
      Module.finrank ℂ H_dR^1(ellipticSquare) = 4 ∧
      Submodule.span ℂ (Set.image2 (fun x y : H_dR^1(ellipticSquare) => deRhamCup x y 2
        (by norm_num)) Set.univ Set.univ) = ⊤ :=
  ⟨linearIndependent_ellipticSquareH1, span_ellipticSquareH1, span_ellipticSquareH2,
    finrank_deRham_one_ellipticSquare, span_deRhamCup_ellipticSquare⟩

/-! ### Tests -/

/-- Test: `pr₁^* x₁ ≠ pr₂^* x₁`, so the two factors give different classes (false if the chart
read one factor twice). -/
theorem ellipticSquareH1_fst_ne_snd :
    pullbackCoh (prod.fst : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne ≠
      pullbackCoh (prod.snd : ellipticSquare ⟶ ellipticCurve) 1 ellipticWindingOne :=
  linearIndependent_ellipticSquareH1.injective.ne (by decide : (0 : Fin 4) ≠ 2)

end HodgeLadder.Tests
