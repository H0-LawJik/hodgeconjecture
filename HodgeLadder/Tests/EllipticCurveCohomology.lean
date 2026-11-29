module

public import HodgeLadder.Tests.EllipticCupOddDegree
public import HodgeLadder.Pullback.SingularNaturality
public import HodgeLadder.Torus.Singular.Pullback

/-!
# The rational cohomology of `E : y²z = x³ − xz²` and the action of `[i]`

Rung `elliptic-curve-cohomology` (node C7 of `docs/notes/2026-11-27-t1-plan.md`). Let
`h = ψ ∘ Φ⁻¹ : E(ℂ) ≃ₜ T²` be `ellipticTorusHomeo` (rung `elliptic-curve-torus-data`), with
`Φ : ℂ ⧸ Λ ≃ₜ E(ℂ)` the uniformization and `ψ (mk z) = (Re z / c, Im z / c)` the coordinates in
the basis `(ω₁, ω₂) = (c, ic)` of `Λ = cℤ[i]`. Write `x₁, x₂ ∈ H¹(E; ℚ)` for the sheaf winding
classes of the angle functions `g₁, g₂` (`Cup.sheafWindingClass`, the preimages under upstream's
comparison `Ψ` of singular winding classes), and `[i]^*` for the pullback `Cup.pullbackCoh` along
`ellipticI : E ⟶ E`, `(x, y) ↦ (−x, iy)` (rung `elliptic-curve-cm`).

* `x₁, x₂` is a basis of `H¹(E; ℚ)`: `Ψ xₖ = homeoWinding h (k − 1)` (the bridge of
  `elliptic-curve-torus-data`), and the transported winding classes are a basis of `H¹(E(ℂ); ℚ)`
  (rung `torus-singular-cohomology`); `Ψ` is `ℚ`-linear.
* `H²(E; ℚ) = ℚ (x₁ ∪ x₂)`: `dim H²(E; ℚ) = dim H²(T²; ℚ) = 1`, and `x₁ ∪ x₂ ≠ 0`
  (rung `cup-odd-degree-test`).
* `[i]^* x₁ = −x₂`, `[i]^* x₂ = x₁`: `Φ (mk (iz)) = [i] (Φ (mk z))`
  (`ellipticUniformization_I_mul`) and `ψ (mk (iz)) = rot (ψ (mk z))`
  (`ellipticQuotientTorus_I_mul`) give `h ∘ [i] = rot ∘ h`; then
  `homeoWinding_pullback_of_comm_rot` (rung `winding-class-pullback`) on the singular side, moved
  to `H¹(E; ℚ)` by naturality of `Ψ` (rung `pullback-singular-naturality`).
* `([i]^*)² = −1` on `H¹(E; ℚ)`: `[i]^*` is conjugate through `h` and `Ψ` to `rot^*`, and
  `(rot^*)² = −1` (`rot_pullback_sq`).

## Sign

The matrix of `[i]^*` on `(x₁, x₂)` is `x₁ ↦ −x₂`, `x₂ ↦ x₁`, exact. It is fixed by the basis
`(ω₁, ω₂) = (c, ic)` (`Im (ω₂ / ω₁) = 1 > 0`), on whose coordinates multiplication by `i` is
`rot (s, t) = (−t, s)`, and by the index order `g₁ ↔ coordinate 0 ↔ ω₁` (rows "Winding-class
pullback and the rotation of T²" and "Torus data on E" of `docs/conventions.md`). For
`(ω₁, ω₂) = (c, −ic)` the conjugate would be `rot⁻¹` and the signs would swap; the test
`pullbackCoh_ellipticI_windingOne_ne` separates the two (`[i]^* x₁ ≠ x₂`). `([i]^*)² = −1` holds for
both. No `2πi` enters: every relation is homogeneous in winding classes.

## Main definitions

* `HodgeLadder.Tests.ellipticWindingOne`, `HodgeLadder.Tests.ellipticWindingTwo`: `x₁, x₂` in
  `H¹(E; ℚ)`.
* `HodgeLadder.Tests.ellipticPsi`: `Ψ` as a `ℚ`-linear equivalence.
* `HodgeLadder.Tests.ellipticH1Basis`, `HodgeLadder.Tests.ellipticH2Basis`: the bases `x₁, x₂`
  of `H¹(E; ℚ)` and `x₁ ∪ x₂` of `H²(E; ℚ)`.

## Main results

* `HodgeLadder.Tests.ellipticTorusHomeo_ellipticI`: `h ∘ [i] = rot ∘ h`.
* `HodgeLadder.Tests.linearIndependent_ellipticH1`, `span_ellipticH1`, `finrank_ellipticH1`.
* `HodgeLadder.Tests.finrank_ellipticH2`, `span_ellipticH2`.
* `HodgeLadder.Tests.rationalCohomology_cup_ellipticWinding`: `Ψ (x₁ ∪ x₂) = −h^* (a₀ ⌣ a₁)`.
* `HodgeLadder.Tests.pullbackCoh_ellipticI_windingOne`, `pullbackCoh_ellipticI_windingTwo`: the
  action of `[i]^*`.
* `HodgeLadder.Tests.pullbackCoh_ellipticI_sq`: `([i]^*)² = −1` on `H¹(E; ℚ)`.
* `HodgeLadder.Tests.elliptic_curve_cohomology`: the rung as one `Prop`.
* Tests: `pullbackCoh_ellipticI_windingOne_ne` (the sign),
  `pullbackCoh_ellipticI_windingOne_order_four`, `ellipticWindingOne_ne_ellipticWindingTwo`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry ComplexPoint HodgeLadder.Cup AlgebraicTopology.Singular

namespace HodgeLadder.Tests

open HodgeLadder.Weierstrass

/-- Every open subset of `E(ℂ)` is paracompact (`ellipticCurve_openParacompactSpace`), as a local
instance for upstream's comparison `Ψ`. -/
local instance : ∀ U : TopologicalSpace.Opens (ComplexPoint ellipticCurve), ParacompactSpace U :=
  ellipticCurve_openParacompactSpace

/-- **`x₁ ∈ H¹(E; ℚ)`**, the sheaf winding class of `g₁ = θ ∘ pr₀ ∘ h`. -/
abbrev ellipticWindingOne : H^1(ellipticCurve; ℚ) :=
  sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero

/-- **`x₂ ∈ H¹(E; ℚ)`**, the sheaf winding class of `g₂ = θ ∘ pr₁ ∘ h`. -/
abbrev ellipticWindingTwo : H^1(ellipticCurve; ℚ) :=
  sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero

/-- Upstream's comparison `Ψ : Hⁿ(E; ℚ) → Hⁿ(E(ℂ); ℚ)` as a `ℚ`-linear equivalence: an additive
map between `ℚ`-vector spaces is `ℚ`-linear (`map_rat_smul`). The term is upstream's
`rationalCohomologyLinearEquivSingularCohomology ellipticCurve n` (library `Other`,
`SingularComparison.lean`), restated because that module is unbuilt in the package cache; the
two agree by `rfl`. -/
abbrev ellipticPsi (n : ℕ) :
    H^n(ellipticCurve; ℚ) ≃ₗ[ℚ] Cohomology ℚ (TopCat.of (ComplexPoint ellipticCurve)) n :=
  (rationalCohomologyAddEquivSingularCohomology ellipticCurve n).toLinearEquiv
    (map_rat_smul (rationalCohomologyAddEquivSingularCohomology ellipticCurve n))

/-- `ellipticPsi n` applies upstream's `Ψ`, by `rfl`. -/
theorem ellipticPsi_apply (n : ℕ) (x : H^n(ellipticCurve; ℚ)) :
    ellipticPsi n x = rationalCohomologyAddEquivSingularCohomology ellipticCurve n x :=
  rfl

/-! ### The basis of `H¹` -/

/-- **`Ψ⁻¹ ∘ homeoWinding h = ![x₁, x₂]`**: the transported torus classes are `x₁, x₂`, with
`x₁ ↔ index 0`. -/
theorem symm_homeoWinding_eq :
    (ellipticPsi 1).symm ∘ Torus.homeoWinding ellipticTorusHomeo =
      ![ellipticWindingOne, ellipticWindingTwo] := by
  funext i
  fin_cases i
  · show (ellipticPsi 1).symm (Torus.homeoWinding ellipticTorusHomeo 0) = ellipticWindingOne
    rw [LinearEquiv.symm_apply_eq, ellipticPsi_apply, rationalCohomology_sheafWindingClass_angleOne]
  · show (ellipticPsi 1).symm (Torus.homeoWinding ellipticTorusHomeo 1) = ellipticWindingTwo
    rw [LinearEquiv.symm_apply_eq, ellipticPsi_apply, rationalCohomology_sheafWindingClass_angleTwo]

/-- **`x₁, x₂` are linearly independent in `H¹(E; ℚ)`.** -/
theorem linearIndependent_ellipticH1 :
    LinearIndependent ℚ ![ellipticWindingOne, ellipticWindingTwo] := by
  rw [← symm_homeoWinding_eq]
  exact (Torus.linearIndependent_windingClass_of_homeomorph ellipticTorusHomeo).map' _
    (ellipticPsi 1).symm.ker

/-- **`x₁, x₂` span `H¹(E; ℚ)`.** -/
theorem span_ellipticH1 :
    Submodule.span ℚ (Set.range ![ellipticWindingOne, ellipticWindingTwo]) = ⊤ := by
  have h := Submodule.map_span (ellipticPsi 1).symm.toLinearMap
    (Set.range (Torus.homeoWinding ellipticTorusHomeo))
  rw [Torus.span_windingClass_of_homeomorph, Submodule.map_top, LinearEquiv.range] at h
  rw [← symm_homeoWinding_eq, Set.range_comp]
  exact h.symm

/-- **The basis `x₁, x₂` of `H¹(E; ℚ)`.** -/
def ellipticH1Basis : Module.Basis (Fin 2) ℚ H^1(ellipticCurve; ℚ) :=
  Module.Basis.mk linearIndependent_ellipticH1 span_ellipticH1.ge

/-- The basis `ellipticH1Basis` is `![x₁, x₂]`. -/
theorem coe_ellipticH1Basis : ⇑ellipticH1Basis = ![ellipticWindingOne, ellipticWindingTwo] :=
  Module.Basis.coe_mk _ _

/-- **`dim H¹(E; ℚ) = 2`.** -/
theorem finrank_ellipticH1 : Module.finrank ℚ H^1(ellipticCurve; ℚ) = 2 := by
  rw [Module.finrank_eq_card_basis ellipticH1Basis, Fintype.card_fin]

/-! ### `H² = ℚ (x₁ ∪ x₂)` -/

/-- **`dim H²(E; ℚ) = 1`**, through `Ψ` and `dim H²(T²; ℚ) = 2.choose 2`. -/
theorem finrank_ellipticH2 : Module.finrank ℚ H^2(ellipticCurve; ℚ) = 1 := by
  rw [(ellipticPsi 2).finrank_eq,
    Torus.finrank_cohomology_two_of_homeomorph ellipticTorusHomeo]
  rfl

/-- **`H²(E; ℚ) = ℚ (x₁ ∪ x₂)`**: the line through the nonzero class `x₁ ∪ x₂` is everything. -/
theorem span_ellipticH2 : Submodule.span ℚ {cup ellipticWindingOne ellipticWindingTwo 2 rfl} = ⊤ :=
  (finrank_eq_one_iff_of_nonzero _ elliptic_cup_ne_zero).1 finrank_ellipticH2

/-- **The basis `x₁ ∪ x₂` of `H²(E; ℚ)`.** -/
def ellipticH2Basis : Module.Basis (Fin 1) ℚ H^2(ellipticCurve; ℚ) :=
  Module.Basis.mk (v := ![cup ellipticWindingOne ellipticWindingTwo 2 rfl])
    (linearIndependent_unique_iff.mpr elliptic_cup_ne_zero)
    (by rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty]; exact span_ellipticH2.ge)

/-- The basis `ellipticH2Basis` is `![x₁ ∪ x₂]`. -/
theorem coe_ellipticH2Basis :
    ⇑ellipticH2Basis = ![cup ellipticWindingOne ellipticWindingTwo 2 rfl] :=
  Module.Basis.coe_mk _ _

/-- **`Ψ (x₁ ∪ x₂) = −h^* (a₀ ⌣ a₁)`**: the sheaf generator of `H²(E; ℚ)` goes to minus the
transported torus cup, the `(−1)^{1·1}` of `cup_singular_comparison'`. For
`elliptic-square-cohomology` and any orientation statement on `H²(E)`. -/
theorem rationalCohomology_cup_ellipticWinding :
    rationalCohomologyAddEquivSingularCohomology ellipticCurve 2
        (cup ellipticWindingOne ellipticWindingTwo 2 rfl) =
      -Torus.homeoCup ellipticTorusHomeo ⟨(0, 1), by decide⟩ := by
  rw [cup_singular_comparison' ellipticCurve (p := 1) (q := 1) (n := 2) ellipticWindingOne
      ellipticWindingTwo rfl, rationalCohomology_sheafWindingClass_angleOne,
    rationalCohomology_sheafWindingClass_angleTwo, Torus.homeoCup]
  simp

/-! ### The action of `[i]` -/

/-- **`h ∘ [i] = rot ∘ h`** for `h = ψ ∘ Φ⁻¹`, from `Φ (mk (iz)) = [i] (Φ (mk z))` and
`ψ (mk (iz)) = rot (ψ (mk z))`. -/
theorem ellipticTorusHomeo_ellipticI (y : TopCat.of (ComplexPoint ellipticCurve)) :
    ellipticTorusHomeo (pointMap ellipticI y) = Torus.rot (ellipticTorusHomeo y) := by
  obtain ⟨q, rfl⟩ := ellipticUniformization.surjective y
  induction q using QuotientAddGroup.induction_on with
  | H z =>
    change ellipticQuotientTorus (ellipticUniformization.symm
        (Point.continuousMap ellipticI (ellipticUniformization _))) =
      Torus.rot (ellipticQuotientTorus (ellipticUniformization.symm (ellipticUniformization _)))
    rw [← ellipticUniformization_I_mul, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply, ellipticQuotientTorus_I_mul]

/-- **`[i]^* x₁ = −x₂`** in `H¹(E; ℚ)`. Exact. -/
theorem pullbackCoh_ellipticI_windingOne :
    pullbackCoh ellipticI 1 ellipticWindingOne = -ellipticWindingTwo := by
  apply (rationalCohomologyAddEquivSingularCohomology ellipticCurve 1).injective
  rw [HodgeLadder.Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh, map_neg,
    rationalCohomology_sheafWindingClass_angleOne, rationalCohomology_sheafWindingClass_angleTwo]
  exact (Torus.homeoWinding_pullback_of_comm_rot ellipticTorusHomeo (pointMap ellipticI)
    ellipticTorusHomeo_ellipticI).1

/-- **`[i]^* x₂ = x₁`** in `H¹(E; ℚ)`. Exact. -/
theorem pullbackCoh_ellipticI_windingTwo :
    pullbackCoh ellipticI 1 ellipticWindingTwo = ellipticWindingOne := by
  apply (rationalCohomologyAddEquivSingularCohomology ellipticCurve 1).injective
  rw [HodgeLadder.Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh,
    rationalCohomology_sheafWindingClass_angleOne, rationalCohomology_sheafWindingClass_angleTwo]
  exact (Torus.homeoWinding_pullback_of_comm_rot ellipticTorusHomeo (pointMap ellipticI)
    ellipticTorusHomeo_ellipticI).2

/-- `[i]^*` on singular `H¹(E(ℂ); ℚ)` is conjugate to `rot^*` through `h`:
`[i]^* (h^* a) = h^* (rot^* a)`. -/
theorem cohomologyMap_ellipticI_homeo (a : Cohomology ℚ (Torus.torus 2) 1) :
    cohomologyMap ℚ 1 (pointMap ellipticI) (cohomologyEquivOfHomeomorph ellipticTorusHomeo 1 a) =
      cohomologyEquivOfHomeomorph ellipticTorusHomeo 1 (cohomologyMap ℚ 1 Torus.rot a) := by
  have hc : pointMap ellipticI ≫ TopCat.ofHom (ellipticTorusHomeo : C(_, Torus.torus 2)) =
      TopCat.ofHom (ellipticTorusHomeo : C(_, Torus.torus 2)) ≫ Torus.rot := by
    apply ConcreteCategory.hom_ext; intro y; exact ellipticTorusHomeo_ellipticI y
  rw [cohomologyEquivOfHomeomorph_apply, cohomologyEquivOfHomeomorph_apply,
    ← LinearMap.comp_apply, ← cohomologyMap_comp, hc, cohomologyMap_comp, LinearMap.comp_apply]

/-- **`([i]^*)² = −1` on `H¹(E; ℚ)`**: `[i]^*` is conjugate through `Ψ` and `h` to `rot^*`, and
`(rot^*)² = −1` (`Torus.rot_pullback_sq`). -/
theorem pullbackCoh_ellipticI_sq (a : H^1(ellipticCurve; ℚ)) :
    pullbackCoh ellipticI 1 (pullbackCoh ellipticI 1 a) = -a := by
  apply (rationalCohomologyAddEquivSingularCohomology ellipticCurve 1).injective
  rw [Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh,
    Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh, map_neg]
  obtain ⟨b, hb⟩ := (cohomologyEquivOfHomeomorph ellipticTorusHomeo 1).surjective
    (rationalCohomologyAddEquivSingularCohomology ellipticCurve 1 a)
  rw [← hb, cohomologyMap_ellipticI_homeo, cohomologyMap_ellipticI_homeo, Torus.rot_pullback_sq,
    map_neg]

/-- **Rung `elliptic-curve-cohomology`** as one `Prop`: `x₁, x₂` is a basis of `H¹(E; ℚ)`,
`H²(E; ℚ)` is the line `ℚ (x₁ ∪ x₂)` with `x₁ ∪ x₂ ≠ 0`, `[i]^* x₁ = −x₂`, `[i]^* x₂ = x₁`, and
`([i]^*)² = −1` on `H¹(E; ℚ)`. -/
theorem elliptic_curve_cohomology :
    LinearIndependent ℚ ![ellipticWindingOne, ellipticWindingTwo] ∧
      Submodule.span ℚ (Set.range ![ellipticWindingOne, ellipticWindingTwo]) = ⊤ ∧
      cup ellipticWindingOne ellipticWindingTwo 2 rfl ≠ 0 ∧
      Submodule.span ℚ {cup ellipticWindingOne ellipticWindingTwo 2 rfl} = ⊤ ∧
      pullbackCoh ellipticI 1 ellipticWindingOne = -ellipticWindingTwo ∧
      pullbackCoh ellipticI 1 ellipticWindingTwo = ellipticWindingOne ∧
      ∀ a : H^1(ellipticCurve; ℚ), pullbackCoh ellipticI 1 (pullbackCoh ellipticI 1 a) = -a :=
  ⟨linearIndependent_ellipticH1, span_ellipticH1, elliptic_cup_ne_zero, span_ellipticH2,
    pullbackCoh_ellipticI_windingOne, pullbackCoh_ellipticI_windingTwo, pullbackCoh_ellipticI_sq⟩

/-! ### Tests -/

/-- Test: `x₁ ≠ x₂`. -/
theorem ellipticWindingOne_ne_ellipticWindingTwo : ellipticWindingOne ≠ ellipticWindingTwo :=
  linearIndependent_ellipticH1.injective.ne (by decide : (0 : Fin 2) ≠ 1)

/-- **Sign test**: `[i]^* x₁ ≠ x₂`. The conjugate `rot⁻¹` (basis `(c, −ic)`) would give
`[i]^* x₁ = x₂`; here `−x₂ ≠ x₂` since `x₂ ≠ 0` over `ℚ`. -/
theorem pullbackCoh_ellipticI_windingOne_ne :
    pullbackCoh ellipticI 1 ellipticWindingOne ≠ ellipticWindingTwo := by
  rw [pullbackCoh_ellipticI_windingOne]
  intro h
  have h2 : (2 : ℚ) • ellipticWindingTwo = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact linearIndependent_ellipticH1.ne_zero 1 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **Order-four test**: `[i]^* x₁ ∉ {x₁, −x₁}`. With `pullbackCoh_ellipticI_windingOne_ne` this
leaves `−x₂` as the only value among `±x₁, ±x₂`, so `[i]^*` is neither `±1` nor a swap. -/
theorem pullbackCoh_ellipticI_windingOne_order_four :
    pullbackCoh ellipticI 1 ellipticWindingOne ≠ ellipticWindingOne ∧
      pullbackCoh ellipticI 1 ellipticWindingOne ≠ -ellipticWindingOne := by
  rw [pullbackCoh_ellipticI_windingOne]
  refine ⟨fun h => ?_, fun h => ellipticWindingOne_ne_ellipticWindingTwo (neg_injective h).symm⟩
  have h0 := (LinearIndependent.pair_iff.1 linearIndependent_ellipticH1 1 1
    (by rw [one_smul, one_smul, ← h, neg_add_cancel])).1
  exact one_ne_zero h0

end HodgeLadder.Tests
