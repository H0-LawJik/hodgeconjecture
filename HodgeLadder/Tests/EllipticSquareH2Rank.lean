module

public import HodgeLadder.Tests.EllipticSquareCohomology

/-!
# `H²(E × E)` has rank six

Rung `elliptic-square-h2-rank`. The six cups `bᵢ ∪ bⱼ`, `i < j`, of the basis
`b = (pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂)` of `H¹(E × E; ℚ)` (rung
`elliptic-square-cohomology`) are linearly independent: `Ψ⁻¹` carries the independent family
`H^* (aᵢ ⌣ aⱼ)` of rung `torus-singular-cohomology` to `−(bᵢ ∪ bⱼ)`. With their span, they are a
basis of `H²(E × E; ℚ)`, so `finrank ℚ H²(E × E; ℚ) = 6 = 4.choose 2`, and through the base change
`finrank ℂ H_dR^2(E × E) = 6`, the rank-6 hypothesis of `finrank_weilSpace_of_sq` (rung
`weil-surface-rank`) at `ellipticSquare`.

No sign enters: independence of a family and of its negative agree.

## Main definitions

* `HodgeLadder.Tests.ellipticSquareH2Basis`: the basis `bᵢ ∪ bⱼ`, `i < j`, of `H²(E × E; ℚ)`.

## Main results

* `HodgeLadder.Tests.linearIndependent_ellipticSquareH2`, `finrank_ellipticSquareH2`.
* `HodgeLadder.Tests.finrank_deRham_two_ellipticSquare`: `finrank ℂ H_dR^2(E × E) = 6`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry ComplexPoint HodgeLadder.Cup
  AlgebraicTopology.Singular

namespace HodgeLadder.Tests

/-- Every open subset of `(E × E)(ℂ)` is paracompact, as a local instance for `Ψ` on `E × E`. -/
local instance : ∀ U : TopologicalSpace.Opens (ComplexPoint ellipticSquare), ParacompactSpace U :=
  ellipticSquare_openParacompactSpace

/-- **The six cups `bᵢ ∪ bⱼ`, `i < j`, are linearly independent in `H²(E × E; ℚ)`.** -/
theorem linearIndependent_ellipticSquareH2 : LinearIndependent ℚ ellipticSquareH2 := by
  have h := ((Torus.linearIndependent_cupWinding_of_homeomorph ellipticSquareTorusHomeo).map' _
    (ellipticSquarePsi 2).symm.ker).neg
  convert h using 1
  funext p
  simp only [Pi.neg_apply, Function.comp_apply, LinearEquiv.coe_coe]
  rw [← map_neg (ellipticSquarePsi 2).symm, LinearEquiv.eq_symm_apply]
  exact rationalCohomology_ellipticSquareH2 p

/-- **`dim H²(E × E; ℚ) = 6`**, through `Ψ` and `dim H²(T⁴; ℚ) = 4.choose 2`. -/
theorem finrank_ellipticSquareH2 : Module.finrank ℚ H^2(ellipticSquare; ℚ) = 6 := by
  rw [(ellipticSquarePsi 2).finrank_eq,
    Torus.finrank_cohomology_two_of_homeomorph ellipticSquareTorusHomeo]
  rfl

/-- **The basis `bᵢ ∪ bⱼ`, `i < j`, of `H²(E × E; ℚ)`.** -/
def ellipticSquareH2Basis :
    Module.Basis {p : Fin 4 × Fin 4 // p.1 < p.2} ℚ H^2(ellipticSquare; ℚ) :=
  Module.Basis.mk linearIndependent_ellipticSquareH2 span_ellipticSquareH2.ge

/-- **Rung `elliptic-square-h2-rank`: `finrank ℂ H_dR^2(E × E) = 6`**, from
`finrank ℂ H_dR^2 = finrank ℚ H²(E × E; ℚ)` (`finrank_deRham_eq_finrank_rat`) and
`finrank_ellipticSquareH2`. -/
theorem finrank_deRham_two_ellipticSquare : Module.finrank ℂ H_dR^2(ellipticSquare) = 6 :=
  (finrank_deRham_eq_finrank_rat ellipticSquare 2).trans finrank_ellipticSquareH2

end HodgeLadder.Tests
