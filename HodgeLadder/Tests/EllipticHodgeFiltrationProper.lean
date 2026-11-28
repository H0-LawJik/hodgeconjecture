module

public import HodgeLadder.Tests.EllipticCurveTorusData
public import HodgeLadder.Tests.EllipticHodgeFiltration
public import HodgeLadder.Hodge.CurveHodgeFiltrationProper
public import HodgeLadder.Hodge.DeRhamCup
public import HodgeLadder.Hodge.DeRhamInjective
public import HodgeLadder.Cup.OddDegree

/-!
# `F^1 H_dR^1(E) ≠ ⊤` for the plane cubic `E : y²z = x³ − xz²`

Rung `elliptic-curve-hodge-filtration-proper`. Let `g₁, g₂` be the angle functions of the torus
data on `E(ℂ)` (rung `elliptic-curve-torus-data`) and `x₁, x₂ ∈ H^1(E(ℂ); ℚ)` their sheaf winding
classes. The proof composes four checked steps.

1. `x₁ ∪ x₂ ≠ 0` in `H^2(E(ℂ); ℚ)`: `Cup.cup_sheafWinding_ne_zero` (rung
   `cup-odd-degree-transfer`) on the torus data.
2. `ι (x₁ ∪ x₂) = deRhamCup (ι x₁) (ι x₂)` for `ι = fieldToDeRhamCohomology ℚ E`, exact
   (`fieldToDeRhamCohomology_cup`, rung `de-rham-cup-exact`).
3. `ι` is injective on rational classes (`fieldToDeRhamCohomology_rat_injective`, rung
   `de-rham-injective`), so `deRhamCup (ι x₁) (ι x₂) 2 ≠ 0`
   (`ellipticCurve_deRhamCup_angle_ne_zero`).
4. On a curve (`dim_ellipticCurve`, rung `elliptic-curve-witness`) a nonzero `deRhamCup` of two
   classes in `H_dR^1` forces `F^1 H_dR^1 ≠ ⊤` (`hodgeFiltration_one_one_ne_top_of_cup`, rung
   `curve-hodge-filtration-proper`).

With `ellipticCurve_hodgeFiltration_one_ne_bot` (rung `elliptic-curve-holomorphic-form`) this
gives `⊥ < F^1 H_dR^1(E) < ⊤` (`ellipticCurve_hodgeFiltration_one_proper`).

**Signs.** None: every hypothesis and conclusion is a nonvanishing claim, unchanged under the
sign and factor order of the cup product (conventions row "Hodge filtration"). The value
`⟨Ψ(x₁ ∪ x₂), T⟩ = −1` behind step 1 depends on the index order `g₁ ↔ coordinate 0`; the
nonvanishing used here holds for either order.

**Instances.** `∀ U : Opens E(ℂ), ParacompactSpace U` is the local instance
`ComplexPoint.openParacompactSpace ellipticCurve`, as in `HodgeLadder/Tests/CupComparison.lean`.

## Main results

* `HodgeLadder.Tests.ellipticCurve_deRhamCup_angle_ne_zero`: `deRhamCup (ι x₁) (ι x₂) 2 ≠ 0`.
* `HodgeLadder.Tests.ellipticCurve_hodgeFiltration_one_ne_top`: `F^1 H_dR^1(E) ≠ ⊤`, the ledger
  title.
* `HodgeLadder.Tests.ellipticCurve_hodgeFiltration_one_proper`: `F^1 H_dR^1(E) ≠ ⊥ ∧
  F^1 H_dR^1(E) ≠ ⊤`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace ChernWinding
open AlgebraicGeometry.ComplexPoint

namespace HodgeLadder.Tests

open HodgeLadder.Weierstrass

/-- Open subsets of `E(ℂ)` are paracompact (`ComplexPoint.openParacompactSpace`), the instance
the sheaf winding classes and the cup product on `E(ℂ)` need. -/
local instance : ∀ U : Opens (ComplexPoint ellipticCurve), ParacompactSpace U :=
  openParacompactSpace ellipticCurve

/-- **The de Rham cup of the two angle classes on `E` is nonzero.** For `ι =
fieldToDeRhamCohomology ℚ E` and `xₖ` the sheaf winding class of the angle function `gₖ` of the
torus data, `deRhamCup (ι x₁) (ι x₂) 2 = ι (x₁ ∪ x₂)` (`fieldToDeRhamCohomology_cup`, exact),
`x₁ ∪ x₂ ≠ 0` (`Cup.cup_sheafWinding_ne_zero`) and `ι` is injective
(`fieldToDeRhamCohomology_rat_injective`). -/
theorem ellipticCurve_deRhamCup_angle_ne_zero :
    deRhamCup
      (fieldToDeRhamCohomology ℚ ellipticCurve 1
        (Cup.sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero))
      (fieldToDeRhamCohomology ℚ ellipticCurve 1
        (Cup.sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero))
      2 (by norm_num) ≠ 0 := by
  intro h
  have hc := fieldToDeRhamCohomology_cup ellipticCurve (a := 1) (b := 1) (n := 2) rfl
    (Cup.sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero)
    (Cup.sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero)
  exact Cup.cup_sheafWinding_ne_zero ellipticTorusMap_one_left ellipticTorusMap_one_right
    ellipticAngleOne ellipticAngleTwo ellipticAngleOne_ne_zero ellipticAngleTwo_ne_zero
    ellipticAngleOne_torusMap ellipticAngleTwo_torusMap
    (fieldToDeRhamCohomology_rat_injective ellipticCurve 2
      ((hc.trans h).trans (map_zero _).symm))

/-- **`F^1 H_dR^1(E) ≠ ⊤`** for the plane cubic `E : y²z = x³ − xz²`: `E` is a curve
(`dim_ellipticCurve`) and the de Rham cup of the two angle classes is nonzero
(`ellipticCurve_deRhamCup_angle_ne_zero`), so `hodgeFiltration_one_one_ne_top_of_cup` applies. -/
theorem ellipticCurve_hodgeFiltration_one_ne_top : F^1 H_dR^1(ellipticCurve) ≠ ⊤ :=
  hodgeFiltration_one_one_ne_top_of_cup ellipticCurve dim_ellipticCurve _ _
    ellipticCurve_deRhamCup_angle_ne_zero

/-- **Upstream's `F^1` on `H_dR^1(E)` is proper**: `F^1 H_dR^1(E) ≠ ⊥`
(`ellipticCurve_hodgeFiltration_one_ne_bot`, from `ω = dx/y`) and `F^1 H_dR^1(E) ≠ ⊤`
(`ellipticCurve_hodgeFiltration_one_ne_top`, from the torus data). -/
theorem ellipticCurve_hodgeFiltration_one_proper :
    F^1 H_dR^1(ellipticCurve) ≠ ⊥ ∧ F^1 H_dR^1(ellipticCurve) ≠ ⊤ :=
  ⟨ellipticCurve_hodgeFiltration_one_ne_bot, ellipticCurve_hodgeFiltration_one_ne_top⟩

end HodgeLadder.Tests
