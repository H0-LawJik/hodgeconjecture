module

public import HodgeLadder.Hodge.CurveHodgeFiltration
public import HodgeLadder.Tests.EllipticOmegaClass

/-!
# `F^1 H_dR^1(E) ≠ ⊥` for the plane cubic `E : y²z = x³ − xz²`

Rung `elliptic-curve-holomorphic-form` (node D5 of the T1 plan). The plane cubic
`HodgeLadder.Tests.ellipticCurve` is a compact curve: smooth and integral (rung
`elliptic-curve-witness`), with compact complex points from upstream's
`IsProjective.complexPoint_compactSpace` and `dim_ellipticCurve : dim E.left = 1`. The global
holomorphic form `ω = dx/y` (`ellipticOmega`, rung `elliptic-omega`) is nonzero. Rung
`curve-hodge-filtration-section` identifies `Γ(X(ℂ), Ω¹)` with `F^1 H_dR^1(X)` on a compact
curve; applied to `ω` it gives the three results below.

1. `ellipticOmegaClass_ne_zero`: the de Rham class
   `filteredToDeRhamCohomology E 1 1 (curveOneFormClass E dim_ellipticCurve ω)` is nonzero.
2. `ellipticOmegaClass_mem_hodgeFiltration`: that class lies in `F^1 H_dR^1(E)`, by `⟨_, rfl⟩`
   (upstream's `F^1 H_dR^1` is the range of `filteredToDeRhamCohomology E 1 1`).
3. `ellipticCurve_hodgeFiltration_one_ne_bot`: `F^1 H_dR^1(E) ≠ ⊥`, the ledger title, one
   application of `hodgeFiltration_one_one_ne_bot_of_section`.

No uniformization of `E(ℂ)`, Betti number or GAGA enters (route (a) of the sketch).

**Signs.** None: every conclusion is a nonvanishing or membership claim, unchanged under
`ω ↦ cω` for `c ≠ 0` (conventions rows "Holomorphic form on E" and "Curve one-form class").

**Scope.** `F^1 H_dR^1(E) ≠ ⊤`, the other half of the check that upstream's `F¹` on `H¹(E)` is
proper, is not proved here. Rung `curve-hodge-filtration-proper` reduces it on any curve to a
nonzero cup product of two classes in `H_dR^1`; on `E` that input is the torus data of the open
rung `elliptic-curve-torus-data`, and the statement on `E` is the open rung
`elliptic-curve-hodge-filtration-proper`.

## Main results

* `HodgeLadder.Tests.ellipticOmegaClass_ne_zero`
* `HodgeLadder.Tests.ellipticOmegaClass_mem_hodgeFiltration`
* `HodgeLadder.Tests.ellipticCurve_hodgeFiltration_one_ne_bot`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.ComplexPoint

namespace HodgeLadder.Tests

/-- **The class of `ω = dx/y` in `H_dR^1(E)` is nonzero.** The class is the image of `ω` under
the additive bijection `curveHodgeFiltrationOneAddEquiv` onto `F^1 H_dR^1(E)`, by
`curveHodgeFiltrationOneAddEquiv_apply`, and `ω ≠ 0` (`ellipticOmega_ne_zero`). -/
theorem ellipticOmegaClass_ne_zero :
    filteredToDeRhamCohomology ellipticCurve 1 1
      (curveOneFormClass ellipticCurve dim_ellipticCurve ellipticOmega) ≠ 0 := by
  rw [← curveHodgeFiltrationOneAddEquiv_apply, ne_eq, ZeroMemClass.coe_eq_zero,
    AddEquivClass.map_eq_zero_iff]
  exact ellipticOmega_ne_zero

/-- **The class of `ω = dx/y` lies in `F^1 H_dR^1(E)`.** Upstream's `F^1 H_dR^1(E)` is the range
of `filteredToDeRhamCohomology E 1 1`, and the class is that map applied to
`curveOneFormClass E dim_ellipticCurve ω`. -/
theorem ellipticOmegaClass_mem_hodgeFiltration :
    filteredToDeRhamCohomology ellipticCurve 1 1
        (curveOneFormClass ellipticCurve dim_ellipticCurve ellipticOmega) ∈
      F^1 H_dR^1(ellipticCurve) :=
  ⟨_, rfl⟩

/-- **`F^1 H_dR^1(E) ≠ ⊥`** for the plane cubic `E : y²z = x³ − xz²`: the compact curve `E`
carries the nonzero global holomorphic form `ω = dx/y`, and
`hodgeFiltration_one_one_ne_bot_of_section` applies. -/
theorem ellipticCurve_hodgeFiltration_one_ne_bot : F^1 H_dR^1(ellipticCurve) ≠ ⊥ :=
  hodgeFiltration_one_one_ne_bot_of_section ellipticCurve dim_ellipticCurve ellipticOmega
    ellipticOmega_ne_zero

end HodgeLadder.Tests
