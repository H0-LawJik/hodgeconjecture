module

public import HodgeLadder.Tests.EllipticCurvePoints
public import HodgeLadder.Tests.EllipticCurveCM

/-!
# The automorphism `[i]` on the complex points of the elliptic curve

Rung `elliptic-cm-points` (sub-rung U7 of `elliptic-curve-uniformization`,
`docs/sketches/elliptic-curve-uniformization.md`). For the cubic `E : y²z = x³ − xz²` and the
automorphism `ellipticI` of `elliptic-curve-cm`, given on homogeneous coordinates by
`[x : y : z] ↦ [−x : iy : z]`, this file computes `ellipticI` on complex points in the chart
`z ≠ 0` and at the point at infinity `O = [0 : 1 : 0]`:

* `affinePoint p ≫ ellipticI = affinePoint (−x, iy)` for `p = (x, y)` on `y² = x³ − x`, and
* `ellipticCurveInfinity ≫ ellipticI = ellipticCurveInfinity`.

## Route

Affine points: `chartComplexPoint_comp_diagHom_eq` in chart `2`, where `iScalars 2 = 1` and the
scalars on the chart coordinates `(x, y)` are `(iScalars 0, iScalars 1) = (−1, i)`.

The point `O`: if `O ≫ ellipticI` lay in the chart `z ≠ 0`, it would be an affine point `q`;
composing three more times with `ellipticI` and using `ellipticI_pow_four`, `O` itself would be the
affine point `[i]³ q`, against `ellipticCurveInfinity_not_mem_ellipticAffineOpen`. So
`O ≫ ellipticI` lies in the complement of the chart, which is `{O}` (`compl_ellipticAffineOpen`).

## Conventions

The sign is the pinned `[i](x, y) = (−x, iy)` of conventions row "Complex multiplication on E" in
`docs/conventions.md`; with `[i]³ = (−x, −iy)` in its place `affinePoint_comp_ellipticI` fails at
any affine point with `y ≠ 0` (`affinePoint_comp_ellipticI_ne`).

## Main results

* `HodgeLadder.Tests.affineI_mem`: `(−x, iy)` lies on `y² = x³ − x` when `(x, y)` does.
* `HodgeLadder.Tests.affinePoint_comp_ellipticI`: `[i]` on the affine points.
* `HodgeLadder.Tests.ellipticCurveInfinity_comp_ellipticI`: `[i]` fixes `O`.
* `HodgeLadder.Tests.affinePoint_comp_ellipticI_ne`: the sign test against `[i]³`.
* `HodgeLadder.Tests.continuousMap_ellipticI_apply`: the continuous map of `ellipticI` on
  `E(ℂ)` is composition with `ellipticI`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeLadder.Tests

/-- **`[i]` preserves the affine curve**: if `y² = x³ − x` then `(iy)² = (−x)³ − (−x)`. -/
theorem affineI_mem (p : affineCurve) : (-p.1.1, Complex.I * p.1.2) ∈ affineCurve := by
  have h : p.1.2 ^ 2 = p.1.1 ^ 3 - p.1.1 := p.2
  change (Complex.I * p.1.2) ^ 2 = (-p.1.1) ^ 3 - -p.1.1
  linear_combination Complex.I ^ 2 * h + (p.1.1 ^ 3 - p.1.1) * Complex.I_sq

/-- **`[i]` on the affine points**: `[x : y : 1] ≫ ellipticI = [−x : iy : 1]`, the pinned sign
`[i](x, y) = (−x, iy)`. -/
theorem affinePoint_comp_ellipticI (p : affineCurve) :
    affinePoint p ≫ ellipticI = affinePoint ⟨_, affineI_mem p⟩ :=
  chartComplexPoint_comp_diagHom_eq 2 _ _ _ (by simp [iScalars])
    (by funext j; fin_cases j <;> simp [iScalars, Fin.succAbove]) _ _

/-- **`[i]` fixes the point at infinity**: `O ≫ ellipticI = O` for `O = [0 : 1 : 0]`. -/
theorem ellipticCurveInfinity_comp_ellipticI :
    ellipticCurveInfinity ≫ ellipticI = ellipticCurveInfinity := by
  have hO : ellipticCurveInfinity ≫ ellipticI ∈ (↑ellipticAffineOpen : Set _)ᶜ := by
    intro hmem
    obtain ⟨q, hq⟩ : ∃ q, ellipticCurveInfinity ≫ ellipticI = affinePoint q :=
      ⟨_, eq_affinePoint ⟨_, hmem⟩⟩
    have h4 := congrArg (fun p => p ≫ ellipticI ≫ ellipticI ≫ ellipticI) hq
    rw [Category.assoc, ellipticI_pow_four, Category.comp_id, ← Category.assoc,
      ← Category.assoc, affinePoint_comp_ellipticI, affinePoint_comp_ellipticI,
      affinePoint_comp_ellipticI] at h4
    exact ellipticCurveInfinity_not_mem_ellipticAffineOpen (h4 ▸ affinePoint_mem _)
  rw [compl_ellipticAffineOpen] at hO
  exact hO

/-- The continuous map `E(ℂ) → E(ℂ)` of `ellipticI` sends a complex point `p` to `p ≫ ellipticI`
(by `rfl`). -/
theorem continuousMap_ellipticI_apply (p : ComplexPoint ellipticCurve) :
    Point.continuousMap ellipticI p = p ≫ ellipticI := rfl

/-- **Sign test**: at an affine point with `y ≠ 0`, `[i]` differs from `[i]³ = (−x, −iy)` on the
second coordinate, so `affinePoint_comp_ellipticI` fails with `−i` in place of `i`. -/
theorem affinePoint_comp_ellipticI_ne (p q : affineCurve) (hy : p.1.2 ≠ 0)
    (hq : q.1.2 = -(Complex.I * p.1.2)) : affinePoint p ≫ ellipticI ≠ affinePoint q := by
  intro h
  rw [affinePoint_comp_ellipticI] at h
  have h2 := congrArg (fun r : affineCurve => r.1.2) (isOpenEmbedding_affinePoint.injective h)
  simp only [hq] at h2
  have : Complex.I * p.1.2 = 0 := by linear_combination h2 / 2
  exact hy ((mul_eq_zero.mp this).resolve_left Complex.I_ne_zero)

end HodgeLadder.Tests
