module

public import HodgeLadder.Tests.P1p1FibrePullback

/-!
# A nonzero cup product of positive-degree pullbacks on ℙ¹ × ℙ¹

Rung `cup-positive-degree-test`. The cup product of `HodgeLadder.Cup` satisfies laws that the
square-zero product also satisfies; this file tests it on a product of positive-degree classes.
On `ℙ¹ × ℙ¹` the pullbacks `pr₁^*[∞]` and `pr₂^*[∞]` of the point class of `∞ ∈ ℙ¹` have a
nonzero cup product in `H⁴(ℙ¹ × ℙ¹; ℚ)`.

The proof rewrites the two pullbacks by the exact identities `pr₁^*[∞] = [{∞} × ℙ¹]` and
`pr₂^*[∞] = [ℙ¹ × {∞}]` (rung `fibre-class-pullback-p1p1`, sign `+`) and closes by
`p1p1Fibres_cup_ne_zero` (rung `p1p1-point-class-nonzero`), whose factor order is the same,
first factor `{∞} × ℙ¹`.

## Main results

* `HodgeLadder.Tests.p1p1Pullbacks_cup_ne_zero`: `pr₁^*[∞] ∪ pr₂^*[∞] ≠ 0` in
  `H⁴(ℙ¹ × ℙ¹; ℚ)`.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLadder.Cup

namespace HodgeLadder.Tests

/-- **`pr₁^*[∞] ∪ pr₂^*[∞] ≠ 0`** in `H⁴(ℙ¹ × ℙ¹; ℚ)`, first factor first. The two factors are
the pullbacks along `prod.fst` and `prod.snd` of upstream's cycle class of the point `∞` of `ℙ¹`,
in degree `2 * 1`; the product lands in degree `2 * (1 + 1)`. -/
theorem p1p1Pullbacks_cup_ne_zero :
    HodgeLadder.Cup.cup
        (pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1)
          (cycleComponentSheafClass projectiveLine infty coheight_infty'))
        (pullbackCoh (prod.snd : p1p1 ⟶ projectiveLine) (2 * 1)
          (cycleComponentSheafClass projectiveLine infty coheight_infty'))
        (2 * (1 + 1)) (by ring) ≠ 0 := by
  rw [pullbackCoh_prodFst_infty, pullbackCoh_prodSnd_infty]
  exact p1p1Fibres_cup_ne_zero

end HodgeLadder.Tests
