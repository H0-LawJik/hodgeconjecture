module

public import HodgeLadder.Hodge.CupHodgeFiltration

/-!
# On a curve, a nonzero cup product on `H¹_dR` forces `F^1 H_dR^1(X) ≠ ⊤`

General lemma for rung `curve-hodge-filtration-proper`, kept local (decision 0011); optional
change O1 of the `curve-one-form-class` red team. Let `X` be smooth and integral with
`dim X.left = 1` taken as a hypothesis `hX`. If two classes `x y : H_dR^1(X)` have
`deRhamCup x y 2 _ ≠ 0`, then `F^1 H_dR^1(X)` is a proper subgroup.

Proof: if `F^1 H_dR^1(X) = ⊤`, both `x` and `y` lie in `F^1`, so `x ∪ y ∈ F^2 H_dR^2(X)` by the
filtration law `deRhamCup_mem_hodgeFiltration` (rung `cup-hodge-filtration`); upstream's
`hodgeFiltration_eq_bot_of_lt` gives `F^2 = ⊥` above the dimension `1`, so `x ∪ y = 0`. The
pattern is that of `HodgeLadder.Tests.planeLine_not_mem_hodgeFiltration_two`.

With `hodgeFiltration_one_one_ne_bot_of_section` this is the two-sided check that upstream's `F¹`
on `H¹` of a curve is neither `⊥` nor `⊤`. On the plane cubic `E` the hypothesis needs two degree
one classes with nonzero cup product, which wait on the open rung `elliptic-curve-torus-data`.

**Signs.** None: the conclusion is a properness claim, and the hypothesis is a nonvanishing one,
unchanged under the sign of the cup product.

## Main results

* `HodgeLadder.hodgeFiltration_one_one_ne_top_of_cup`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry ComplexPoint TopologicalSpace

namespace HodgeLadder

variable (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom]

/-- **On a curve, a nonzero cup product on `H_dR^1` forces `F^1 H_dR^1(X) ≠ ⊤`.** If
`F^1 H_dR^1(X) = ⊤`, then `deRhamCup x y 2 _ ∈ F^2 H_dR^2(X)` by
`deRhamCup_mem_hodgeFiltration`, and `F^2 H_dR^2(X) = ⊥` since `dim X.left = 1 < 2`
(upstream's `hodgeFiltration_eq_bot_of_lt`). -/
theorem hodgeFiltration_one_one_ne_top_of_cup (hX : dim X.left = 1)
    (x y : H_dR^1(X)) (hxy : deRhamCup x y 2 (by norm_num) ≠ 0) :
    F^1 H_dR^1(X) ≠ ⊤ := by
  intro h
  have hx : x ∈ hodgeFiltration X 1 1 := by
    change x ∈ F^1 H_dR^1(X); rw [h]; trivial
  have hy : y ∈ hodgeFiltration X 1 1 := by
    change y ∈ F^1 H_dR^1(X); rw [h]; trivial
  have hm := deRhamCup_mem_hodgeFiltration (X := X) (n := 2) (by norm_num) hx hy
  rw [AlgebraicGeometry.ComplexPoint.hodgeFiltration_eq_bot_of_lt X
    (p := 1 + 1) (by rw [hX]; norm_num) 2] at hm
  exact hxy ((AddSubgroup.mem_bot).mp hm)

end HodgeLadder
