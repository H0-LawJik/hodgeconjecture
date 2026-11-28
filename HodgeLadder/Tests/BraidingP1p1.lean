module

public import HodgeLadder.Fibre.Iso
public import HodgeLadder.Tests.P1p1FibrePullback

/-!
# The factor swap of ℙ¹ × ℙ¹ exchanges the two fibre classes

Test of rung `fibre-class-pullback-iso` (red team `docs/sketches/smooth-tied-charts.redteam.md`,
finding 16). Let `σ = prod.braiding ℙ¹ ℙ¹ : ℙ¹ × ℙ¹ ≅ ℙ¹ × ℙ¹`, which sends `(u, v)` to `(v, u)`
(Mathlib: `hom = inv = prod.lift prod.snd prod.fst`; row "Factor swap and the second
projection" of `docs/conventions.md`). Then `σ^*[{∞} × ℙ¹] = [ℙ¹ × {∞}]` in `H²(ℙ¹ × ℙ¹; ℚ)`,
with no hypothesis.

Proof. `σ` composed after the section `b ↦ (∞, b)` is the section `a ↦ (a, ∞)`
(`prod.hom_ext`), so `σ⁻¹` sends the generic point of `{∞} × ℙ¹` to that of `ℙ¹ × {∞}`, and
`preimage_closure_singleton_of_iso` gives `hpre`. The rung concludes.

Non-vacuity and sign. Both classes are nonzero (`p1p1FibreFst_class_ne_zero`,
`p1p1FibreSnd_class_ne_zero`, rung `fibre-class-pullback-p1p1`), so the identity is between
nonzero classes, and `σ^*[{∞} × ℙ¹] ≠ -[ℙ¹ × {∞}]` (a class equal to its negative in a
`ℚ`-vector space is `0`): a sign `-1` would have been caught.

## Main results

* `HodgeLadder.Tests.preimage_braiding_closure_p1p1FibreFst`: `σ⁻¹ closure {F₁} = closure {F₂}`.
* `HodgeLadder.Tests.pullbackCoh_braiding_p1p1FibreFst`: `σ^*[{∞} × ℙ¹] = [ℙ¹ × {∞}]`.
* `HodgeLadder.Tests.pullbackCoh_braiding_p1p1FibreFst_ne_neg`: `σ^*[{∞} × ℙ¹] ≠ -[ℙ¹ × {∞}]`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.Cup

namespace HodgeLadder.Tests

/-- The swap after the section `b ↦ (∞, b)` is the section `a ↦ (a, ∞)`. -/
theorem fibreSectionFst_comp_braiding_inv :
    fibreSectionFst ≫ (prod.braiding projectiveLine projectiveLine).inv = fibreSectionSnd := by
  apply prod.hom_ext <;> simp [fibreSectionFst, fibreSectionSnd]

/-- `σ⁻¹` sends the generic point of `{∞} × ℙ¹` to the generic point of `ℙ¹ × {∞}`. -/
theorem braiding_inv_p1p1FibreFst :
    (prod.braiding projectiveLine projectiveLine).inv.left p1p1FibreFst = p1p1FibreSnd := by
  rw [p1p1FibreFst, ← Scheme.Hom.comp_apply, ← Over.comp_left, fibreSectionFst_comp_braiding_inv]
  rfl

/-- The hypothesis `hpre` for the swap: `σ⁻¹ closure {F₁} = closure {F₂}` on scheme points, with
`F₁ = p1p1FibreFst` (generic point of `{∞} × ℙ¹`) and `F₂ = p1p1FibreSnd` (of `ℙ¹ × {∞}`). -/
theorem preimage_braiding_closure_p1p1FibreFst :
    ⇑(prod.braiding projectiveLine projectiveLine).hom.left ⁻¹' closure {p1p1FibreFst} =
      closure {p1p1FibreSnd} := by
  rw [HodgeLadder.Fibre.preimage_closure_singleton_of_iso, braiding_inv_p1p1FibreFst]

/-- **`σ^*[{∞} × ℙ¹] = [ℙ¹ × {∞}]`** in `H²(ℙ¹ × ℙ¹; ℚ)` for the factor swap `σ`, with no
hypothesis: rung `fibre-class-pullback-iso` at `φ = prod.braiding ℙ¹ ℙ¹`. Both sides are nonzero
(`p1p1FibreFst_class_ne_zero` and `p1p1FibreSnd_class_ne_zero`). -/
theorem pullbackCoh_braiding_p1p1FibreFst :
    pullbackCoh (prod.braiding projectiveLine projectiveLine).hom (2 * 1)
        (cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst) =
      cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd :=
  HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_iso
    (prod.braiding projectiveLine projectiveLine) p1p1FibreFst p1p1FibreSnd
    coheight_p1p1FibreFst coheight_p1p1FibreSnd preimage_braiding_closure_p1p1FibreFst

/-- **Sign check:** `σ^*[{∞} × ℙ¹] ≠ -[ℙ¹ × {∞}]`, since `[ℙ¹ × {∞}] ≠ 0` and a class equal to its
negative in a `ℚ`-vector space is `0`. -/
theorem pullbackCoh_braiding_p1p1FibreFst_ne_neg :
    pullbackCoh (prod.braiding projectiveLine projectiveLine).hom (2 * 1)
        (cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst) ≠
      -cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd := by
  rw [pullbackCoh_braiding_p1p1FibreFst]
  intro h
  apply p1p1FibreSnd_class_ne_zero
  set a := cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd
  have h2 : (2 : ℚ) • a = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel a
  have h3 := congrArg ((1 / 2 : ℚ) • ·) h2
  simpa [smul_smul] using h3

end HodgeLadder.Tests
