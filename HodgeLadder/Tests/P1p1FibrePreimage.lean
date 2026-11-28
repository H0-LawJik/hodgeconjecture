module

public import HodgeLadder.Fibre.PointPreimage
public import HodgeLadder.Tests.P1p1Fibres

/-!
# The fibres of ℙ¹ × ℙ¹ over `∞` as preimages

Rung `prod-fibre-point-preimage`, instances: on `p1p1 = projectiveLine ⨯ projectiveLine`, the
preimage of the closed point `∞ = [1 : 0]` under the first projection is the closure of
`p1p1FibreFst`, and under the second projection it is the closure of `p1p1FibreSnd`, on scheme
points. These are the scheme-level hypotheses `hpre` that the ℙ¹ × ℙ¹ tests of
`fibre-class-pullback-prod`, `fibre-class-pullback-iso` and `fibre-class-pullback-prod-snd` take.

Route. `preimage_fst_closure_underlying` and `preimage_snd_closure_underlying` at
`a = b = inftyPoint`, whose underlying point is `infty` (`inftyPoint_underlying`) and closed
(`closure_infty`); the sections there are `fibreSectionFst` and `fibreSectionSnd` by definition,
and the generic point of ℙ¹ is `⊤` by definition.

## Main results

* `HodgeLadder.Tests.preimage_fst_closure_infty`, `preimage_snd_closure_infty`
* `HodgeLadder.Tests.p1p1FibreSnd_not_mem_preimage_fst_closure_infty`: a swap of the fibres fails
-/

@[expose] public noncomputable section

open CategoryTheory Limits Topology AlgebraicGeometry

namespace HodgeLadder.Tests

open HodgeLadder.Fibre

/-- The underlying point of `inftyPoint` is closed in ℙ¹. -/
theorem isClosed_inftyPoint_underlying :
    IsClosed ({inftyPoint.underlying} : Set projectiveLine.left) := by
  rw [inftyPoint_underlying, ← closure_eq_iff_isClosed, closure_infty]

/-- The fibre `{∞} × ℙ¹` of the first projection: on scheme points,
`pr₁⁻¹ closure {∞} = closure {p1p1FibreFst}`. -/
theorem preimage_fst_closure_infty :
    ⇑(prod.fst : p1p1 ⟶ projectiveLine).left ⁻¹' closure {infty} = closure {p1p1FibreFst} := by
  have h := preimage_fst_closure_underlying (Y := projectiveLine) inftyPoint
    isClosed_inftyPoint_underlying
  rw [inftyPoint_underlying] at h
  exact h

/-- The fibre `ℙ¹ × {∞}` of the second projection: on scheme points,
`pr₂⁻¹ closure {∞} = closure {p1p1FibreSnd}`. -/
theorem preimage_snd_closure_infty :
    ⇑(prod.snd : p1p1 ⟶ projectiveLine).left ⁻¹' closure {infty} = closure {p1p1FibreSnd} := by
  have h := preimage_snd_closure_underlying (X := projectiveLine) inftyPoint
    isClosed_inftyPoint_underlying
  rw [inftyPoint_underlying] at h
  exact h

/-- Swap exclusion: the fibre `ℙ¹ × {∞}` of the second projection does not lie over `∞` under the
first projection, so `preimage_fst_closure_infty` fails with `p1p1FibreSnd` in place of
`p1p1FibreFst`. -/
theorem p1p1FibreSnd_not_mem_preimage_fst_closure_infty :
    p1p1FibreSnd ∉ ⇑(prod.fst : p1p1 ⟶ projectiveLine).left ⁻¹' closure {infty} := by
  rw [Set.mem_preimage, fst_p1p1FibreSnd, closure_infty, Set.mem_singleton_iff]
  exact infty_ne_top.symm

end HodgeLadder.Tests
