module

public import HodgeLadder.Fibre.ProdCharts

/-!
# Cycle classes pull back exactly along the first projection of a product

Rung `fibre-class-pullback-prod` (ST5 of sketch `docs/sketches/smooth-tied-charts.md`; red team
`docs/sketches/smooth-tied-charts.redteam.md`, findings 1, 8 and 16; proof from the scratch of
`docs/sketches/prod-fst-tied-charts.redteam.md`, section "ST5 in scratch"). Let `X`, `Y` be
smooth integral projective varieties over `ℂ` with `X ⨯ Y` integral, `Z = closure {x} ⊆ X` of
codimension `p` and `Z' = closure {x'} ⊆ X ⨯ Y` with `pr₁⁻¹ closure {x} = closure {x'}` on scheme
points. Then `pr₁^*[Z] = [Z']` in `H^{2p}((X ⨯ Y)(ℂ); ℚ)`.

Proof. Take relative dimensions `d`, `e` of `X`, `Y` from upstream's
`Smooth.exists_smoothOfRelativeDimension` (this is where `[IsIntegral Y.left]` is used) and apply
`pullbackCoh_cycleComponentSheafClass_of_charts` (FC2, rung `fibre-class-pullback-charts`) at
`d' = d + e`. Its support hypothesis is `preimage_cycleComponentAnalyticClosedSupport`
(`fibre-preimage-support`) and its chart hypothesis is `tiedChartPair_prodFst`
(`prod-fst-tied-charts`) at every point of `Z'(ℂ) ∖ Z'_sing(ℂ)`.

Signs. The identity is exact, sign `+`, with no scalar: FC2 is an equality of classes, and the
tie of ST4 is an equality of normal coordinates. This is FC6 of `fibre-class-pullback` at
`g = pr₁` with no chart hypothesis; it does not discharge `fibre-class-pullback` for general `g`.

## Main results

* `HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_prodFst`
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.Cup

namespace HodgeLadder.Fibre

/-- **Rung `fibre-class-pullback-prod` (ST5).** For smooth integral projective `X`, `Y` over `ℂ`
with integral product, `Z = closure {x}` of codimension `p` and `Z' = closure {x'}` with
`pr₁⁻¹ closure {x} = closure {x'}` on scheme points, `pr₁^*[Z] = [Z']` in
`H^{2p}((X ⨯ Y)(ℂ); ℚ)`. Exact, sign `+`, no scalar (FC2 with the tied pairs of ST4). -/
theorem pullbackCoh_cycleComponentSheafClass_prodFst {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral (X ⨯ Y).left] (x : X.left) (x' : (X ⨯ Y).left) {p : ℕ}
    (hx : Order.coheight x = p) (hx' : Order.coheight x' = p)
    (hpre : ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {x} = closure {x'}) :
    pullbackCoh (prod.fst : X ⨯ Y ⟶ X) (2 * p) (cycleComponentSheafClass X x hx) =
      cycleComponentSheafClass (X ⨯ Y) x' hx' := by
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension X.hom
  obtain ⟨e, he⟩ := Smooth.exists_smoothOfRelativeDimension Y.hom
  exact pullbackCoh_cycleComponentSheafClass_of_charts (d := d) (d' := d + e) prod.fst x x' hx hx'
    (preimage_cycleComponentAnalyticClosedSupport (prod.fst : X ⨯ Y ⟶ X) x x' hpre).subset
    (fun y hy hyU => tiedChartPair_prodFst x x' hx hpre y hy hyU)

end HodgeLadder.Fibre
