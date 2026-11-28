module

public import HodgeLadder.Fibre.Charts
public import HodgeLadder.Fibre.Preimage
public import HodgeLadder.Fibre.ProdSmoothLocus
public import HodgeLadder.Normalization.AdaptedChart
public import HodgeLadder.Normalization.ProductChart

/-!
# Tied chart pairs for the first projection of a product

Rung `prod-fst-tied-charts` (ST4 of sketch `docs/sketches/smooth-tied-charts.md`; red team
`docs/sketches/smooth-tied-charts.redteam.md`, finding 8). Let `X` be a smooth integral
projective variety and `Y` a smooth projective scheme over `ℂ`, of relative dimensions `d`, `e`,
with `X ⨯ Y` integral; let `Z = closure {x} ⊆ X` have codimension `p`, and let `Z' = closure {x'} ⊆ X ⨯ Y` with `pr₁⁻¹ Z = Z'` on scheme points
(`hpre`). At every point `y` of `Z'(ℂ) ∖ Z'_sing(ℂ)` a tied chart pair for `pr₁` exists
(`HodgeLadder.Fibre.TiedChartPair`). This is the hypothesis `hcharts` of
`pullbackCoh_cycleComponentSheafClass_of_charts` (`fibre-class-pullback-charts`) for `g = pr₁`.
No integrality of `Y` is bound: `localChart Y e` and `prodChart_mem_maximalAtlas` need only
`[SmoothOfRelativeDimension e Y.hom]`, and `[IsIntegral (X ⨯ Y).left]` is the binder that
`cycleComponentAnalyticClosedSupport (X ⨯ Y) x'` needs; `[IsIntegral X.left]` is needed by
`cycleComponentAnalyticClosedSupport X x` and `exists_holomorphicAdaptedChart` (red team,
change 1).

Construction. `pr₁ y` lies in `Z(ℂ) ∖ Z_sing(ℂ)` (`fibre-preimage-support` for `Z`,
`prod-fst-smooth-locus` for the smooth locus), so `exists_holomorphicAdaptedChart` gives a chart
`φ : X(ℂ) ⇀ ℂ^(d-p) × ℂ^p` adapted to `Z` at `pr₁ y`, holomorphic after a `ℂ`-linear
`L : ℂ^(d-p) × ℂ^p ≃ ℂ^d`. With `ψ` upstream's chart of `Y` at `pr₂ y`, the product chart
`P = prodChart X Y (φ ≫ L) ψ` is in the maximal analytic atlas of `(X ⨯ Y)(ℂ)`
(`prodChart_mem_maximalAtlas`). The chart of the pair is `e' = P ≫ M⁻¹`, where
`M = prodNormalReorder L : ℂ^(d-p+e) × ℂ^p ≃ ℂ^(d+e)` moves the normal block `ℂ^p` of `φ` to the
second slot and keeps the tangent coordinates of `φ` before those of `ψ`. Then
`(e' z).2 = (φ (pr₁ z)).2` for every `z` (`prodNormalReorder_symm_apply_snd`), which is the tie,
and adaptedness of `e'` to `Z'` is that of `φ` to `Z` read through `pr₁⁻¹ Z(ℂ) = Z'(ℂ)`.

Signs. None: the tie is an equality of normal coordinates, with no scalar and no conjugation.
The reordering `M` permutes only the tangent block, which `chartNormalProjectionCoclass` does
not read (row "Tied chart pair" of `docs/conventions.md`).

## Main definitions

* `HodgeLadder.Fibre.prodNormalReorder`: the linear reordering
  `ℂ^(m+e) × ℂ^p ≃ ℂ^(d+e)` through `L : ℂ^m × ℂ^p ≃ ℂ^d`.

## Main results

* `HodgeLadder.Fibre.prodNormalReorder_symm_apply_snd`: the normal block of
  `M⁻¹ (Fin.append (L u) w)` is `u.2`.
* `HodgeLadder.Fibre.prodNormalReorder_symm_apply_fst`: its tangent block is `u.1 ++ w`.
* `HodgeLadder.Fibre.tiedChartPair_prodFst`: ST4, a tied chart pair for `pr₁` at every point of
  `Z'(ℂ) ∖ Z'_sing(ℂ)`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.ComplexPointProd
open scoped Manifold ContDiff

namespace HodgeLadder.Fibre

/-- The reordering `ℂ^(m+e) × ℂ^p ≃ ℂ^(d+e)` built from `L : ℂ^m × ℂ^p ≃ ℂ^d`: split
`ℂ^(m+e)` as `ℂ^m × ℂ^e` (`finAppendEquiv`), move the block `ℂ^p` next to `ℂ^m`, apply `L`, and
append the block `ℂ^e`, so `(s ++ w, t) ↦ L (s, t) ++ w`. A `ℂ`-linear map; it moves the normal
block `ℂ^p` and keeps the order of the tangent coordinates. -/
def prodNormalReorder {m p d e : ℕ} (L : ((Fin m → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ)) :
    ((Fin (m + e) → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin (d + e) → ℂ) :=
  (((finAppendEquiv m e).symm.prodCongr (ContinuousLinearEquiv.refl ℂ (Fin p → ℂ))).trans
    (ContinuousLinearEquiv.prodAssoc ℂ _ _ _)).trans <|
  (((ContinuousLinearEquiv.refl ℂ (Fin m → ℂ)).prodCongr
    (ContinuousLinearEquiv.prodComm ℂ _ _)).trans
    (ContinuousLinearEquiv.prodAssoc ℂ _ _ _).symm).trans <|
  (L.prodCongr (ContinuousLinearEquiv.refl ℂ (Fin e → ℂ))).trans (finAppendEquiv d e)

/-- The normal block of the inverse reordering: `(M⁻¹ (L u ++ w)).2 = u.2` for
`M = prodNormalReorder L`. Exact, no sign. -/
theorem prodNormalReorder_symm_apply_snd {m p d e : ℕ}
    (L : ((Fin m → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ)) (u : (Fin m → ℂ) × (Fin p → ℂ))
    (w : Fin e → ℂ) : ((prodNormalReorder (e := e) L).symm (Fin.append (L u) w)).2 = u.2 := by
  simp [prodNormalReorder, ← finAppendEquiv_apply]

/-- The tangent block of the inverse reordering: `(M⁻¹ (L u ++ w)).1 = u.1 ++ w`, the tangent
coordinates of `u` first, then `w`. -/
theorem prodNormalReorder_symm_apply_fst {m p d e : ℕ}
    (L : ((Fin m → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ)) (u : (Fin m → ℂ) × (Fin p → ℂ))
    (w : Fin e → ℂ) :
    ((prodNormalReorder (e := e) L).symm (Fin.append (L u) w)).1 = Fin.append u.1 w := by
  simp [prodNormalReorder, ← finAppendEquiv_apply]

/-- **Rung `prod-fst-tied-charts` (ST4).** Let `Z = closure {x} ⊆ X` have codimension `p` and
let `pr₁⁻¹ closure {x} = closure {x'}` in `X ⨯ Y` on scheme points. At every point `y` of
`Z'(ℂ) ∖ Z'_sing(ℂ)`, with `Z' = closure {x'}`, an adapted chart `φ` of `X` at `pr₁ y` and
upstream's chart of `Y` at `pr₂ y` give a tied chart pair for `pr₁ : X ⨯ Y ⟶ X`: the second chart
is the product chart with the normal block `ℂ^p` of `φ` moved to the second slot, and the normal
coordinates agree, `(φ (pr₁ z)).2 = (e' z).2`. Exact, no sign. -/
theorem tiedChartPair_prodFst {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral (X ⨯ Y).left] {d e : ℕ} [SmoothOfRelativeDimension d X.hom]
    [SmoothOfRelativeDimension e Y.hom] (x : X.left) (x' : (X ⨯ Y).left) {p : ℕ}
    (hx : Order.coheight x = p)
    (hpre : ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {x} = closure {x'})
    (y : ComplexPoint (X ⨯ Y))
    (hy : y ∈ (cycleComponentAnalyticClosedSupport (X ⨯ Y) x' : Set (ComplexPoint (X ⨯ Y))))
    (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen (X ⨯ Y) x') :
    TiedChartPair (prod.fst : X ⨯ Y ⟶ X) d (d + e) p (cycleComponentAnalyticClosedSupport X x)
      (cycleComponentAnalyticClosedSupport (X ⨯ Y) x') y := by
  obtain rfl := SmoothOfRelativeDimension.dim_eq (f := X.hom) d
  have hpreC := preimage_cycleComponentAnalyticClosedSupport (prod.fst : X ⨯ Y ⟶ X) x x' hpre
  have hZ' : ∀ z : ComplexPoint (X ⨯ Y),
      z ∈ (cycleComponentAnalyticClosedSupport (X ⨯ Y) x' : Set (ComplexPoint (X ⨯ Y))) ↔
        Point.map (prod.fst : X ⨯ Y ⟶ X) z ∈
          (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) := by
    intro z; rw [← hpreC]; rfl
  have haU := map_fst_mem_smoothSupportAmbientOpen x x' hpre y hy hyU
  obtain ⟨φ, L, hφ, hS, ha⟩ :=
    HodgeLadder.Normalization.exists_holomorphicAdaptedChart X x hx _ ((hZ' y).mp hy) haU
  let ψ := localChart Y e (Point.map (prod.snd : X ⨯ Y ⟶ Y) y)
  let P := prodChart X Y (φ.trans L.toHomeomorph.toOpenPartialHomeomorph) ψ
  let M := prodNormalReorder (e := e) L
  let e' := P.trans M.symm.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : e'.source = {z | Point.map (prod.fst : X ⨯ Y ⟶ X) z ∈ φ.source ∧
      Point.map (prod.snd : X ⨯ Y ⟶ Y) z ∈ ψ.source} := by
    simp [e', P, prodChart_source]
  have htie : ∀ z, (e' z).2 = (φ (Point.map (prod.fst : X ⨯ Y ⟶ X) z)).2 := by
    intro z
    change ((M.symm (P z)).2) = _
    rw [prodChart_apply]
    exact prodNormalReorder_symm_apply_snd L _ _
  refine ⟨_, _, φ, e', ⟨L, hφ⟩, ⟨M, ?_⟩, hS, ?_, ?_, ?_, ?_⟩
  · apply StructureGroupoid.mem_maximalAtlas_of_eqOnSource (e := P)
    · constructor
      · simp [e']
      · intro z _
        simp [e']
    · exact prodChart_mem_maximalAtlas hφ
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin e → ℂ)) (n := ω) _)
  · intro z hz
    rw [hsrc] at hz
    rw [hZ', htie]
    exact hS _ hz.1
  · rw [hsrc]
    exact ⟨ha, mem_localChart_source Y e _⟩
  · intro z hz
    rw [hsrc] at hz
    exact hz.1
  · intro z _
    exact (htie z).symm

end HodgeLadder.Fibre
