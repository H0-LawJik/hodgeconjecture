module

public import HodgeLadder.Fibre.Charts
public import HodgeLadder.Fibre.Preimage
public import HodgeLadder.General.CycleComponentLift
public import HodgeLadder.General.SmoothLocusRetract
public import HodgeLadder.Normalization.AdaptedChart
public import HodgeLadder.General.PointMapAnalytic

/-!
# Isomorphisms pull cycle classes back to cycle classes

Rung `fibre-class-pullback-iso` (sketch `docs/sketches/smooth-tied-charts.md`, ST6; red team
`docs/sketches/smooth-tied-charts.redteam.md`, findings 2, 9, 16 and change 3). Let `φ : X' ≅ X`
be an isomorphism over `Spec ℂ` of smooth integral projective varieties, `Z = closure {x}` of
codimension `p` in `X` and `Z' = closure {x'}` of codimension `p` in `X'`, with
`φ⁻¹ Z = Z'` on scheme points (`hpre`). Then `φ^*[Z] = [Z']` in `H^{2p}(X'(ℂ); ℚ)`. Exact, with
sign `+` and no scalar.

Proof. FC2 (`pullbackCoh_cycleComponentSheafClass_of_charts`, rung
`fibre-class-pullback-charts`) reduces the identity to a tied chart pair at every point `y` of
`Z'(ℂ) ∖ Z'_sing(ℂ)`. Three inputs supply it.

* `φ` maps `Z'(ℂ) ∖ Z'_sing(ℂ)` into `Z(ℂ) ∖ Z_sing(ℂ)`. The lifts of `φ` and `φ⁻¹` through the
  cycle components (`exists_cycleComponent_lift`, rung `cycle-component-lift`) are `l : Z' ⟶ Z`
  and `l' : Z ⟶ Z'` with `l' ≫ l = 𝟙 Z`, so `Z` is a retract of `Z'` over `Spec ℂ` and smoothness
  at `l' b` gives smoothness at `b` (`mem_smoothLocus_of_retract_of_comp_eq`, rung
  `smooth-locus-retract`).
* At `φ y` there is a holomorphic chart `e` of `X` adapted to `Z` (`exists_holomorphicAdaptedChart`,
  rung `holomorphic-adapted-chart`).
* `e' = e ∘ φ` is a holomorphic chart of `X'`: `Point.map` of a morphism is holomorphic for
  upstream's complex structures (`HodgeLadder.contMDiff_pointMap`, from upstream's
  `analyticAt_localChart_symm_map`), for `φ` and for `φ⁻¹`, so composing a chart of the maximal
  atlas of `X(ℂ)` with the homeomorphism `X'(ℂ) ≃ₜ X(ℂ)` gives a chart of the maximal atlas of
  `X'(ℂ)` (`HodgeLadder.isoMapHomeomorph_trans_mem_maximalAtlas`; both in the leaf
  `HodgeLadder.General.PointMapAnalytic`). The tie `(e (φ z)).2 = (e' z).2` holds by
  `rfl`, with no conjugation, reordering or scalar.

The ambient dimensions agree: `X'.hom = φ.hom.left ≫ X.hom`, and an isomorphism is smooth of
relative dimension `0` (Mathlib's open-immersion instance), so `X'` is smooth of relative
dimension `dim X` over `ℂ` and FC2 is applied with `d = d' = dim X`.

The set-level hypothesis comes from `preimage_closure_singleton_of_iso`:
`φ⁻¹ closure {x} = closure {φ⁻¹ x}` (a homeomorphism maps closures to closures), and
`φ⁻¹ x` has the coheight of `x` (`coheight_inv_left`, through Mathlib's
`Order.coheight_orderIso`), so the rung holds with no hypothesis at `x' = φ⁻¹ x`
(`pullbackCoh_cycleComponentSheafClass_of_iso_inv`). The test
module `HodgeLadder.Tests.BraidingP1p1` applies the rung to the factor swap of ℙ¹ × ℙ¹.

## Main results

* `HodgeLadder.Fibre.preimage_closure_singleton_of_iso`: `φ⁻¹ closure {x} = closure {φ⁻¹ x}`.
* `HodgeLadder.Fibre.coheight_inv_left`: `coheight (φ⁻¹ x) = coheight x`.
* `HodgeLadder.Fibre.map_mem_smoothSupportAmbientOpen_of_iso`: `φ` maps
  `X'(ℂ) ∖ Z'_sing(ℂ)` into `X(ℂ) ∖ Z_sing(ℂ)`.
* `HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_iso`: the rung,
  `pullbackCoh φ.hom (2 * p) [Z] = [Z']`.
* `HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_iso_inv`: the hypothesis-free form,
  `pullbackCoh φ.hom (2 * p) [closure {x}] = [closure {φ⁻¹ x}]`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Topology TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  HodgeLadder.Cup
open scoped Manifold ContDiff

namespace HodgeLadder.Fibre

/-- **An isomorphism pulls the closure of a point back to the closure of a point:** for
`φ : X' ≅ X` over `Spec ℂ` and a scheme point `x` of `X`, `φ⁻¹ closure {x} = closure {φ⁻¹ x}` on
scheme points. Mathlib's `Scheme.homeoOfIso` and `Homeomorph.preimage_closure`. -/
theorem preimage_closure_singleton_of_iso {X X' : Over (Spec ↧ℂ)} (φ : X' ≅ X) (x : X.left) :
    ⇑φ.hom.left ⁻¹' closure {x} = closure {φ.inv.left x} := by
  let e := Scheme.homeoOfIso ((Over.forget _).mapIso φ)
  have h1 : ⇑φ.hom.left = ⇑e := rfl
  have h2 : φ.inv.left x = e.symm x := rfl
  rw [h1, h2, e.preimage_closure, ← Set.image_singleton, e.image_symm]

/-- **An isomorphism preserves coheight:** for `φ : X' ≅ X` over `Spec ℂ` and a scheme point `x`
of `X`, `coheight (φ⁻¹ x) = coheight x`. The homeomorphism `X.left ≃ₜ X'.left` of `φ⁻¹` is an
order isomorphism for the specialization order (Mathlib `Scheme.le_iff_specializes`,
`IsInducing.specializes_iff`), and `Order.coheight_orderIso` concludes. Red team of
`fibre-class-pullback-iso`, finding 8. -/
theorem coheight_inv_left {X X' : Over (Spec ↧ℂ)} (φ : X' ≅ X) (x : X.left) :
    Order.coheight (φ.inv.left x) = Order.coheight x := by
  let e := Scheme.homeoOfIso ((Over.forget _).mapIso φ)
  let o : X.left ≃o X'.left :=
    { toEquiv := e.symm.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [Scheme.le_iff_specializes]
        exact e.symm.isInducing.specializes_iff }
  exact Order.coheight_orderIso o x

section Varieties

variable {X X' : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  [IsIntegral X'.left] [Smooth X'.hom] [IsProjective X'.hom]

/-- **An isomorphism matches the smooth loci of the cycle components.** For `φ : X' ≅ X` and
`φ⁻¹ closure {x} = closure {x'}`, a complex point `y` of `X'(ℂ) ∖ Z'_sing(ℂ)` maps to
`X(ℂ) ∖ Z_sing(ℂ)` (upstream's `cycleComponentSmoothSupportAmbientOpen`). The lifts
`l : Z' ⟶ Z` of `φ` and `l' : Z ⟶ Z'` of `φ⁻¹` through the cycle components satisfy
`l' ≫ l = 𝟙 Z`, so smoothness of `Z'` over `ℂ` at `l' b` gives smoothness of `Z` at `b`
(`mem_smoothLocus_of_retract_of_comp_eq`). -/
theorem map_mem_smoothSupportAmbientOpen_of_iso (φ : X' ≅ X) (x : X.left) (x' : X'.left)
    (hpre : ⇑φ.hom.left ⁻¹' closure {x} = closure {x'}) (y : ComplexPoint X')
    (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen X' x') :
    Point.map φ.hom y ∈ cycleComponentSmoothSupportAmbientOpen X x := by
  have hinv : ∀ z, φ.hom.left (φ.inv.left z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, φ.inv_hom_id]; rfl
  have hinv' : ∀ z, φ.inv.left (φ.hom.left z) = z := fun z => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, φ.hom_inv_id]; rfl
  obtain ⟨l, hl⟩ := exists_cycleComponent_lift φ.hom.left x' x (by
    rw [← hpre]; exact Set.image_preimage_subset _ _)
  obtain ⟨l', hl'⟩ := exists_cycleComponent_lift φ.inv.left x x' (by
    rintro _ ⟨z, hz, rfl⟩
    rw [← hpre]
    change φ.hom.left (φ.inv.left z) ∈ closure {x}
    rw [hinv]; exact hz)
  have hσ : l' ≫ l = 𝟙 _ := by
    rw [← cancel_mono (cycleComponentι X.left x), Category.assoc, hl, ← Category.assoc, hl',
      Category.assoc, ← Over.comp_left, φ.inv_hom_id, Over.id_left, Category.comp_id,
      Category.id_comp]
  have hg : l ≫ cycleComponentι X.left x ≫ X.hom = cycleComponentι X'.left x' ≫ X'.hom := by
    rw [← Category.assoc, hl, Category.assoc, Over.w φ.hom]
  have hU : ∀ {T : Over (Spec ↧ℂ)} [IsIntegral T.left] [Smooth T.hom] [IsProjective T.hom]
      (t : T.left) (w : ComplexPoint T), w ∈ cycleComponentSmoothSupportAmbientOpen T t ↔
        w.underlying ∉ cycleComponentι T.left t ''
          ((cycleComponentι T.left t ≫ T.hom).smoothLocus : Set (cycleComponent T.left t))ᶜ :=
    fun _ _ => Iff.rfl
  rw [hU] at hyU ⊢
  rintro ⟨b, hb, hbeq⟩
  apply hb
  apply mem_smoothLocus_of_retract_of_comp_eq _ l _ hg l' hσ b
  by_contra hns
  apply hyU
  refine ⟨l' b, hns, ?_⟩
  rw [← Scheme.Hom.comp_apply, hl', Scheme.Hom.comp_apply]
  rw [hbeq]
  exact hinv' _

/-- **Rung `fibre-class-pullback-iso`.** Let `φ : X' ≅ X` be an isomorphism over `Spec ℂ` of
smooth integral projective varieties, `x` a point of `X` and `x'` a point of `X'`, both of
coheight `p`, with `φ⁻¹ closure {x} = closure {x'}` on scheme points (`hpre`; for every `x` it
holds with `x' = φ⁻¹ x` by `preimage_closure_singleton_of_iso`). Then `φ^*[Z] = [Z']` in
`H^{2p}(X'(ℂ); ℚ)`, with `Z = closure {x}` and `Z' = closure {x'}`. Exact, sign `+`, no scalar:
FC2 with the tied charts `e` at `φ y` and `e ∘ φ` at `y`, whose normal coordinates agree by
`rfl`. -/
theorem pullbackCoh_cycleComponentSheafClass_of_iso (φ : X' ≅ X) (x : X.left) (x' : X'.left)
    {p : ℕ} (hx : Order.coheight x = p) (hx' : Order.coheight x' = p)
    (hpre : ⇑φ.hom.left ⁻¹' closure {x} = closure {x'}) :
    pullbackCoh φ.hom (2 * p) (cycleComponentSheafClass X x hx) =
      cycleComponentSheafClass X' x' hx' := by
  have : SmoothOfRelativeDimension (dim X.left) X'.hom := by
    have h := smoothOfRelativeDimension_comp (n := 0) (m := dim X.left) φ.hom.left X.hom
    rw [zero_add, Over.w φ.hom] at h
    exact h
  have hZ := preimage_cycleComponentAnalyticClosedSupport φ.hom x x' hpre
  refine pullbackCoh_cycleComponentSheafClass_of_charts (d := dim X.left) (d' := dim X.left)
    φ.hom x x' hx hx' hZ.le ?_
  intro y hy hyU
  have hwZ : Point.map φ.hom y ∈
      (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) := by
    rw [← hZ] at hy; exact hy
  obtain ⟨e, L, he, hS, hye⟩ := Normalization.exists_holomorphicAdaptedChart X x hx _ hwZ
    (map_mem_smoothSupportAmbientOpen_of_iso φ x x' hpre y hyU)
  let H := (Point.isoMapHomeomorph φ).toOpenPartialHomeomorph
  refine ⟨dim X.left - p, dim X.left - p, e, H.trans e, ⟨L, he⟩, ⟨L, ?_⟩, hS, ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_assoc]
    exact isoMapHomeomorph_trans_mem_maximalAtlas φ he
  · intro z hz
    rw [← hZ]
    exact hS _ hz.2
  · exact ⟨trivial, hye⟩
  · intro z hz
    exact hz.2
  · intro z _
    rfl

/-- **The rung with no hypothesis:** for `φ : X' ≅ X` and a point `x` of `X` of coheight `p`,
`φ^*[closure {x}] = [closure {φ⁻¹ x}]` in `H^{2p}(X'(ℂ); ℚ)`, the ledger title
"[Z] back to [φ⁻¹ Z]". `hpre` is `preimage_closure_singleton_of_iso` and the coheight of
`φ⁻¹ x` is `coheight_inv_left`. Exact, sign `+`. -/
theorem pullbackCoh_cycleComponentSheafClass_of_iso_inv (φ : X' ≅ X) (x : X.left) {p : ℕ}
    (hx : Order.coheight x = p) :
    pullbackCoh φ.hom (2 * p) (cycleComponentSheafClass X x hx) =
      cycleComponentSheafClass X' (φ.inv.left x) ((coheight_inv_left φ x).trans hx) :=
  pullbackCoh_cycleComponentSheafClass_of_iso φ x (φ.inv.left x) hx _
    (preimage_closure_singleton_of_iso φ x)

end Varieties

end HodgeLadder.Fibre
