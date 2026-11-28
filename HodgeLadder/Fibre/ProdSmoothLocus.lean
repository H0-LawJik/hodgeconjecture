module

public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Component.SmoothSupportPurity
public import HodgeLadder.General.CycleComponentLift
public import HodgeLadder.General.SmoothLocusRetract
public import HodgeLadder.Segre.General

/-!
# The first projection maps the smooth part of `pr₁⁻¹ Z` into the smooth part of `Z`

Rung `prod-fst-smooth-locus` (sketch `docs/sketches/smooth-tied-charts.md`, ST3; red team
`docs/sketches/smooth-tied-charts.redteam.md`, findings 6 and 7, and
`docs/sketches/prod-fst-smooth-locus.redteam.md`). Let `X`, `Y` be smooth projective
schemes over `ℂ` with integral product, `x` a scheme point of `X` with reduced closure
`Z`, and `x'` a scheme point of `X ⨯ Y` with `pr₁⁻¹ closure {x} = closure {x'}` on scheme points,
so that `Z' = closure {x'}` is `pr₁⁻¹ Z` as a set. Then `pr₁` maps every complex point of
`Z'(ℂ) ∖ Z'_sing(ℂ)` into `X(ℂ) ∖ Z_sing(ℂ)`, where `Z_sing` is upstream's singular locus of the
cycle component (`cycleComponentSmoothSupportAmbientOpen`). This is an inclusion of sets; the
equality it steps toward is `fibre-class-pullback-prod`.

Proof. Let `y` be a complex point of `Z'` off `Z'_sing`, `w` the point of the cycle component `Z'`
over it and `a` the point of `Z` over `pr₁ y`. Three lifts through the closed immersions
`cycleComponentι` (rung `cycle-component-lift`, reduced sources):

* `q : Z' ⟶ Z`, the restriction of `pr₁`;
* `σ : Z ⟶ Z'`, the lift of `z ↦ (z, pr₂ y)`, built as `prod.lift` in `Over (Spec ℂ)`; it is a
  section of `q`, since `cycleComponentι X.left x` is a monomorphism;
* `l : Spec ℂ ⟶ Z`, the lift of the complex point `pr₁ y`; `l ≫ σ` and `y` agree after
  `cycleComponentι`, by `prod.hom_ext`, so `σ a = w`.

Then smoothness of `Z' → Spec ℂ` at `w = σ a` gives smoothness of `Z → Spec ℂ` at `a`, by rung
`smooth-locus-retract`. No identification `Z' ≅ Z ×_ℂ Y` is used, and no smoothness of `Z`.

No integrality of `X` or of `Y` is bound: upstream's `cycleComponentSmoothSupportAmbientOpen X x`
needs only `[IsProjective X.hom]`, and `[IsIntegral (X ⨯ Y).left]` is the one binder that
`cycleComponentAnalyticClosedSupport (X ⨯ Y) x'` needs and instance search does not supply. The
posted statement also bound `[IsIntegral X.left]` and `[IsIntegral Y.left]`; dropping them is
stronger (red team, change 1).

Known weakness (`docs/gaps.md`): the checked instances, the generic points below and
`Z = {∞} ⊆ ℙ¹` (`HodgeLadder.Tests.ProdSmoothLocusP1p1`), have `Z_sing = ∅`, so the conclusion
holds there for a reason independent of the retract argument; no integral `Z` with `Z_sing ≠ ∅`
is checked at the pin.

## Main results

* `HodgeLadder.Fibre.map_fst_mem_smoothSupportAmbientOpen`: `pr₁` maps `Z'(ℂ) ∖ Z'_sing(ℂ)` into
  `X(ℂ) ∖ Z_sing(ℂ)` when `pr₁⁻¹ closure {x} = closure {x'}`.
* `HodgeLadder.Fibre.map_fst_mem_smoothSupportAmbientOpen_of_mem`: the same without `y ∈ Z'(ℂ)`;
  off `Z'` the point `pr₁ y` lies off `Z`, hence in the ambient open.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeLadder.Fibre

/-- ST3 `prod-fst-smooth-locus`: if `pr₁⁻¹ closure {x} = closure {x'}` on scheme points, then
`pr₁ : X ⨯ Y ⟶ X` maps every complex point `y` of `Z'(ℂ) ∖ Z'_sing(ℂ)` into `X(ℂ) ∖ Z_sing(ℂ)`,
with `Z = closure {x}`, `Z' = closure {x'}` and upstream's `cycleComponentSmoothSupportAmbientOpen`
for the complements of the singular loci. Proof: the section `z ↦ (z, pr₂ y)` of `Z' ⟶ Z` and
`mem_smoothLocus_of_retract_of_comp_eq`. -/
theorem map_fst_mem_smoothSupportAmbientOpen {X Y : Over (Spec ↧ℂ)}
    [Smooth X.hom] [IsProjective X.hom] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral (X ⨯ Y).left]
    (x : X.left) (x' : (X ⨯ Y).left)
    (hpre : ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {x} = closure {x'})
    (y : ComplexPoint (X ⨯ Y))
    (hy : y ∈ (cycleComponentAnalyticClosedSupport (X ⨯ Y) x' : Set (ComplexPoint (X ⨯ Y))))
    (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen (X ⨯ Y) x') :
    Point.map (prod.fst : X ⨯ Y ⟶ X) y ∈ cycleComponentSmoothSupportAmbientOpen X x := by
  -- the point `a` of `Z` over `pr₁ y`; the goal is that `a` is a smooth point of `Z`
  intro hmem
  obtain ⟨a, ha, hax⟩ := hmem
  apply ha
  set ι := cycleComponentι X.left x
  set ι' := cycleComponentι (X ⨯ Y).left x'
  -- the point `w` of `Z'` over `y`, in the smooth locus of `Z'`
  obtain ⟨w, hw⟩ : y.underlying ∈ Set.range ι' := by
    rw [range_cycleComponentι]; exact hy
  have hwU : w ∈ (ι' ≫ (X ⨯ Y).hom).smoothLocus := by
    by_contra h
    exact hyU ⟨w, h, hw⟩
  -- `q : Z' ⟶ Z`, the lift of `pr₁`
  obtain ⟨q, hq⟩ := exists_cycleComponent_lift (prod.fst : X ⨯ Y ⟶ X).left x' x (by
    rw [← hpre]; exact Set.image_preimage_subset _ _)
  -- `σ : Z ⟶ Z'`, the lift of `z ↦ (z, pr₂ y)`
  let Zo : Over (Spec ↧ℂ) := Over.mk (ι ≫ X.hom)
  let b : ComplexPoint Y := Point.map prod.snd y
  let c : Zo ⟶ Y := Over.homMk (Zo.hom ≫ b.left) (by
    rw [Category.assoc, Over.w b]; exact Category.comp_id _)
  let s : Zo ⟶ X ⨯ Y := prod.lift (Over.homMk ι rfl) c
  have hs : Set.range (s.left : cycleComponent X.left x ⟶ (X ⨯ Y).left) ⊆ closure {x'} := by
    rintro _ ⟨z, rfl⟩
    rw [← hpre, Set.mem_preimage, ← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_fst]
    rw [← range_cycleComponentι X.left x]
    exact ⟨z, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_lift_cycleComponentι
    (W := cycleComponent X.left x) s.left x' hs
  -- `σ` is a section of `q`, since `ι` is a monomorphism
  have hσq : σ ≫ q = 𝟙 _ := by
    rw [← cancel_mono ι, Category.assoc, hq, ← Category.assoc, hσ, Category.id_comp,
      ← Over.comp_left, prod.lift_fst]
    rfl
  -- the lift `ã : Spec ℂ ⟶ Z` of the complex point `pr₁ y`
  have : IsReduced (Over.mk (𝟙 (Spec ↧ℂ))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ)))
  let a' : ComplexPoint X := Point.map prod.fst y
  have ha' : Set.range a'.left ⊆ closure {x} := by
    rintro _ ⟨t, rfl⟩
    rw [@Subsingleton.elim (PrimeSpectrum ℂ) _ t (IsLocalRing.closedPoint ℂ)]
    change a'.underlying ∈ closure {x}
    rw [← hax, ← range_cycleComponentι X.left x]
    exact ⟨a, rfl⟩
  obtain ⟨l, hl⟩ := exists_lift_cycleComponentι a'.left x ha'
  let pt : (Over.mk (𝟙 (Spec ↧ℂ))).left := IsLocalRing.closedPoint ℂ
  have hla : l pt = a := by
    apply ι.isClosedEmbedding.injective
    change (l ≫ cycleComponentι X.left x) pt = _
    rw [hl, hax]
    rfl
  -- `l` followed by `s` is the complex point `y`, so `σ a = w`
  have hlw : l ≫ ι ≫ X.hom = 𝟙 _ := by
    rw [← Category.assoc, hl]; exact Over.w a'
  let L : Over.mk (𝟙 (Spec ↧ℂ)) ⟶ Zo := Over.homMk l hlw
  have hLs : L ≫ s = y := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst]
      ext1
      exact hl
    · rw [Category.assoc, prod.lift_snd]
      ext1
      change (l ≫ ι ≫ X.hom) ≫ b.left = _
      rw [hlw, Category.id_comp]
      rfl
  have hσa : σ a = w := by
    apply ι'.isClosedEmbedding.injective
    change (σ ≫ cycleComponentι (X ⨯ Y).left x') a = _
    rw [hσ, hw, ← hla]
    change (L ≫ s).left pt = _
    rw [hLs]
    rfl
  -- smoothness of `Z'` at `w` descends to `Z` at `a`
  refine mem_smoothLocus_of_retract_of_comp_eq (ι ≫ X.hom) q (ι' ≫ (X ⨯ Y).hom) ?_ σ hσq a ?_
  · rw [← Category.assoc, hq, Category.assoc, Over.w]
  · rw [hσa]; exact hwU

/-- ST3 without the hypothesis `y ∈ Z'(ℂ)`: every complex point of `(X ⨯ Y)(ℂ) ∖ Z'_sing(ℂ)` maps
under `pr₁` into `X(ℂ) ∖ Z_sing(ℂ)`. Off `Z'` the image lies off `Z = closure {x}` by `hpre`, and
every complex point off `Z` lies in the ambient open; on `Z'` this is
`map_fst_mem_smoothSupportAmbientOpen`. -/
theorem map_fst_mem_smoothSupportAmbientOpen_of_mem {X Y : Over (Spec ↧ℂ)}
    [Smooth X.hom] [IsProjective X.hom] [Smooth Y.hom] [IsProjective Y.hom]
    [IsIntegral (X ⨯ Y).left]
    (x : X.left) (x' : (X ⨯ Y).left)
    (hpre : ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {x} = closure {x'})
    (y : ComplexPoint (X ⨯ Y))
    (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen (X ⨯ Y) x') :
    Point.map (prod.fst : X ⨯ Y ⟶ X) y ∈ cycleComponentSmoothSupportAmbientOpen X x := by
  by_cases hy : y.underlying ∈ closure {x'}
  · exact map_fst_mem_smoothSupportAmbientOpen x x' hpre y hy hyU
  · rintro ⟨a, -, hax⟩
    apply hy
    rw [← hpre]
    change (Point.map (prod.fst : X ⨯ Y ⟶ X) y).underlying ∈ closure {x}
    rw [← hax, ← range_cycleComponentι X.left x]
    exact ⟨a, rfl⟩

/-- Elaboration check at codimension zero: the generic points satisfy `hpre` and `hy`. Both
ambient opens are `⊤` here, so the conclusion also follows from
`HodgeLadder.Tests.cycleComponentSmoothSupportAmbientOpen_genericPoint_eq_top`, and this example
does not test the retract argument; the instance at a proper `Z` is
`HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst`. -/
example {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] [IsIntegral (X ⨯ Y).left]
    (y : ComplexPoint (X ⨯ Y))
    (hyU : y ∈ cycleComponentSmoothSupportAmbientOpen (X ⨯ Y) (genericPoint (X ⨯ Y).left)) :
    Point.map (prod.fst : X ⨯ Y ⟶ X) y ∈
      cycleComponentSmoothSupportAmbientOpen X (genericPoint X.left) :=
  map_fst_mem_smoothSupportAmbientOpen _ _
    (by rw [genericPoint_closure, genericPoint_closure, Set.preimage_univ]) y
    (by
      change y.underlying ∈ closure {genericPoint (X ⨯ Y).left}
      rw [genericPoint_closure]
      trivial)
    hyU

end HodgeLadder.Fibre
