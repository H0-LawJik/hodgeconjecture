module

public import HodgeLadder.Hodge.HolomorphicFunctionPullback
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.HolomorphicPoincare

/-!
# The chain rule for pulled-back holomorphic forms, and the descent

For `g : X ⟶ Y` between smooth complex schemes of relative dimensions `d` and `e`, an open
`V ⊆ Y(ℂ)`, a chart `e'` at `z' ∈ X(ℂ)` and a chart `e_z` at `z ∈ Y(ℂ)`, write
`F = e_z ∘ Point.map g ∘ e'⁻¹`. The chart evaluation of `Algebra.DeRham.map
(holomorphicFunctionPullback g V) p θ` at `y'` is the chart evaluation of `θ` at `F y'`,
precomposed in every slot with `fderiv ℂ F y'`. This is upstream's chart-change convention
(`chartEvaluation_fixedChartTransition`), which is the case `g = 𝟙 X`. Consequently the map on
Kähler forms carries `chartEvaluationKernel` into `chartEvaluationKernel`. This is sub-rung H2
of `holomorphic-form-pullback`.

## Main results

* `HodgeLadder.differentiableAt_chart_pointMap`: `F` is complex differentiable at `y'`.
* `HodgeLadder.chartSectionDifferential_holomorphicFunctionPullback`: the chain rule for the
  coordinate derivative of `f ∘ g`.
* `HodgeLadder.chartEvaluation_map_holomorphicFunctionPullback`: the chain rule for forms.
* `HodgeLadder.map_holomorphicFunctionPullback_mem_chartEvaluationKernel`: the descent.
* `HodgeLadder.chartEvaluation_map_holomorphicFunctionPullback_id`: at `g = 𝟙 X` the chain rule
  is upstream's `chartEvaluation_fixedChartTransition`.

The identity law enters at chart level, `chartEvaluation_map_holomorphicFunctionPullback_id_left`.
A statement `Algebra.DeRham.map ℂ (holomorphicFunctionPullback (𝟙 X) V) p θ = θ` compares the
`Algebra ℂ` instances over the preimage of `V` along `𝟙 X` and over `V`, and times out in
elaboration; H3 states the identity law in restriction form instead (red team
`docs/sketches/holomorphic-form-chain-rule.redteam.md`, finding 6).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeLadder

variable {X Y : Over (Spec ↧ℂ)} (g : X ⟶ Y) {d e : ℕ}
  [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]

/-- The coordinates `w` in the chart at `z'` whose point maps under `g` into the source of the
chart at `z` form an open set. -/
theorem isOpen_chart_pointMap_preimage (z' : ComplexPoint X) (z : ComplexPoint Y) :
    IsOpen ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').target ∩
      (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm ⁻¹'
        (Point.map g ⁻¹' (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source)) := by
  have hs : IsOpen (Point.map g ⁻¹' (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :=
    (isOpen_extChartAt_source z).preimage (contMDiff_pointMap (d := d) (e := e) g).continuous
  simpa [extChartAt_target, extChartAt_coe_symm] using
    (chartAt (Fin d → ℂ) z').isOpen_inter_preimage_symm hs

/-- **H2a.** The map `g` read in the chart at `z'` of `X` and the chart at `z` of `Y` is complex
differentiable at every `y'` of the first chart target whose point maps into the second chart
source. -/
theorem differentiableAt_chart_pointMap (z' : ComplexPoint X) (z : ComplexPoint Y)
    {y' : Fin d → ℂ} (hy' : y' ∈ (extChartAt 𝓘(ℂ, Fin d → ℂ) z').target)
    (hz : Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y') ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :
    DifferentiableAt ℂ (extChartAt 𝓘(ℂ, Fin e → ℂ) z ∘ Point.map g ∘
      (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm) y' := by
  have h := (contMDiffOn_iff (n := ω)).1
    ((contMDiff_pointMap (d := d) (e := e) g).contMDiffOn (s := Set.univ))
  have hmem : y' ∈ (extChartAt 𝓘(ℂ, Fin d → ℂ) z').target ∩
      (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm ⁻¹'
        (Set.univ ∩ Point.map g ⁻¹' (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :=
    ⟨hy', trivial, hz⟩
  have hopen : IsOpen ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').target ∩
      (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm ⁻¹'
        (Set.univ ∩ Point.map g ⁻¹' (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source)) := by
    simpa only [Set.univ_inter] using isOpen_chart_pointMap_preimage g z' z
  exact ((h.2 z' z y' hmem).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)

/-- The extension by zero of `f ∘ g` is the extension by zero of `f`, composed with `g`. -/
theorem extendedSection_holomorphicFunctionPullback (V : Opens (TopCat.of (ComplexPoint Y)))
    (f : OpenHolomorphicFunctions Y e (op V)) (x : ComplexPoint X) :
    extendedSection X d (op ((Opens.map (Cup.pointMap g)).obj V))
        (holomorphicFunctionPullback g V f) x =
      extendedSection Y e (op V) f (Point.map g x) := by
  by_cases hx : x ∈ ((Opens.map (Cup.pointMap g)).obj V : Set (ComplexPoint X))
  · have hgx : Point.map g x ∈ (V : Set (ComplexPoint Y)) := hx
    have h1 := Subtype.val_injective.extend_apply (holomorphicFunctionPullback (d := d) g V f).1
      (0 : ComplexPoint X → ℂ) (⟨x, hx⟩ : (Opens.map (Cup.pointMap g)).obj V)
    have h2 := Subtype.val_injective.extend_apply f.1 (0 : ComplexPoint Y → ℂ)
      (⟨Point.map g x, hgx⟩ : V)
    exact h1.trans h2.symm
  · have hgx : Point.map g x ∉ (V : Set (ComplexPoint Y)) := hx
    unfold extendedSection
    rw [Function.extend_apply', Function.extend_apply']
    · rfl
    · rintro ⟨a, ha⟩
      exact hgx (ha ▸ a.2)
    · rintro ⟨a, ha⟩
      exact hx (ha ▸ a.2)

/-- In charts, `f ∘ g` reads as the chart expression of `f` composed with
`F = e_z ∘ Point.map g ∘ e'⁻¹`, wherever `g (e'⁻¹ w)` lies in the source of the chart at `z`. -/
theorem chartSection_holomorphicFunctionPullback (V : Opens (TopCat.of (ComplexPoint Y)))
    (z' : ComplexPoint X) (z : ComplexPoint Y) (f : OpenHolomorphicFunctions Y e (op V))
    {w : Fin d → ℂ}
    (hz : Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm w) ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :
    chartSection X d (op ((Opens.map (Cup.pointMap g)).obj V)) z'
        (holomorphicFunctionPullback g V f) w =
      chartSection Y e (op V) z f (extChartAt 𝓘(ℂ, Fin e → ℂ) z
        (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm w))) := by
  simp only [chartSection, Function.comp_apply]
  rw [(extChartAt 𝓘(ℂ, Fin e → ℂ) z).left_inv hz]
  exact extendedSection_holomorphicFunctionPullback g V f _

/-- If `y'` lies in the chart domain of `g⁻¹ V` at `z'` and `g (e'⁻¹ y')` lies in the source of
the chart at `z`, then `F y' = e_z (g (e'⁻¹ y'))` lies in the chart domain of `V` at `z`. -/
theorem mem_chartSectionDomain_chart_pointMap (V : Opens (TopCat.of (ComplexPoint Y)))
    (z' : ComplexPoint X) (z : ComplexPoint Y) {y' : Fin d → ℂ}
    (hy' : y' ∈ chartSectionDomain X d (op ((Opens.map (Cup.pointMap g)).obj V)) z')
    (hz : Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y') ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :
    extChartAt 𝓘(ℂ, Fin e → ℂ) z (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y')) ∈
      chartSectionDomain Y e (op V) z := by
  refine ⟨(extChartAt 𝓘(ℂ, Fin e → ℂ) z).map_source hz, ?_⟩
  change (extChartAt 𝓘(ℂ, Fin e → ℂ) z).symm (extChartAt 𝓘(ℂ, Fin e → ℂ) z
    (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y'))) ∈ (V : Set (ComplexPoint Y))
  rw [(extChartAt 𝓘(ℂ, Fin e → ℂ) z).left_inv hz]
  exact hy'.2

/-- **H2b, the chain rule for functions.** The coordinate derivative of `f ∘ g` at `y'` in the
chart at `z'` is that of `f` at `F y'` in the chart at `z`, composed with `fderiv ℂ F y'`,
where `F = e_z ∘ Point.map g ∘ e'⁻¹`. -/
theorem chartSectionDifferential_holomorphicFunctionPullback
    (V : Opens (TopCat.of (ComplexPoint Y)))
    (z' : ComplexPoint X) (z : ComplexPoint Y) (f : OpenHolomorphicFunctions Y e (op V))
    {y' : Fin d → ℂ}
    (hy' : y' ∈ chartSectionDomain X d (op ((Opens.map (Cup.pointMap g)).obj V)) z')
    (hz : Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y') ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :
    chartSectionDifferential X d (op ((Opens.map (Cup.pointMap g)).obj V)) z'
        (holomorphicFunctionPullback g V f) y' =
      (chartSectionDifferential Y e (op V) z f (extChartAt 𝓘(ℂ, Fin e → ℂ) z
          (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y')))).comp
        (fderiv ℂ (extChartAt 𝓘(ℂ, Fin e → ℂ) z ∘ Point.map g ∘
          (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm) y') := by
  have hF := differentiableAt_chart_pointMap g z' z hy'.1 hz
  have hFy := mem_chartSectionDomain_chart_pointMap g V z' z hy' hz
  have hf : DifferentiableAt ℂ (chartSection Y e (op V) z f) (extChartAt 𝓘(ℂ, Fin e → ℂ) z
      (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y'))) :=
    ((chartSection_contDiffWithinAt Y e (op V) z f hFy).contDiffAt
      ((isOpen_chartSectionDomain Y e (op V) z).mem_nhds hFy)).differentiableAt (by simp)
  have heq : Filter.EventuallyEq (nhds y')
      (chartSection X d (op ((Opens.map (Cup.pointMap g)).obj V)) z'
        (holomorphicFunctionPullback g V f))
      (chartSection Y e (op V) z f ∘ (extChartAt 𝓘(ℂ, Fin e → ℂ) z ∘ Point.map g ∘
          (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm)) := by
    filter_upwards [(isOpen_chart_pointMap_preimage g z' z).mem_nhds ⟨hy'.1, hz⟩] with w hw
    exact chartSection_holomorphicFunctionPullback g V z' z f hw.2
  rw [chartSectionDifferential, chartSectionDifferential,
    fderivWithin_of_isOpen (isOpen_chartSectionDomain _ _ _ z') hy',
    fderivWithin_of_isOpen (isOpen_chartSectionDomain Y e (op V) z) hFy, heq.fderiv_eq]
  exact fderiv_comp y' hf hF

/-- **H2, the chain rule for forms.** The chart evaluation at `y'` (chart at `z'`) of the pullback
of a Kähler `p`-form `θ` along `g` is the chart evaluation of `θ` at `F y'` (chart at `z`),
precomposed in every slot with `fderiv ℂ F y'`, where `F = e_z ∘ Point.map g ∘ e'⁻¹`. No sign. -/
theorem chartEvaluation_map_holomorphicFunctionPullback (V : Opens (TopCat.of (ComplexPoint Y)))
    (p : ℕ) (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions Y e (op V)) p)
    (z' : ComplexPoint X) (z : ComplexPoint Y) {y' : Fin d → ℂ}
    (hy' : y' ∈ chartSectionDomain X d (op ((Opens.map (Cup.pointMap g)).obj V)) z')
    (hz : Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y') ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ) z).source) :
    chartEvaluation X d (op ((Opens.map (Cup.pointMap g)).obj V)) z' p
        (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p θ) y' =
      (chartEvaluation Y e (op V) z p θ
          (extChartAt 𝓘(ℂ, Fin e → ℂ) z
            (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y')))).compContinuousLinearMap
        (fderiv ℂ (extChartAt 𝓘(ℂ, Fin e → ℂ) z ∘ Point.map g ∘
          (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm) y') := by
  have hFy := mem_chartSectionDomain_chart_pointMap g V z' z hy' hz
  induction θ using Algebra.DeRham.mk_induction with
  | mk a₀ v =>
      rw [Algebra.DeRham.map_mk, chartEvaluation_mk X d _ z' p _ _ hy',
        chartEvaluation_mk Y e (op V) z p a₀ v hFy]
      simp only [chartGeneratorEvaluation]
      rw [chartSection_holomorphicFunctionPullback g V z' z a₀ hz]
      have hd :
          (fun j ↦ chartSectionDifferential X d (op ((Opens.map (Cup.pointMap g)).obj V)) z'
            (holomorphicFunctionPullback g V (v j)) y') =
          (fun j ↦ (chartSectionDifferential Y e (op V) z (v j) (extChartAt 𝓘(ℂ, Fin e → ℂ) z
              (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y')))).comp
            (fderiv ℂ (extChartAt 𝓘(ℂ, Fin e → ℂ) z ∘ Point.map g ∘
              (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm) y')) := by
        funext j
        exact chartSectionDifferential_holomorphicFunctionPullback g V z' z (v j) hy' hz
      rw [hd, ContinuousAlternatingMap.wedgeCovectors_compContinuousLinearMap,
        ContinuousAlternatingMap.smul_compContinuousLinearMap]
  | zero =>
      rw [map_zero, chartEvaluation_zero, chartEvaluation_zero]
      exact ContinuousAlternatingMap.ext fun v ↦ by
        simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  | add a b ha hb =>
      simp only [map_add, Pi.add_apply, ha, hb,
        ContinuousAlternatingMap.add_compContinuousLinearMap]
  | smul c a ha =>
      simp only [map_smul, Pi.smul_apply, ha,
        ContinuousAlternatingMap.smul_compContinuousLinearMap]

/-- **H2c, the descent.** Pullback along `g` carries forms whose chart evaluations vanish
everywhere in every chart of `Y` to forms with the same property on `X`. -/
theorem map_holomorphicFunctionPullback_mem_chartEvaluationKernel
    (V : Opens (TopCat.of (ComplexPoint Y))) (p : ℕ)
    {θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions Y e (op V)) p}
    (hθ : θ ∈ chartEvaluationKernel Y e (op V) p) :
    Algebra.DeRham.map ℂ (holomorphicFunctionPullback (d := d) g V) p θ ∈
      chartEvaluationKernel X d (op ((Opens.map (Cup.pointMap g)).obj V)) p := by
  refine (mem_chartEvaluationKernel_iff X d _ p _).2 fun z' y' hy' ↦ ?_
  have hz : Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y') ∈
      (extChartAt 𝓘(ℂ, Fin e → ℂ)
        (Point.map g ((extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y'))).source :=
    mem_extChartAt_source _
  rw [chartEvaluation_map_holomorphicFunctionPullback g V p θ z' _ hy' hz,
    (mem_chartEvaluationKernel_iff Y e (op V) p θ).1 hθ _ _
      (mem_chartSectionDomain_chart_pointMap g V z' _ hy' hz)]
  exact ContinuousAlternatingMap.ext fun v ↦ by
    simp [ContinuousAlternatingMap.compContinuousLinearMap_apply]

/-! ### The identity case -/

/-- Along `𝟙 X`, the chart reading `e_z ∘ Point.map (𝟙 X) ∘ e'⁻¹` is upstream's
`fixedChartTransition X d z z'`, by `rfl`. -/
theorem chart_pointMap_id (z z' : ComplexPoint X) :
    (extChartAt 𝓘(ℂ, Fin d → ℂ) z ∘ Point.map (𝟙 X) ∘ (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm) =
      fixedChartTransition X d z z' := rfl

/-- Along `𝟙 X`, the chart expression of the pulled-back function is the chart expression of the
function. -/
theorem chartSection_holomorphicFunctionPullback_id (V : Opens (TopCat.of (ComplexPoint X)))
    (z' : ComplexPoint X) (f : OpenHolomorphicFunctions X d (op V)) :
    chartSection X d (op ((Opens.map (Cup.pointMap (𝟙 X))).obj V)) z'
        (holomorphicFunctionPullback (𝟙 X) V f) = chartSection X d (op V) z' f := by
  funext w
  simp only [chartSection, Function.comp_apply]
  rw [extendedSection_holomorphicFunctionPullback, Point.map_id]

/-- Along `𝟙 X`, the coordinate derivative of the pulled-back function is that of the
function. -/
theorem chartSectionDifferential_holomorphicFunctionPullback_id
    (V : Opens (TopCat.of (ComplexPoint X))) (z' : ComplexPoint X)
    (f : OpenHolomorphicFunctions X d (op V)) (y : Fin d → ℂ) :
    chartSectionDifferential X d (op ((Opens.map (Cup.pointMap (𝟙 X))).obj V)) z'
        (holomorphicFunctionPullback (𝟙 X) V f) y = chartSectionDifferential X d (op V) z' f y := by
  simp only [chartSectionDifferential]
  rw [chartSection_holomorphicFunctionPullback_id]
  rfl

/-- Along `𝟙 X`, the chart evaluation of the pulled-back form is the chart evaluation of the
form. This is the chart-level identity law on Kähler forms. At the quotient level, H3
(`holomorphic-form-pullback-presheaf`) states the identity law in restriction form
(`holomorphicFormPullback_eq_restriction`): the equation `Algebra.DeRham.map ℂ
(holomorphicFunctionPullback (𝟙 X) V) p θ = θ` sets a form over the preimage of `V` along `𝟙 X`
against one over `V` and times out in elaboration, so do not retry the `Algebra.DeRham.map_id`
rewrite. -/
theorem chartEvaluation_map_holomorphicFunctionPullback_id_left
    (V : Opens (TopCat.of (ComplexPoint X))) (z' : ComplexPoint X) (p : ℕ)
    (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op V)) p)
    {y : Fin d → ℂ} (hy : y ∈ chartSectionDomain X d (op V) z') :
    chartEvaluation X d (op ((Opens.map (Cup.pointMap (𝟙 X))).obj V)) z' p
        (Algebra.DeRham.map ℂ (holomorphicFunctionPullback (𝟙 X) V) p θ) y =
      chartEvaluation X d (op V) z' p θ y := by
  induction θ using Algebra.DeRham.mk_induction with
  | mk a₀ v =>
      have hy' : y ∈ chartSectionDomain X d (op ((Opens.map (Cup.pointMap (𝟙 X))).obj V)) z' :=
        hy
      rw [Algebra.DeRham.map_mk, chartEvaluation_mk X d _ z' p _ _ hy',
        chartEvaluation_mk X d (op V) z' p a₀ v hy]
      simp only [chartGeneratorEvaluation]
      rw [chartSection_holomorphicFunctionPullback_id]
      have hd :
          (fun j ↦ chartSectionDifferential X d (op ((Opens.map (Cup.pointMap (𝟙 X))).obj V)) z'
            (holomorphicFunctionPullback (𝟙 X) V (v j)) y) =
          (fun j ↦ chartSectionDifferential X d (op V) z' (v j) y) :=
        funext fun j ↦ chartSectionDifferential_holomorphicFunctionPullback_id V z' (v j) y
      rw [hd]
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  | smul c a ha => simp only [map_smul, Pi.smul_apply, ha]

/-- **Test at `g = 𝟙 X`.** The chain rule specialized to the identity is upstream's
`chartEvaluation_fixedChartTransition`, with the same direction and the same precomposition:
this derives upstream's statement from `chartEvaluation_map_holomorphicFunctionPullback`. -/
theorem chartEvaluation_map_holomorphicFunctionPullback_id
    (V : Opens (TopCat.of (ComplexPoint X))) (z z' : ComplexPoint X) (p : ℕ)
    (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op V)) p)
    {y : Fin d → ℂ} (hy : y ∈ chartSectionDomain X d (op V) z')
    (hyz : (extChartAt 𝓘(ℂ, Fin d → ℂ) z').symm y ∈ (extChartAt 𝓘(ℂ, Fin d → ℂ) z).source) :
    chartEvaluation X d (op V) z' p θ y =
      (chartEvaluation X d (op V) z p θ
        (fixedChartTransition X d z z' y)).compContinuousLinearMap
          (fderiv ℂ (fixedChartTransition X d z z') y) := by
  have h := chartEvaluation_map_holomorphicFunctionPullback (𝟙 X) V p θ z' z hy hyz
  rw [chartEvaluation_map_holomorphicFunctionPullback_id_left V z' p θ hy] at h
  exact h

end HodgeLadder
