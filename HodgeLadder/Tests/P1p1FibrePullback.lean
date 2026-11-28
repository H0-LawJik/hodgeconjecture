module

public import HodgeLadder.Fibre.Charts
public import HodgeLadder.Tests.P1p1FstPullback
public import HodgeLadder.Tests.P1p1PointClassNonzero
public import HodgeLadder.Tests.ProjectiveLineTest
public import HodgeLadder.Tests.ChartCohomology

/-!
# The fibre classes of ℙ¹ × ℙ¹ are the pullbacks of `[∞]`

Rung `fibre-class-pullback-p1p1` (sketch `docs/sketches/fibre-class-pullback.md`, FC3 and FC4;
red team `docs/sketches/fibre-class-pullback.redteam.md`). On `ℙ¹ × ℙ¹`,

* `pr₁^*[∞] = [{∞} × ℙ¹]` and `pr₂^*[∞] = [ℙ¹ × {∞}]` in `H²(ℙ¹ × ℙ¹; ℚ)`, exact, sign `+`;
* both classes are nonzero.

Proof. Both identities are `HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_charts`
at ambient dimensions `d = 1` (ℙ¹) and `d' = 2` (ℙ¹ × ℙ¹), codimension `p = 1`. On ℙ¹ the
chart is `lineAdaptedChart` around `∞`. On ℙ¹ × ℙ¹ the chart at a point `y` of `{∞} × ℙ¹` is the
product chart `p1p1StdChart 0 j` (with `j` chosen so that `pr₂ y` lies in the `j`-th standard chart
of ℙ¹, `exists_mem_projectiveChart_source`) followed by `fstSplit`, which puts the coordinate of
the first factor in the normal block; at a point of `ℙ¹ × {∞}` it is `p1p1StdChart i 0` followed
by `sndSplit`, which puts the coordinate of the second factor there. In both cases the normal
coordinate of the product chart is the coordinate of `lineChart` at the projection, so the two
charts are tied (`HodgeLadder.Fibre.TiedChartPair`) with no conjugation and no scalar.

Non-vacuity. `[{∞} × ℙ¹] ∪ [ℙ¹ × {∞}] ≠ 0` (`p1p1Fibres_cup_ne_zero`), and the cup product is
additive in each factor (`HodgeLadder.Cup.add_cup`, `HodgeLadder.Cup.cup_add`), so cup with `0`
is `0` and neither class vanishes. The identities therefore equate nonzero classes of a
ℚ-vector space; a sign `−1` would give `a = −a`, hence `a = 0`. The identities also compare equal
codimensions on ambient spaces of dimensions 1 and 2, so an ambient-dimension-dependent sign
would break them (row "Tied chart pair" of `docs/conventions.md`).

## Main definitions

* `HodgeLadder.Tests.fstChartAt`, `HodgeLadder.Tests.sndChartAt`: the product charts of
  ℙ¹ × ℙ¹ adapted to `{∞} × ℙ¹` and to `ℙ¹ × {∞}`.
* `HodgeLadder.Tests.sndSplit`: the splitting `(v₀, v₁) ↦ ((v₀), (v₁))` of `ℂ²`.

## Main results

* `HodgeLadder.Tests.tiedChartPair_prodFst`, `HodgeLadder.Tests.tiedChartPair_prodSnd`
* `HodgeLadder.Tests.pullbackCoh_prodFst_infty`: `pr₁^*[∞] = [{∞} × ℙ¹]`.
* `HodgeLadder.Tests.pullbackCoh_prodSnd_infty`: `pr₂^*[∞] = [ℙ¹ × {∞}]`.
* `HodgeLadder.Tests.p1p1FibreFst_class_ne_zero`, `HodgeLadder.Tests.p1p1FibreSnd_class_ne_zero`
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint
  AlgebraicTopology.Singular HodgeLadder.Cup HodgeLadder.Supported HodgeLadder.LocalClassPullback
open scoped Manifold ContDiff

namespace HodgeLadder.Tests

section Fst

/-- The product chart `x₀ ≠ 0` by `xⱼ ≠ 0` of ℙ¹ × ℙ¹ followed by `fstSplit`: the coordinate of
the first factor is the normal block. -/
def fstChartAt (j : Fin 2) :
    OpenPartialHomeomorph (ComplexPoint p1p1) ((Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
  (p1p1StdChart 0 j).trans fstSplit.toHomeomorph.toOpenPartialHomeomorph

/-- The source of `fstChartAt j` is that of the product chart. -/
theorem fstChartAt_source (j : Fin 2) : (fstChartAt j).source = (p1p1StdChart 0 j).source := by
  simp [fstChartAt]

/-- The normal coordinate of `fstChartAt j` is `lineChart` at the first projection. -/
theorem fstChartAt_apply_snd (j : Fin 2) (z : ComplexPoint p1p1) :
    (fstChartAt j z).2 = lineChart (Point.map prod.fst z) := by
  funext i
  fin_cases i
  exact p1p1StdChart_apply_zero 0 j z

/-- `fstChartAt j` followed by the inverse splitting is in the ω-maximal atlas of ℙ¹ × ℙ¹. -/
theorem fstChartAt_holomorphic (j : Fin 2) :
    (fstChartAt j).trans fstSplit.symm.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin 2 → ℂ) ω (ComplexPoint p1p1) := by
  apply StructureGroupoid.mem_maximalAtlas_of_eqOnSource (e := p1p1StdChart 0 j)
  · constructor
    · simp [fstChartAt]
    · intro z _
      simp [fstChartAt]
  · exact HodgeLadder.ComplexPointProd.prodChart_mem_maximalAtlas
      (HodgeLadder.Normalization.projectiveChart_mem_maximalAtlas 1 0)
      (HodgeLadder.Normalization.projectiveChart_mem_maximalAtlas 1 j)

/-- `fstChartAt j` is adapted to `{∞} × ℙ¹`: on its source, a point lies in the fibre exactly when
its normal coordinate vanishes. -/
theorem fstChartAt_adapted (j : Fin 2) : ∀ z ∈ (fstChartAt j).source,
    z ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)) ↔
      (fstChartAt j z).2 = 0 := by
  intro z hz
  rw [fstChartAt_source, mem_p1p1StdChart_source_iff] at hz
  rw [SetLike.mem_coe, mem_p1p1FibreFst_support_iff_fst, fstChartAt_apply_snd,
    underlying_eq_infty_iff _ hz.1]
  exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => congrFun h 0⟩

/-- At every point `y` of `{∞} × ℙ¹`, `lineAdaptedChart` on ℙ¹ and `fstChartAt j` on ℙ¹ × ℙ¹
form a tied chart pair for `pr₁`: `(lineAdaptedChart (pr₁ z)).2 = (fstChartAt j z).2`. -/
theorem tiedChartPair_prodFst (y : ComplexPoint p1p1)
    (hy : y ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1))) :
    HodgeLadder.Fibre.TiedChartPair (prod.fst : p1p1 ⟶ projectiveLine) 1 2 1
      (cycleComponentAnalyticClosedSupport projectiveLine infty)
      (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) y := by
  obtain ⟨j, hj⟩ := exists_mem_projectiveChart_source 1 (Point.map prod.snd y)
  have h1 : Point.map prod.fst y ∈ lineChart.source := by
    rw [SetLike.mem_coe, mem_p1p1FibreFst_support_iff_fst] at hy
    rw [eq_inftyPoint_of_underlying _ hy]; exact inftyPoint_mem_source
  refine ⟨0, 1, lineAdaptedChart, fstChartAt j, ⟨_, lineAdaptedChart_holomorphic⟩,
    ⟨_, fstChartAt_holomorphic j⟩, lineAdaptedChart_adapted, fstChartAt_adapted j, ?_, ?_, ?_⟩
  · rw [fstChartAt_source, mem_p1p1StdChart_source_iff]; exact ⟨h1, hj⟩
  · intro z hz
    rw [fstChartAt_source, mem_p1p1StdChart_source_iff] at hz
    rw [lineAdaptedChart_source]; exact hz.1
  · intro z _
    exact (fstChartAt_apply_snd j z).symm

/-- **`pr₁^*[∞] = [{∞} × ℙ¹]`** in `H²(ℙ¹ × ℙ¹; ℚ)`, exact, sign `+`. -/
theorem pullbackCoh_prodFst_infty :
    pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst :=
  HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_charts (d := 1) (d' := 2)
    _ _ _ _ _ (fun z h => (map_fst_mem_infty_support_iff z).mp h)
    (fun y hy _ => tiedChartPair_prodFst y hy)

end Fst

section Snd

/-- The splitting `(v₀, v₁) ↦ ((v₀), (v₁))` of `ℂ²`: the second coordinate is the normal block. -/
def sndSplit : (Fin 2 → ℂ) ≃L[ℂ] ((Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (fun _ => v 0, fun _ => v 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => ![p.1 0, p.2 0]
      left_inv := fun v => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => Prod.ext (funext fun i => by fin_cases i; rfl)
        (funext fun i => by fin_cases i; rfl) }

/-- The product chart `xᵢ ≠ 0` by `x₀ ≠ 0` of ℙ¹ × ℙ¹ followed by `sndSplit`: the coordinate of
the second factor is the normal block. -/
def sndChartAt (i : Fin 2) :
    OpenPartialHomeomorph (ComplexPoint p1p1) ((Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
  (p1p1StdChart i 0).trans sndSplit.toHomeomorph.toOpenPartialHomeomorph

/-- The source of `sndChartAt i` is that of the product chart. -/
theorem sndChartAt_source (i : Fin 2) : (sndChartAt i).source = (p1p1StdChart i 0).source := by
  simp [sndChartAt]

/-- The normal coordinate of `sndChartAt i` is `lineChart` at the second projection. -/
theorem sndChartAt_apply_snd (i : Fin 2) (z : ComplexPoint p1p1) :
    (sndChartAt i z).2 = lineChart (Point.map prod.snd z) := by
  funext k
  fin_cases k
  exact p1p1StdChart_apply_one i 0 z

/-- `sndChartAt i` followed by the inverse splitting is in the ω-maximal atlas of ℙ¹ × ℙ¹. -/
theorem sndChartAt_holomorphic (i : Fin 2) :
    (sndChartAt i).trans sndSplit.symm.toHomeomorph.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin 2 → ℂ) ω (ComplexPoint p1p1) := by
  apply StructureGroupoid.mem_maximalAtlas_of_eqOnSource (e := p1p1StdChart i 0)
  · constructor
    · simp [sndChartAt]
    · intro z _
      simp [sndChartAt]
  · exact HodgeLadder.ComplexPointProd.prodChart_mem_maximalAtlas
      (HodgeLadder.Normalization.projectiveChart_mem_maximalAtlas 1 i)
      (HodgeLadder.Normalization.projectiveChart_mem_maximalAtlas 1 0)

/-- `sndChartAt i` is adapted to `ℙ¹ × {∞}`: on its source, a point lies in the fibre exactly when
its normal coordinate vanishes. -/
theorem sndChartAt_adapted (i : Fin 2) : ∀ z ∈ (sndChartAt i).source,
    z ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreSnd : Set (ComplexPoint p1p1)) ↔
      (sndChartAt i z).2 = 0 := by
  intro z hz
  rw [sndChartAt_source, mem_p1p1StdChart_source_iff] at hz
  rw [SetLike.mem_coe, mem_p1p1FibreSnd_support_iff_snd, sndChartAt_apply_snd,
    underlying_eq_infty_iff _ hz.2]
  exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => congrFun h 0⟩

/-- At every point `y` of `ℙ¹ × {∞}`, `lineAdaptedChart` on ℙ¹ and `sndChartAt i` on ℙ¹ × ℙ¹
form a tied chart pair for `pr₂`: `(lineAdaptedChart (pr₂ z)).2 = (sndChartAt i z).2`. -/
theorem tiedChartPair_prodSnd (y : ComplexPoint p1p1)
    (hy : y ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreSnd : Set (ComplexPoint p1p1))) :
    HodgeLadder.Fibre.TiedChartPair (prod.snd : p1p1 ⟶ projectiveLine) 1 2 1
      (cycleComponentAnalyticClosedSupport projectiveLine infty)
      (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreSnd) y := by
  obtain ⟨i, hi⟩ := exists_mem_projectiveChart_source 1 (Point.map prod.fst y)
  have h1 : Point.map prod.snd y ∈ lineChart.source := by
    rw [SetLike.mem_coe, mem_p1p1FibreSnd_support_iff_snd] at hy
    rw [eq_inftyPoint_of_underlying _ hy]; exact inftyPoint_mem_source
  refine ⟨0, 1, lineAdaptedChart, sndChartAt i, ⟨_, lineAdaptedChart_holomorphic⟩,
    ⟨_, sndChartAt_holomorphic i⟩, lineAdaptedChart_adapted, sndChartAt_adapted i, ?_, ?_, ?_⟩
  · rw [sndChartAt_source, mem_p1p1StdChart_source_iff]; exact ⟨hi, h1⟩
  · intro z hz
    rw [sndChartAt_source, mem_p1p1StdChart_source_iff] at hz
    rw [lineAdaptedChart_source]; exact hz.2
  · intro z _
    exact (sndChartAt_apply_snd i z).symm

/-- **`pr₂^*[∞] = [ℙ¹ × {∞}]`** in `H²(ℙ¹ × ℙ¹; ℚ)`, exact, sign `+`. -/
theorem pullbackCoh_prodSnd_infty :
    pullbackCoh (prod.snd : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd :=
  HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_of_charts (d := 1) (d' := 2)
    _ _ _ _ _
    (fun z h => (mem_p1p1FibreSnd_support_iff_snd z).mpr ((mem_infty_support_iff _).mp h))
    (fun y hy _ => tiedChartPair_prodSnd y hy)

end Snd

section NonZero

/-- **`[{∞} × ℙ¹] ≠ 0`** in `H²(ℙ¹ × ℙ¹; ℚ)`: its cup product with `[ℙ¹ × {∞}]` is nonzero
(`p1p1Fibres_cup_ne_zero`), and cup with `0` is `0` (`add_cup` at `α = α' = 0`). -/
theorem p1p1FibreFst_class_ne_zero :
    cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst ≠ 0 := by
  intro h
  apply p1p1Fibres_cup_ne_zero
  rw [h]
  simpa using add_cup (p := 2 * 1) 0 0
    (cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd) (2 * (1 + 1))
    (by ring)

/-- **`[ℙ¹ × {∞}] ≠ 0`** in `H²(ℙ¹ × ℙ¹; ℚ)`: its cup product with `[{∞} × ℙ¹]` from the left is
nonzero (`p1p1Fibres_cup_ne_zero`), and cup with `0` is `0` (`cup_add` at `β = β' = 0`). -/
theorem p1p1FibreSnd_class_ne_zero :
    cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd ≠ 0 := by
  intro h
  apply p1p1Fibres_cup_ne_zero
  rw [h]
  simpa using cup_add (cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst)
    (q := 2 * 1) 0 0 (2 * (1 + 1)) (by ring)

end NonZero

end HodgeLadder.Tests
