# Red team: `holomorphic-adapted-chart`

Verdict: **pass with changes** (three documentation changes, listed at the end; no change to any Lean statement or proof).

Candidate: commit `5bab0eb` on `track/holomorphic-adapted-chart`, modules `HodgeLadder.Normalization.AdaptedChart` and `HodgeLadder.Tests.AdaptedChartP1p1`, upstream pin `2ead713` (unchanged since the parent `bc7ff0f` and equal to the pin on `main`). Consumer checked against `TiedChartPair` at `origin/track/fibre-class-pullback-charts` (`eb89844`). Proportionate pass, 2026-11-28.

## Findings

1. **Literature statement.** [`GriffithsHarris1978`, Ch. 0 §2, "Analytic varieties"; page unverified]: a point p of an analytic variety V in a complex manifold M is a smooth point when V is a complex submanifold near p, equivalently when there are holomorphic coordinates z₁, …, z_n on a neighbourhood of p in M with V = {z_{k+1} = … = z_n = 0} there. Field by field against `exists_holomorphicAdaptedChart`:

   | Literature | Lean |
   |---|---|
   | M, a complex manifold of dimension n | `ComplexPoint X` with upstream's charted space `localChart X (dim X.left)` and Mathlib's `IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim X.left) → ℂ) ω` |
   | V, codimension n − k | `cycleComponentAnalyticClosedSupport X x`, codimension `p` from `hx : Order.coheight x = p` |
   | p a smooth point | `hyZ` and `hyU : y ∈ cycleComponentSmoothSupportAmbientOpen X x`, the complement of the complex points of the scheme-theoretic singular locus of the reduced closure |
   | holomorphic coordinates (z₁, …, z_n) | `e : X(ℂ) ⇀ ℂ^{d−p} × ℂ^p` with `e` then a `ℂ`-linear `L` in the ω-maximal atlas (row "Holomorphic adapted chart") |
   | V = {normal coordinates = 0} near p | `∀ z ∈ e.source, z ∈ Z ↔ (e z).2 = 0`, the full iff on the whole source; tangent block first, normal block second |
   | near p | `y ∈ e.source` |

   The Lean statement is the literature statement restricted to the algebraic smooth locus. Over ℂ the algebraic and analytic smooth loci of a reduced variety agree; the ladder needs only the algebraic one, since FC1 (`eq_supportedInjectiveClass_of_charts`) quantifies over the same `cycleComponentSmoothSupportAmbientOpen`. Truncated subtraction `dim X.left - p` is honest: `hx` and upstream's `SmoothOfRelativeDimension.coheight_le_complex` give p ≤ dim X.

2. **Fit with `TiedChartPair` (attack 1).** Elaborated in scratch against a verbatim copy of `TiedChartPair` from `eb89844`. Its X block is `∃ m e, (∃ L : (ℂ^m × ℂ^p) ≃L[ℂ] (Fin d → ℂ), e.trans L.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω _) ∧ (∀ z ∈ e.source, z ∈ Z ↔ (e z).2 = 0)` plus `y ∈ e.source` on the X′ side. Both of these compile with no cast:
   - with `d := dim X.left`: `obtain ⟨e, L, he, hS, hy⟩ := exists_holomorphicAdaptedChart X x hx y hyZ hyU; exact ⟨_, e, ⟨L, he⟩, hS, hy⟩`;
   - with an arbitrary `d` and `[SmoothOfRelativeDimension d X.hom]` (the binder of `TiedChartPair`'s consumers): the same two lines after `obtain rfl := SmoothOfRelativeDimension.dim_eq (f := X.hom) d`, the device `Charts.lean` already uses in `transport_supportedClass_eq_chartNormalProjectionCoclass_source_of_dim`.

   Block order (tangent `Fin m → ℂ` first, normal `Fin p → ℂ` second), the `L.toHomeomorph.toOpenPartialHomeomorph` spelling, the model `𝓘(ℂ, Fin d → ℂ)` and the smoothness `ω` agree token for token, and `m = dim X.left - p` is supplied to `TiedChartPair`'s existential `m` by unification. `smooth-tied-charts` still has to put g(y) in Z ∩ U (its sub-part (b)); that burden is the consumer's and is stated in its ledger note.

3. **Honesty of the atlas condition (attack 2).** The conclusion is full membership `e.trans L ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X)`, kernel-checked. The proof is complete and is no pointwise surrogate: `biAnalyticRestrict_trans_mem_contDiffGroupoid` proves `AnalyticOnNhd` of `L ∘ A` on the whole source and of `A.symm ∘ L.symm` on the whole target of the bi-analytic restriction (from upstream's `biAnalyticRestrict_mem_source_iff`, which gives analyticity of A and A⁻¹ at every source point), then `contDiffOn_of_completeSpace`; `trans_mem_maximalAtlas` with upstream's chart `localChart`, `restr_mem_maximalAtlas` on the open standard source, `mem_maximalAtlas_of_eqOnSource` against upstream's definition `closedImmersionHolomorphicFlatteningChart := ((localChart …).trans A.biAnalyticRestrict).restrOpen S _` (value equality by `rfl`), and `lift_mem_maximalAtlas_smoothSupportAmbient` (`HodgeLadder/Normalization/ChartStep.lean`) to pass from `(X ∖ Z_sing)(ℂ)` to `X(ℂ)`. The proof inside `germ_smoothSupportSection_eq` (`Germ.lean` lines 448 to 462) uses `AnalyticAt` at the single point `l (ιT y')`; the new proof does not. The iff `hS` holds on all of `e.source`: every source point is `ιT q` with q in the flattening chart's source, and upstream's `closedImmersionHolomorphicFlatteningChart_mem_range_iff` with `cycleComponentSmoothClosedLiftAmbientMap_support` gives both directions.

4. **Instances.** The corollary `exists_transport_supportedClass_eq_chartNormalProjectionCoclass` feeds the rung's `he` straight into `transport_supportedClass_eq_chartNormalProjectionCoclass` (`cycle-class-germ`), so the `ChartedSpace` instance behind the rung's maximal atlas is the one `cycle-class-germ` uses; the compiled corollary certifies it.

5. **Vacuity and trivial proofs (attacks 2, 3).** Hypotheses are satisfiable in every codimension, at every x. Scratch, compiled: for arbitrary `x`, `exists_mem_support_inter_smoothSupportAmbientOpen` gives y ∈ Z ∩ U, `hx` at `p := (Order.coheight x).toNat` follows from `coheight_le_complex` and `ENat.natCast_toNat`, and `exists_holomorphicAdaptedChart` returns a chart with `y ∈ e.source`. `cycleComponentSmoothLocusOver_nonempty` lives in upstream's `Other` library (`Other/AlgebraicGeometry/Cycle/Component/CoclassNonzero.lean`), kernel-checked with the three standard axioms, so the non-vacuity rests on a theorem and on no assumption. Trivial proofs tried and failed: `exact?` on the statement with the atlas condition dropped (no closing term); an empty-source chart (excluded by `y ∈ e.source`); `chartAt` followed by `L.symm` (fails `hS` unless Z is a coordinate subspace of upstream's étale chart, which nothing provides). No hypothesis is unused: `hx` casts the normal dimension through `cycleComponentSmoothClosedLift_codimension`, `hyU` picks the preimage point y′, `hyZ` puts y′ in the closed lift. The test instantiates the rung at p = 1, d = 2 on `p1p1FibreFst` (coheight 1 by `coheight_p1p1FibreFst`), which neither `adaptedChart_closedPoint` (p = dim X) nor `adaptedChart_genericPoint` (p = 0) covers, at every fibre point and at the corner (∞, ∞).

6. **Non-vacuity corollary for `cycle-class-germ` (attack 3).** Genuine: its hypotheses are those of the rung (finding 5), and its conclusion is the identity of `cycle-class-germ` near y, exact, with `chartNormalProjectionCoclass` on the right. The fibre class is nonzero: `[{∞} × ℙ¹] ∪ [ℙ¹ × {∞}] ≠ 0` (rung `p1p1-point-class-nonzero`, checked) forces `[{∞} × ℙ¹] ≠ 0`, and the named lemma `p1p1FibreFst_class_ne_zero` is planned in `fibre-class-pullback-p1p1` (open), so in the fibre instance a sign error would change a nonzero class: a codimension-one sign test. Smallest test lemma that would fail if the rung's chart were degenerate (7b): for p ≥ 1, `∃ z ∈ e.source, z ∉ Z` (e.target is open and contains `e y`, so it meets {(e ·).2 ≠ 0}). It does not exist; it would follow in about 15 lines from `e.open_target`. Soundness does not need it, since a chart of the maximal atlas with a nonempty source cannot have a constant normal coordinate on an open set; the test would make that explicit in Lean. Optional.

7. **Duplication with `Germ.lean` (attack 4).** Acceptable. `Germ.lean` has 20 downstream modules at layer 1, below the frozen-hub threshold of 85 (`python3 tools/pinwalk.py --hubs --top 400`), so it is not frozen; the module docstring of `AdaptedChart.lean` calls it "a frozen hub", which is wrong (required change 1). Scratch: the first three declarations (`biAnalyticRestrict_trans_mem_contDiffGroupoid`, `exists_adaptedChart_of_smoothLocus`, `exists_holomorphicAdaptedChart`) compile with `import HodgeLadder.Normalization.ChartStep` alone, standard axioms, so a split is cheap: those three in a leaf below `Germ`, `Germ.lean`'s block at lines 350 to 462 replaced by a call, and the corollary left in `AdaptedChart`. The gain is one copy of roughly 100 lines; both copies depend on the same upstream names, so a pin bump breaks them together and neither can drift in truth alone. A refactor rung is not worth posting now; reconsider at the next pin bump that touches `closedImmersionHolomorphicFlatteningChart`.

8. **Conventions (item 6).** No sign or normalization enters the rung: it is an existence statement of charts, and span-type insensitivity is not needed because there is no class. The conventions it rests on are those of row "Holomorphic adapted chart": holomorphy as atlas membership after some ℂ-linear L, normal block second, X(ℂ)'s complex structure from `localChart`. The row asserted from reading source that upstream's flattening charts are holomorphic for the `localChart` structure; `exists_adaptedChart_of_smoothLocus` now checks it. The corollary inherits `cycle-class-germ`'s (−1)^p sensitivity to a conjugate normal coordinate, which `he` excludes. Required change 2 records both in the row.

9. **Equality first (item 7).** The rung is an existence statement and no inclusion; it is a step toward the equality `pullbackCoh g [Z] = [g⁻¹ Z]` (rung `fibre-class-pullback`, open, through `smooth-tied-charts`, open). The corollary is an identity and is exact, since it is `cycle-class-germ`'s identity, with no scalar.

10. **Checker and axioms (item 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`; all ten ledger declarations print `[Classical.choice, Quot.sound, propext]` and are the declarations the ledger names, in the modules it names. Kernel time: `AdaptedChart.lean` 14 s wall, type checking 7.0 s, concentrated in the corollary (the chart declarations alone type-check in under 1 s in the scratch split); the test 8 s wall, 3.5 s type checking. Acceptable.

11. **Ledger, gaps, pin (items 5, 8).** The added `depends_on` entry `p1p1-fibres-transversal` is right: the test uses `p1p1FibreFst`, `coheight_p1p1FibreFst`, `smooth_cycleComponentι_p1p1FibreFst`, `p1p1CornerPoint`, `p1p1Corner_support_eq_singleton`, `p1p1Corner_support_eq_inter`, all owned by that rung. The gaps row layer 2 matches `pinwalk.py`. The ledger drift list omits names the proof unfolds or calls (required change 3). Pin drift: none, the rung was checked at the current pin `2ead713`. The title still reads `ℂ^m × ℂ^p` where the Lean has `ℂ^{d−p} × ℂ^p`; harmless (m = d − p), optional to edit. Merging into current `main` conflicts in `HodgeLadder.lean` only (both sides append imports at the end; keep both); the ledger, roadmap and gaps auto-merge.

## Required changes

1. `HodgeLadder/Normalization/AdaptedChart.lean`, module docstring: replace
   "`germ_smoothSupportSection_eq` (`HodgeLadder/Normalization/Germ.lean`, a frozen hub), where only"
   with
   "`germ_smoothSupportSection_eq` (`HodgeLadder/Normalization/Germ.lean`, not edited: 20 downstream modules, below the frozen-hub share), where only".

2. `docs/conventions.md`, row "Holomorphic adapted chart": in column "Results whose truth depends on it", append
   "; `holomorphic-adapted-chart` (an existence statement, no sign; its corollary `exists_transport_supportedClass_eq_chartNormalProjectionCoclass` carries the (−1)^p sensitivity above through `he`)"
   and in column "Status", append
   "; holomorphy of upstream's flattening chart for the `localChart` structure checked 2026-11-28 (`exists_adaptedChart_of_smoothLocus`, full ω-maximal atlas membership; `docs/sketches/holomorphic-adapted-chart.redteam.md`)".

3. `ledger/ladder.json`, rung `holomorphic-adapted-chart`, note: replace the final sentence's list with
   "Drift list: closedImmersionHolomorphicFlatteningChart (unfolded by rfl), closedImmersionStandardFlatteningChart, closedImmersionNormalCoordinateChange, OpenPartialHomeomorph.biAnalyticRestrict, biAnalyticRestrict_mem_source_iff, biAnalyticRestrict_symm_apply, closedImmersionHolomorphicFlatteningChart_mem_range_iff, closedImmersionHolomorphicFlatteningChart_mem_source, cycleComponentSmoothClosedLiftAmbientMap_support, cycleComponentSmoothClosedLiftAmbientMap_imageOpen, cycleComponentSmoothClosedLiftAmbientMap_isOpenEmbedding, cycleComponentSmoothLocusOver_hom_smoothOfRelativeDimension, cycleComponentSmoothClosedLift_codimension, cycleComponentSmoothLocusOver_nonempty (upstream Other)."

Optional: retitle the rung with `ℂ^{d−p} × ℂ^p`; add the degeneracy test of finding 6.

## What was tried

| Attempt | Result |
|---|---|
| X block of `TiedChartPair` from the rung, `d := dim X.left` | compiles, no cast |
| same, arbitrary `d` with `SmoothOfRelativeDimension d X.hom` | compiles after `obtain rfl := SmoothOfRelativeDimension.dim_eq` |
| hypotheses at every x, every codimension | compiles (`exists_mem_support_inter_smoothSupportAmbientOpen`, `coheight_le_complex`) |
| full chain to a chart in the atlas at some y ∈ Z, arbitrary x | compiles |
| `exact?` on the statement without the atlas condition | fails |
| the three chart declarations importing `ChartStep` only | compile, standard axioms |
| `#print axioms` via `tools/check.py --no-build` | standard three on all ten |
| profiler on both modules | 7.0 s and 3.5 s type checking |
