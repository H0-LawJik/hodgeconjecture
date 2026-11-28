# Red team: `prod-fst-tied-charts` (ST4 of `smooth-tied-charts`, checked-rung pass)

Verdict: **pass with changes** (three required changes with exact text below; change 1 drops an unused binder, which strengthens the statement; nothing is weakened).

Candidate: commit `abbe4f8` on `track/prod-fst-tied-charts`, modules `HodgeLadder/Fibre/ProdCharts.lean` (135 lines) and `HodgeLadder/Tests/ProdChartsP1p1.lean` (53 lines), five ledger declarations. Upstream pin `2ead713`, unchanged since the `fibre-class-pullback-charts` and `prod-fst-smooth-locus` passes. Probes ran in a scratch directory under the worktree, since deleted. ST5 (`fibre-class-pullback-prod`) closes in scratch; its full text is at the end.

## Findings

1. **Literature statement (item 1).** The mathematics: for X smooth projective over ℂ, Z ⊆ X integral of codimension p, and a point y of X × Y over a smooth point of Z, an adapted chart φ = (s, t) of X near pr₁ y (Z = {t = 0}) times a chart ψ of Y near pr₂ y is a holomorphic chart of X × Y adapted to pr₁⁻¹ Z = Z × Y, with the same normal coordinate t ∘ pr₁. Product charts of analytic spaces [`Serre1956` §1 to §2; numbering unverified]. "Tied chart pair" is this repository's notion (row "Tied chart pair" of `docs/conventions.md`); there is no literature definition to quote. Field by field against `HodgeLadder.Fibre.TiedChartPair`:

   | Field of `TiedChartPair prod.fst d (d + e) p Z Z′ y` | Supplied by |
   |---|---|
   | m, e : X(ℂ) ⇀ ℂ^m × ℂ^p | m = d − p, e = φ from `exists_holomorphicAdaptedChart` at pr₁ y, after `SmoothOfRelativeDimension.dim_eq` substitutes d = dim X.left |
   | ∃ L, e ≫ L in the ω-maximal atlas of X(ℂ) (model ℂ^d) | the L of `exists_holomorphicAdaptedChart` |
   | m′, e′ : (X ⨯ Y)(ℂ) ⇀ ℂ^m′ × ℂ^p | m′ = d − p + e, e′ = P ≫ M⁻¹, P = `prodChart X Y (φ ≫ L) (localChart Y e (pr₂ y))`, M = `prodNormalReorder L` |
   | ∃ L′, e′ ≫ L′ in the ω-maximal atlas of (X ⨯ Y)(ℂ) (model ℂ^(d+e), instance `smoothOfRelativeDimension_prod`) | L′ = M; e′ ≫ M ≈ P by `mem_maximalAtlas_of_eqOnSource`, P in the atlas by `prodChart_mem_maximalAtlas` |
   | e adapted to Z = Z(ℂ) | from `exists_holomorphicAdaptedChart` |
   | e′ adapted to Z′ | `hZ′` (ST0 through `hpre`) and the tie |
   | y ∈ e′.source | `hsrc`: pr₁ y ∈ φ.source and pr₂ y ∈ ψ.source (`mem_localChart_source`) |
   | pr₁ maps e′.source into e.source | `hsrc`, first component |
   | (e (pr₁ z)).2 = (e′ z).2 on e′.source | `htie`, proved for every z of (X ⨯ Y)(ℂ) |

   The statement matches the ledger note and finding 8 of `docs/sketches/smooth-tied-charts.redteam.md`.

2. **Hypotheses satisfiable (item 2).** `HodgeLadder.Tests.tiedChartPair_prodFst_of_general` instantiates every hypothesis at X = Y = ℙ¹, x = ∞, x′ = `p1p1FibreFst`, d = e = p = 1, at every y of {∞} × ℙ¹, with `hpre` from `preimage_fst_closure_infty` and `hyU` from `mem_smoothSupportAmbientOpen_p1p1FibreFst`. Probe: `example (y) (hy) : HodgeLadder.Tests.tiedChartPair_prodFst y hy = HodgeLadder.Tests.tiedChartPair_prodFst_of_general y hy := rfl` elaborates, so the general theorem proves literally the Prop that the hand-built pair of `fibre-class-pullback-p1p1` proves (same instances, d + e = 1 + 1 against 2 by defeq).

3. **Trivial truth and unused hypotheses (item 3).** `TiedChartPair` asks for an adapted chart of X in the maximal atlas around pr₁ y; no ten-line proof exists without one, and upstream supplies adapted charts only off Z_sing, which is where `hy`, `hyU`, `hpre` (through ST3) and `hx` (through `exists_holomorphicAdaptedChart`) enter. Each of these four is used. Binder probes (copies of the theorem with one binder removed):
   - `[IsIntegral Y.left]` removed: elaborates with the same proof. `localChart Y e`, `prodChart_mem_maximalAtlas` and the instances on X ⨯ Y need `[SmoothOfRelativeDimension e Y.hom]`, `[Smooth Y.hom]`, `[IsProjective Y.hom]` and `[IsIntegral (X ⨯ Y).left]` only. Unused; drop it (change 1), as ST3 dropped both integrality binders.
   - `[IsIntegral X.left]` removed: fails at `cycleComponentAnalyticClosedSupport X x` in the conclusion and in `exists_holomorphicAdaptedChart`. Needed. It follows mathematically from `[IsIntegral (X ⨯ Y).left]` (pr₁ is surjective and X is reduced, being smooth), but no cheap Lean route exists at the pin; keep it.
   - `[Smooth Y.hom]` removed: fails (instance synthesis on X ⨯ Y). Needed.
   - ST5 elaborates from the Y-integrality-free copy unchanged, and the ℙ¹ × ℙ¹ test calls are unaffected (instance arguments are inferred).

4. **Interface rung (item 4).** Not an interface rung; `TiedChartPair` is a `Prop` over existing objects (decision 0003) with no axioms.

5. **Checker and declarations (item 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`. The five ledger declarations, `HodgeLadder.Fibre.prodNormalReorder`, `prodNormalReorder_symm_apply_snd`, `tiedChartPair_prodFst`, `HodgeLadder.Tests.tiedChartPair_prodFst_of_general`, `pullbackCoh_prodFst_infty_of_general`, each print `[Classical.choice, Quot.sound, propext]` and are the declarations the ledger note describes. Both modules are imported from `HodgeLadder.lean`.

6. **The reorder and the tie (attack 2).** Probes, each closed by `simp [prodNormalReorder, ← finAppendEquiv_apply]`:
   - forward: `prodNormalReorder L (Fin.append s w, t) = Fin.append (L (s, t)) w`;
   - inverse, normal block: `(M⁻¹ (Fin.append (L u) w)).2 = u.2` (the checked `prodNormalReorder_symm_apply_snd`);
   - inverse, tangent block: `(M⁻¹ (Fin.append (L u) w)).1 = Fin.append u.1 w`.

   So e′ z = (φ(pr₁ z).1 ++ ψ(pr₂ z), φ(pr₁ z).2): M keeps the normal block ℂ^p of φ as the second slot, unchanged and in its own coordinate order, and orders the tangent block as φ's tangent coordinates then ψ's. The tie is an equality of functions on all of (X ⨯ Y)(ℂ), with no scalar, conjugation or permutation of the normal coordinates. The tangent order and any orientation of the tangent block are irrelevant to `chartNormalProjectionCoclass`, which reads the normal coordinate only; M enters only through the atlas condition, as L′. Atlas membership is honest: `mem_maximalAtlas_of_eqOnSource` takes P, which is in the maximal atlas by `prodChart_mem_maximalAtlas` from φ ≫ L and upstream's own chart of Y, and the two `simp` goals are e′ ≫ M ≈ P on sources (source equality and pointwise agreement), with no `sorry`, `admit` or new axiom.

7. **The test is genuine (attack 3).** `tiedChartPair_prodFst_of_general` calls the general theorem with explicit arguments and no hand-built chart. `pullbackCoh_prodFst_infty_of_general` feeds those pairs to FC2 and re-derives pr₁^*[∞] = [{∞} × ℙ¹], an equality whose right side is nonzero (`HodgeLadder.Tests.p1p1FibreFst_class_ne_zero`, rung `fibre-class-pullback-p1p1`), so over ℚ a sign −1 or a scalar c ≠ 1 would force [{∞} × ℙ¹] = 0. Weakness inherited from ST3: `hyU` holds at every point of ℙ¹ × ℙ¹, so the test reaches ST3's retract argument only where Z_sing = ∅. The ledger note says so; `docs/gaps.md` "Known weaknesses" names ST3 only (optional O3).

8. **Conventions (item 6).** Conventions the statement and proof use:

   | Convention | Row in `docs/conventions.md` | Truth depends on it |
   |---|---|---|
   | normal block ℂ^p second in both charts, the same p, tie exact | "Tied chart pair" | the Prop itself: a reordered normal block or a conjugate normal coordinate would make the tie a different statement; here neither occurs (finding 6) |
   | product chart coordinates, first factor first, `finAppendEquiv d e` | "Complex points of a product and product charts" | no: M is built from the same `finAppendEquiv`, and a mismatch fails to elaborate the tie |
   | relative dimension d + e of X ⨯ Y (`smoothOfRelativeDimension_prod`) | same row | no sign; d′ = d + e is forced by the model space |
   | coheight as codimension, `hx : Order.coheight x = ↑p` | "Cycle components: scheme points, coheight, complex supports, smooth locus" | the degree 2p of the test's equality; read as height it would be 0 at ∞ and the test would fail to elaborate |
   | Z(ℂ) as `underlying ⁻¹' closure {x}`, `hpre` on scheme points | same row; "Tied chart pair" upstream inputs (`Point.underlying_map`) | no sign |
   | pullback contravariant, sign + of FC2 (test only) | "Pullback of cohomology", "Tied chart pair" | yes, for the test's equality; caught by `p1p1FibreFst_class_ne_zero` |

   Missing: the general pr₁ instance in the "Tied chart pair" row (change 3). Borrowed inputs (`exists_holomorphicAdaptedChart`, `prodChart_mem_maximalAtlas`, ST0, ST3, FC2) are stated against the same upstream `cycleComponentAnalyticClosedSupport`, `cycleComponentSmoothSupportAmbientOpen`, `localChart` and charted-space instances as this rung; the test's `rfl` (finding 2) confirms the instances agree.

9. **Equality first (item 7, 7b).** ST4 is an existence statement (a `Prop` of charts), neither an identity nor an inclusion between classes. It is the `hcharts` input of the equality ST5, `fibre-class-pullback-prod` (open, posted, closes in scratch below), which is the exact identity pr₁^*[Z] = [Z′] with sign +. Smallest non-vacuity test in upstream's API: `pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1) (cycleComponentSheafClass projectiveLine infty coheight_infty') = cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst` together with `cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst ≠ 0`; both exist (`pullbackCoh_prodFst_infty_of_general` here, `p1p1FibreFst_class_ne_zero` in `HodgeLadder.Tests.P1p1FibrePullback`).

10. **Pin drift (item 8).** Checked at `2ead713`, the current pin, the same commit at which the inputs were read and checked. No drift to diff.

11. **Gaps and ledger (attack 4).** `prodNormalReorder` has no geometry in its type: a composite of Mathlib's `ContinuousLinearEquiv.prodAssoc`, `prodComm`, `prodCongr` and the local `finAppendEquiv`, shaped by the block convention of `TiedChartPair`. It is rung-specific in purpose but general in type, and a pin bump could bring a Mathlib block-reordering equivalence on `Fin`-indexed products; `finAppendEquiv` already has a row. Add a row (change 2). Ledger: status `checked`, module, declarations and the note match the files. `depends_on` lists the five rungs the theorem uses; the test also uses `map_fst_mem_infty_support_iff` of `local-class-pullback-submersion-p1p1`, which is not reachable from those five (optional O2).

## Required changes

1. **Drop `[IsIntegral Y.left]`** (stronger statement; the proof, the test and ST5 elaborate unchanged).
   - `HodgeLadder/Fibre/ProdCharts.lean`, binders of `tiedChartPair_prodFst`: replace
     `theorem tiedChartPair_prodFst {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]`
     `    [IsProjective X.hom] [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]`
     by
     `theorem tiedChartPair_prodFst {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom]`
     `    [IsProjective X.hom] [Smooth Y.hom] [IsProjective Y.hom]`.
   - Module docstring, first paragraph: replace "Let `X`, `Y` be smooth integral projective varieties over `ℂ` of relative dimensions `d`, `e`," by "Let `X` be a smooth integral projective variety and `Y` a smooth projective scheme over `ℂ`, of relative dimensions `d`, `e`, with `X ⨯ Y` integral;", and append to that paragraph: "No integrality of `Y` is bound: `localChart Y e` and `prodChart_mem_maximalAtlas` need only `[SmoothOfRelativeDimension e Y.hom]`, and `[IsIntegral (X ⨯ Y).left]` is the binder that `cycleComponentAnalyticClosedSupport (X ⨯ Y) x'` needs; `[IsIntegral X.left]` is needed by `cycleComponentAnalyticClosedSupport X x` and `exists_holomorphicAdaptedChart` (red team, change 1)."
   - Ledger note of `prod-fst-tied-charts`: replace "with the posted binders ([IsIntegral _.left] [Smooth _.hom] [IsProjective _.hom] on X and Y, [IsIntegral (X ⨯ Y).left]," by "with the binders [IsIntegral X.left], [Smooth _.hom] [IsProjective _.hom] on X and Y, [IsIntegral (X ⨯ Y).left] (the posted [IsIntegral Y.left] is unused and dropped, red team change 1),". Append to the note: "Red team pass with changes (docs/sketches/prod-fst-tied-charts.redteam.md)."
   - Handoff `docs/handoffs/2026-11-28-prod-fst-tied-charts.md`, second bullet: replace "the posted statement with the scratch binders unchanged;" by "the posted statement without the unused binder `[IsIntegral Y.left]` (red team change 1);".

2. **Gaps row.** In `docs/gaps.md`, section "Manifolds, charts and analytic functions", after the `HodgeLadder.ComplexPointProd.finAppendEquiv` row, add (layer: the value `python3 tools/pinwalk.py` prints for `HodgeLadder.Fibre.ProdCharts`, at least 28 since it imports `HodgeLadder.Fibre.Charts` at 27):

   `| `HodgeLadder.Fibre.prodNormalReorder` (the ℂ-linear reordering ℂ^(m+e) × ℂ^p ≃ ℂ^(d+e), (s ++ w, t) ↦ L (s, t) ++ w, through L : ℂ^m × ℂ^p ≃ ℂ^d), `prodNormalReorder_symm_apply_snd` (the normal block of the inverse is the normal block of u) | `HodgeLadder.Fibre.ProdCharts` | 28 | a composite of Mathlib's `ContinuousLinearEquiv.prodAssoc`, `prodComm`, `prodCongr` and the local `finAppendEquiv`, shaped by the block convention of `TiedChartPair` (normal block second); a clash at a bump would be a Mathlib block-reordering equivalence on `Fin`-indexed products; rung `prod-fst-tied-charts` | 2026-11-28 |`

3. **Conventions row "Tied chart pair".** In the third column, after the sentence ending "and occurs in neither coclass.", insert: "General pr₁ instance (`HodgeLadder.Fibre.tiedChartPair_prodFst`, rung `prod-fst-tied-charts`): e = φ, an adapted chart of X at pr₁ y (`exists_holomorphicAdaptedChart`); e′ = `prodChart X Y (φ ≫ L) (localChart Y e (pr₂ y))` followed by the inverse of `prodNormalReorder L`, (s ++ w, t) ↦ L (s, t) ++ w, so e′ z = (φ(pr₁ z).1 ++ ψ(pr₂ z), φ(pr₁ z).2): tangent block φ's tangent coordinates then ψ's, normal block φ's in its own order, the tie holding at every z of (X ⨯ Y)(ℂ); L′ = `prodNormalReorder L` enters only through the atlas condition." In the last column append: "; general pr₁ instance checked in `HodgeLadder.Fibre.ProdCharts` (red team 2026-11-28, `docs/sketches/prod-fst-tied-charts.redteam.md`)".

## Optional

- O1. Make the docstring's tangent-order claim a checked statement, next to `prodNormalReorder_symm_apply_snd` (closes in scratch):

  ```lean
  /-- The tangent block of the inverse reordering: `(M⁻¹ (L u ++ w)).1 = u.1 ++ w`, the tangent
  coordinates of `u` first, then `w`. -/
  theorem prodNormalReorder_symm_apply_fst {m p d e : ℕ}
      (L : ((Fin m → ℂ) × (Fin p → ℂ)) ≃L[ℂ] (Fin d → ℂ)) (u : (Fin m → ℂ) × (Fin p → ℂ))
      (w : Fin e → ℂ) :
      ((prodNormalReorder (e := e) L).symm (Fin.append (L u) w)).1 = Fin.append u.1 w := by
    simp [prodNormalReorder, ← finAppendEquiv_apply]
  ```

- O2. Add `local-class-pullback-submersion-p1p1` to `depends_on` (the test uses its `map_fst_mem_infty_support_iff`).
- O3. In `docs/gaps.md` "Known weaknesses", append to the `prod-fst-smooth-locus` (ST3) row: "ST4's test inherits it: `hyU` holds at every point of ℙ¹ × ℙ¹ (`mem_smoothSupportAmbientOpen_p1p1FibreFst`), so `tiedChartPair_prodFst_of_general` exercises ST3 only where Z_sing = ∅."

## ST5 in scratch

Elaborates with standard axioms against this candidate, both with and without change 1, imports narrowed as shown (the module needs only `HodgeLadder.Fibre.ProdCharts`; the test leaf needs `HodgeLadder.Tests.P1p1FibrePreimage` and `HodgeLadder.Tests.ProjectiveLineTest` besides). Module `HodgeLadder/Fibre/Prod.lean`:

```lean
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
```

in `namespace HodgeLadder.Fibre` with `open CategoryTheory Limits TopologicalSpace AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLadder.Cup`. Here `[IsIntegral Y.left]` is used (upstream's `Smooth.exists_smoothOfRelativeDimension` on Y needs it). Test, in `namespace HodgeLadder.Tests`:

```lean
/-- `pr₁^*[∞] = [{∞} × ℙ¹]` in `H²(ℙ¹ × ℙ¹; ℚ)` from ST5, with no hypothesis; the right side is
nonzero (`p1p1FibreFst_class_ne_zero`), so a sign `−1` would force it to vanish. -/
theorem pullbackCoh_prodFst_infty_of_prod :
    pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1)
        (cycleComponentSheafClass projectiveLine infty coheight_infty') =
      cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst :=
  HodgeLadder.Fibre.pullbackCoh_cycleComponentSheafClass_prodFst infty p1p1FibreFst
    coheight_infty' coheight_p1p1FibreFst preimage_fst_closure_infty
```

## Attempts that failed

- Dropping `[IsIntegral X.left]` or `[Smooth Y.hom]` from ST4: instance synthesis fails (finding 3).
- A scratch `example` showing [{∞} × ℙ¹] ≠ −[{∞} × ℙ¹] from `p1p1FibreFst_class_ne_zero` by `simp`: typeclass synthesis timed out at the default heartbeats. I dropped it: the over-ℚ argument (−a = a gives 2a = 0, so a = 0) is already recorded in the "Tied chart pair" row and in the `fibre-class-pullback-p1p1` pass, and this rung adds no new sign.
