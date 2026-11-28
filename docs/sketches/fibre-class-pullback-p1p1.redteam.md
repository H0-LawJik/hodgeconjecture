# Red team: `fibre-class-pullback-p1p1` (checked-file pass)

Date: 2026-11-28. Issue #322, kind `test`, sub-rung of `fibre-class-pullback`. Candidate: commit `527b521` on `track/fibre-class-pullback-p1p1` (`HodgeLadder/Tests/P1p1FibrePullback.lean`, root import, ledger, roadmap, handoff). Upstream pin `2ead713`, the pin of both earlier passes (`docs/sketches/fibre-class-pullback.redteam.md`, `docs/sketches/fibre-class-pullback-charts.redteam.md`). A short pass: the composition already passed those two reviews in scratch.

**Verdict: pass with changes.** The two identities are the posted statements, character for character against the sketch's FC4 block. They are exact with sign +, and the classes are upstream's `cycleComponentSheafClass` of the right points: `p1p1FibreFst` is {∞} × ℙ¹ on pr₁ and `p1p1FibreSnd` is ℙ¹ × {∞} on pr₂, unswapped. Both right sides are nonzero in the file, and from them a sign −1, or any rational scalar c ≠ 1, is refuted in Lean (probes B, B′, C). The file meets the requirements table: both nonzero lemmas present, the junk `example` left out. `cup-positive-degree-test` closes as a two-step rewrite (exact text in change 5). The changes are bookkeeping in the ledger, roadmap and `docs/conventions.md`.

## Findings

1. **Statements as posted (item 1).** `pullbackCoh_prodFst_infty` and `pullbackCoh_prodSnd_infty` match `docs/sketches/fibre-class-pullback.md` lines 56 to 63 verbatim: degree `2 * 1`, left side `cycleComponentSheafClass projectiveLine infty coheight_infty'`, right sides `cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst` and `… p1p1FibreSnd coheight_p1p1FibreSnd`. Literature: the cycle map commutes with flat pullback and pr_i^{-1}(∞) is reduced and integral, so pr₁^* cl(∞) = cl({∞} × ℙ¹) and pr₂^* cl(∞) = cl(ℙ¹ × {∞}) in H²(ℙ¹ × ℙ¹; ℚ) (`Fulton1998` §1.7 and ch. 19, numbering unverified; Thom-class naturality, `Iversen1986`, `MilnorStasheff1974`, sections unverified). Field by field: the map is this repository's `pullbackCoh` (`pullbackH (pointMap g)`, rung `cup-pullback`), the map the consumer uses; the classes are upstream's; coefficients ℚ; the equation has no scalar.

2. **The right points (attack 1).** `p1p1FibreFst = fibreSectionFst.left ⊤` with `fibreSectionFst = prod.lift constInfty (𝟙 _)`, the section b ↦ (∞, b), so its closure is {∞} × ℙ¹ = pr₁⁻¹(∞) (`fst_p1p1FibreFst`, `snd_p1p1FibreFst`, `mem_p1p1FibreFst_support_iff_fst`). `p1p1FibreSnd` is a ↦ (a, ∞), closure ℙ¹ × {∞} = pr₂⁻¹(∞) (`mem_p1p1FibreSnd_support_iff_snd`). The left sides pull back the same point `infty`, pr₁ before pr₂, as row "Point ∞ of ℙ¹ and the fibres of ℙ¹ × ℙ¹" requires. Probe E: the FC4a proof term, retargeted to `p1p1FibreSnd`, fails at `hZ` (a type mismatch on `map_fst_mem_infty_support_iff`) and at `tiedChartPair_prodFst`. The swapped statement pr₁^*[∞] = [ℙ¹ × {∞}] is false in the literature. The ladder cannot refute it yet, because [{∞} × ℙ¹] ≠ [ℙ¹ × {∞}] is not checked (finding 9).

3. **Sign +1 is genuine, and so is the scalar 1 (attack 2, items 6, 7).** In scratch (`lake env lean`, pin `2ead713`), each closes with no `sorry`:
   - B: from `pullbackCoh prod.fst (2 * 1) [∞] = -[{∞} × ℙ¹]`, derive `False`: rewrite by `pullbackCoh_prodFst_infty` to get a = −a, then 2 • a = 0 (`two_smul`, `add_neg_cancel`), then a = 2⁻¹ • 2 • a = 0, contradicting `p1p1FibreFst_class_ne_zero`.
   - B′: the same for pr₂ with `p1p1FibreSnd_class_ne_zero`.
   - C: for every c : ℚ with c ≠ 1, `pullbackCoh prod.fst (2 * 1) [∞] = c • [{∞} × ℙ¹]` gives `False` ((1 − c) • a = 0 and 1 − c invertible).
   - D: the FC4a proof term against the −1 statement is a type mismatch, as expected.
   The ℚ-action found by instance search is upstream's `fieldCohomologyModule ℚ`; any ℚ-module structure on an abelian group is unique, so the probes hold for every reading. Limit of the test: both sides have codimension 1, so a normalization of upstream's u_c that depends on the codimension alone (for example u_c ↦ −u_c for every c) flips both sides and leaves the identity true. That limit is inherent to a pullback identity and is recorded in row "Tied chart pair". The test does detect a sign depending on the ambient dimension, since d = 1 and d′ = 2.

4. **Hypotheses (item 2).** The two theorems take no hypotheses. The instance arguments of `pullbackCoh_cycleComponentSheafClass_of_charts` (`IsIntegral`, `Smooth`, `IsProjective`, `SmoothOfRelativeDimension 1` on ℙ¹ and `2` on ℙ¹ × ℙ¹) elaborate. `hcharts` is discharged at every point of the fibre, more than the regular locus the hypothesis asks for: `tiedChartPair_prodFst y hy` ignores the third argument. `hZ` is `map_fst_mem_infty_support_iff` for pr₁ and `mem_p1p1FibreSnd_support_iff_snd` with `mem_infty_support_iff` for pr₂. Each of the seven fields of `TiedChartPair` is filled by a named lemma; the tie `(lineAdaptedChart (pr z)).2 = (e′ z).2` is `fstChartAt_apply_snd` or `sndChartAt_apply_snd` (with `.symm`), from `p1p1StdChart_apply_zero` and `p1p1StdChart_apply_one`, so the normal coordinate is x₁/x₀ of the right factor in both charts, no conjugation, no scalar.

5. **Not trivially true (item 3).** Both sides are nonzero classes of a ℚ-vector space (finding 3), so the identity does not collapse to 0 = 0, and no definition in the chain unfolds to `True`. The file has no `ℕ∞` coercion beyond upstream's `coheight_* : Order.coheight _ = ↑1`, which fixes the degree `2 * 1`. The nonzero lemmas use their input: each rewrites by the hypothesis `h : [·] = 0` into `p1p1Fibres_cup_ne_zero` and closes by `add_cup` or `cup_add` at zero, which is genuine content of `cup-product` (cup with 0 is 0). A short trivial proof of FC4a fails: `first | rfl | simp | (unfold pullbackCoh cycleComponentSheafClass; simp)` at 400000 heartbeats leaves the goal open, with `simp` only rewriting `2 * 1` to `2`. The file's proof goes through FC2.

6. **Requirements table (attack 3).** Row `HodgeLadder.Tests.P1p1FibrePullback`: `p1p1FibreFst_class_ne_zero` and `p1p1FibreSnd_class_ne_zero` are present, from `p1p1Fibres_cup_ne_zero` with `add_cup` at α = α′ = 0 and `cup_add` at β = β′ = 0, as required. The file contains no `example`; the scratch's trailing `example` about `(p1p1StdChart 0 1).source` is left out. The module imports `HodgeLadder.Fibre.Charts` and test modules only, so the general-module rule of the `fibre-class-pullback-charts` row does not apply; it edits no checked module (`git diff 63696e2 527b521 --stat`: one new Lean file, root import, ledger, roadmap, handoff).

7. **Checker (item 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`; every one of the 17 names in the ledger entry prints `[Classical.choice, Quot.sound, propext]`. The ledger names are the file's declarations, one to one, and the two identities are the declarations the title means. Every `depends_on` entry is used: `fibre-class-pullback-charts` (FC2, `TiedChartPair`), `local-class-pullback-submersion-p1p1` (`lineAdaptedChart`, `fstSplit`, `mem_infty_support_iff`), `p1p1-fibres-transversal` (supports, `underlying_eq_infty_iff`), `p1p1-point-class-nonzero` (`p1p1Fibres_cup_ne_zero`, `p1p1StdChart`, `exists_mem_projectiveChart_source`), `projective-line-point` (`infty`), `affine-chart-analytic-p2` (`projectiveChart_mem_maximalAtlas`), `complex-points-prod` (`prodChart_mem_maximalAtlas`), `cup-product` (`add_cup`, `cup_add`).

8. **Conventions (item 6).** Used: "Tied chart pair", "Pullback of local classes along a chart projection" (`lineAdaptedChart`, `fstSplit`), "Point ∞ of ℙ¹ and the fibres of ℙ¹ × ℙ¹", "Pullback of cohomology and of cohomology with supports", "Cycle components" (coheight as codimension), and through FC2 "Holomorphic adapted chart". All rows exist. The truth depends on them: an identity is sensitive to sign and scalar. Two cells are stale: no row records `sndSplit` (v₀, v₁) ↦ ((v₀), (v₁)), the pr₂ split, which differs from `fstSplit` (v₀, v₁) ↦ ((v₁), (v₀)) by the coordinate swap; and the status cells of "Tied chart pair", "Point ∞" and "Pullback of cohomology" do not yet record the checked instances. The swap matters for no sign here: each split enters only through the atlas condition, as its ℂ-linear inverse, and occurs in neither coclass. Changes 3 and 4 give the text.

9. **Non-vacuity (item 7b).** The smallest lemmas that would fail if the identities were trivially true are `p1p1FibreFst_class_ne_zero` and `p1p1FibreSnd_class_ne_zero`; both exist in this file. A finer test, which would also catch a cycle class that ignores the point, is `cycleComponentSheafClass p1p1 p1p1FibreFst coheight_p1p1FibreFst ≠ cycleComponentSheafClass p1p1 p1p1FibreSnd coheight_p1p1FibreSnd` (or their ℚ-independence); it does not exist on the ladder (grep: only the scheme-point inequality `p1p1FibreFst_ne_p1p1FibreSnd`). A route now exists: `pullbackCoh_cup` with FC4a gives [{∞} × ℙ¹] ∪ [{∞} × ℙ¹] = pr₁^*([∞] ∪ [∞]), which lies in pr₁^* H⁴(ℙ¹; ℚ) = 0, while [{∞} × ℙ¹] ∪ [ℙ¹ × {∞}] ≠ 0. The missing input is the vanishing of H⁴(ℙ¹; ℚ). Optional change O3.

10. **Equality first (item 7).** Both rungs of the pair are identities, proved exactly, not up to a scalar (finding 3). The docstrings state "exact, sign `+`".

11. **Pin drift (item 8).** Checked at `2ead713`, the current pin in `lakefile.toml`, the same pin as the statement and the charts passes. No drift diff is needed.

12. **Consumer (attack 4).** `cup-positive-degree-test` closes in scratch as `rw [pullbackCoh_prodFst_infty, pullbackCoh_prodSnd_infty]; exact p1p1Fibres_cup_ne_zero`, with the standard axioms. That holds in a `module` file importing only `HodgeLadder.Tests.P1p1FibrePullback` (6 s). Text in change 5. The factor order matches `p1p1Fibres_cup_ne_zero` (first factor {∞} × ℙ¹), so no commutativity lemma is needed.

13. **Small inaccuracies outside the rung file.** The sketch's FC3 item says `exists_mem_projectiveChart_source` has "no rung module"; the ledger names it under `p1p1-point-class-nonzero`. The ledger note's last sentence, "Call the `_of_dim` wrapper by its qualified name…", was a prover hint, and the file calls `pullbackCoh_cycleComponentSheafClass_of_charts` directly, with no call to the wrapper. Optional changes O1, O2.

## Required changes

1. **Ledger note of `fibre-class-pullback-p1p1`.** Replace the opening "Sketch FC3, FC4; red team docs/sketches/fibre-class-pullback.redteam.md." with:
   "Checked 2026-11-28, statements as posted. Sketch FC3, FC4; red team docs/sketches/fibre-class-pullback.redteam.md (statement pass); checked-file red team docs/sketches/fibre-class-pullback-p1p1.redteam.md (pass with changes): a sign −1, or any scalar c ≠ 1, on either identity refuted in scratch from the nonzero lemmas."

2. **Roadmap row `fibre-class-pullback-p1p1`.** Append to the last cell, after `` `HodgeLadder.Tests.P1p1FibrePullback` ``:
   "; exact, sign +; `docs/sketches/fibre-class-pullback-p1p1.redteam.md`"

3. **`docs/conventions.md`, row "Tied chart pair".**
   (a) Convention cell: append "ℙ¹ × ℙ¹ instances (`HodgeLadder.Tests.P1p1FibrePullback`): e = `lineAdaptedChart`; for pr₁, e′ = `fstChartAt j` = `p1p1StdChart 0 j` then `fstSplit` (v₀, v₁) ↦ ((v₁), (v₀)); for pr₂, e′ = `sndChartAt i` = `p1p1StdChart i 0` then `sndSplit` (v₀, v₁) ↦ ((v₀), (v₁)), tangent block the first factor's coordinate, normal block the second's. Each split enters only through the atlas condition, as its ℂ-linear inverse, and occurs in neither coclass."
   (b) Consumer cell: replace "Visible where [Z′] ≠ 0 (`p1p1FibreFst_class_ne_zero`)." with "Visible where [Z′] ≠ 0 (`p1p1FibreFst_class_ne_zero`, `p1p1FibreSnd_class_ne_zero`): over ℚ, a sign −1 or any scalar c ≠ 1 on pr₁^*[∞] = [{∞} × ℙ¹] forces [{∞} × ℙ¹] = 0 (red team 2026-11-28, `fibre-class-pullback-p1p1`). A normalization of u_c depending on the codimension alone flips both sides and is not detected."
   (c) Status cell: append "; instances checked in `HodgeLadder.Tests.P1p1FibrePullback` (pr₁, pr₂ : ℙ¹ × ℙ¹ ⟶ ℙ¹, red team 2026-11-28, `docs/sketches/fibre-class-pullback-p1p1.redteam.md`)".

4. **`docs/conventions.md`, rows "Point ∞ of ℙ¹ and the fibres of ℙ¹ × ℙ¹" and "Pullback of cohomology and of cohomology with supports".**
   (a) Point ∞ row, consumer cell: replace "`fibre-class-pullback`, `cup-positive-degree-test`: must pull back" with "`fibre-class-pullback`, `fibre-class-pullback-p1p1` (checked; pulls back `infty`, pr₁ before pr₂), `cup-positive-degree-test`: must pull back".
   (b) Pullback row, status cell: append "; absolute identities pr₁^*[∞] = [{∞} × ℙ¹] and pr₂^*[∞] = [ℙ¹ × {∞}] checked at `2ead713` (`pullbackCoh_prodFst_infty`, `pullbackCoh_prodSnd_infty`, rung `fibre-class-pullback-p1p1`; exact, sign +, both sides nonzero; red team 2026-11-28)".

5. **Ledger note of `cup-positive-degree-test`.** Append:
   "Statement (closes at 2ead713 in the red team scratch of fibre-class-pullback-p1p1, standard axioms, in a module importing only HodgeLadder.Tests.P1p1FibrePullback): theorem p1p1Pullbacks_cup_ne_zero : HodgeLadder.Cup.cup (pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1) (cycleComponentSheafClass projectiveLine infty coheight_infty')) (pullbackCoh (prod.snd : p1p1 ⟶ projectiveLine) (2 * 1) (cycleComponentSheafClass projectiveLine infty coheight_infty')) (2 * (1 + 1)) (by ring) ≠ 0, proof rw [pullbackCoh_prodFst_infty, pullbackCoh_prodSnd_infty]; exact p1p1Fibres_cup_ne_zero."
   The file text that elaborated:
   ```lean
   module

   public import HodgeLadder.Tests.P1p1FibrePullback

   @[expose] public section

   open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint HodgeLadder.Cup

   namespace HodgeLadder.Tests

   /-- **`pr₁^*[∞] ∪ pr₂^*[∞] ≠ 0`** in `H⁴(ℙ¹ × ℙ¹; ℚ)`, first factor first. -/
   theorem p1p1Pullbacks_cup_ne_zero :
       HodgeLadder.Cup.cup
           (pullbackCoh (prod.fst : p1p1 ⟶ projectiveLine) (2 * 1)
             (cycleComponentSheafClass projectiveLine infty coheight_infty'))
           (pullbackCoh (prod.snd : p1p1 ⟶ projectiveLine) (2 * 1)
             (cycleComponentSheafClass projectiveLine infty coheight_infty'))
           (2 * (1 + 1)) (by ring) ≠ 0 := by
     rw [pullbackCoh_prodFst_infty, pullbackCoh_prodSnd_infty]
     exact p1p1Fibres_cup_ne_zero

   end HodgeLadder.Tests
   ```
   The rung's derived path `HodgeLadder/Cup/Positive/Degree/Test.lean` comes from `tools/next.py`; the prover may set `module` to `HodgeLadder.Tests.CupPositiveDegreeP1p1`, next to `HodgeLadder.Tests.CupPositiveDegreeP2`.

## Optional changes

- O1. Ledger note of this rung: drop the sentence "Call the `_of_dim` wrapper by its qualified name if both `HodgeLadder.Tests` and `HodgeLadder.Fibre` are opened;" and keep "the supported form is already nonzero at pr₁ by `supportedPullback_fst_infty_ne_zero` (#318)."
- O2. `docs/sketches/fibre-class-pullback.md`, FC3 item: replace "(`HodgeLadder.Tests.ChartCohomology`, sorry-free on `main`, no rung module)" with "(`HodgeLadder.Tests.ChartCohomology`, named by rung `p1p1-point-class-nonzero`)".
- O3. New test rung `p1p1-fibre-classes-independent`: [{∞} × ℙ¹] and [ℙ¹ × {∞}] are ℚ-linearly independent in H²(ℙ¹ × ℙ¹; ℚ). Route: `pullbackCoh_cup` and `pullbackCoh_prodFst_infty` give [{∞} × ℙ¹]² = pr₁^*([∞]²), zero once H⁴(ℙ¹; ℚ) = 0, against `p1p1Fibres_cup_ne_zero`; symmetrically for pr₂. Depends on `fibre-class-pullback-p1p1`, `cup-pullback`, and a vanishing H⁴(ℙ¹; ℚ) (open input). It would refute the swapped identity on the ladder and supply the input that `de-rham-rational-base-change`'s red team asks for.

## What was tried

- Read the rung file, the ledger entries of this rung, `fibre-class-pullback-charts` and `cup-positive-degree-test`, the sketch (FC3, FC4, requirements table, sign paragraph), both earlier red-team files, the definitions of `p1p1FibreFst`, `p1p1FibreSnd`, `fibreSectionFst`, `fibreSectionSnd`, `p1p1StdChart`, `lineAdaptedChart`, `fstSplit`, `TiedChartPair`, and the conventions rows named above.
- `python3 tools/check.py --no-build`: accepted, standard axioms on all 17 names.
- Scratch `Probe.lean` (deleted): A, the consumer as a rewrite, closes with standard axioms. B and B′, the −1 versions refuted: the first attempt with `(self_eq_neg ℚ _)` failed (the lemma takes no explicit arguments), and `self_eq_neg.mp` timed out in instance search (20000 heartbeats); the direct argument through `two_smul`, `add_neg_cancel` and `smul_smul` with `inv_mul_cancel₀` closes. C, scalar c ≠ 1, refuted: the first attempt with `smul_eq_zero` failed (`Module.IsTorsionFree ℚ` instance search timed out); the inverse-scalar argument closes. D and E fail to elaborate, as they should (−1 target, swapped fibre).
- Scratch `Triv.lean` (deleted): `rfl`, `simp`, and `unfold` then `simp` on FC4a; none closes (finding 5).
- Scratch `CupTest.lean` (deleted): the change 5 file as a `module` with a single `public import`, no errors, 6 s.
- Searched for a checked inequality of the two fibre classes: none (finding 9).
