# Red team: `supported-pullback-transport-test` (issue #308, kind test)

Verdict: **pass with changes**

Date 2026-11-28. Candidate: WIP commit `ba185fc` on `track/supported-pullback-transport-test`, `HodgeLadder/Tests/SupportedPullbackTransportP1P1.lean` (72 lines, one theorem), root-imported after `HodgeLadder.Tests.SupportedPullbackTransport`; ledger entry set `checked`, roadmap row edited; no handoff yet. Short pass.

Read: `python3 tools/next.py supported-pullback-transport-test` and `fibre-class-pullback`; the ledger diff of `ba185fc`; `docs/sketches/supported-pullback-transport.md` (the `-- test` block, signs table); findings 4, 6, 7 of `docs/sketches/supported-pullback-transport.redteam.md`; upstream `cycleComponentSupportedInjectiveClass`, `CycleComponentSupportedCohomology` (`Definitions/AlgebraicGeometry/Cycle/FundamentalClass.lean`); `supportedPullback` (`HodgeLadder/Supported/Pullback.lean`); `transport_supportedPullback` (`HodgeLadder/Supported/PullbackTransport.lean`); `restrict_pullback_eq_chartNormalProjectionCoclass` (`HodgeLadder/Local/ClassPullback.lean`); `p1p1FibreFst`, `fibreSectionFst` (`HodgeLadder/Tests/P1p1Fibres.lean`); `HodgeLadder/Tests/P1p1FstPullback.lean`; `docs/conventions.md` row "Pullback of cohomology and of cohomology with supports"; `docs/references.md`.

Scratch: four Lean files in a directory under the worktree, compiled with `lake env lean` against the branch build, deleted at the end. Nothing under `.lake/packages` touched.

## Findings

1. **The statement is the posted one.** The theorem text matches the sketch's `-- test` block and the ledger note token for token: `supportedPullback (prod.fst : p1p1 ⟶ projectiveLine) (cycleComponentAnalyticClosedSupport projectiveLine infty) (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) (fun z hz => (map_fst_mem_infty_support_iff z).mp hz) (2 * 1) (cycleComponentSupportedInjectiveClass projectiveLine infty (by rw [Nat.cast_one]; exact coheight_infty)) ≠ 0`. Field by field:
   - degree `2 * 1`: upstream's `CycleComponentSupportedCohomology X x p` is `H_[cycleComponentAnalyticClosedSupport X x]^(2 * p)(X; ℚ)`, so p = 1, codimension 1, degree 2;
   - source class: upstream's `cycleComponentSupportedInjectiveClass projectiveLine infty _`, the class in H²_{∞}(ℙ¹; ℚ) whose restriction to the smooth ambient open is the normalized coclass section (upstream docstring: local classes evaluate to 1 on the complex orientation classes of the normal spaces). It is the statement-of-record class; no local substitute;
   - target support: `cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst`, with `p1p1FibreFst := fibreSectionFst.left ⊤`, the image of the generic point of ℙ¹ under b ↦ (∞, b), so the support is {∞} × ℙ¹ (`map_fst_mem_infty_support_iff` says pr₁⁻¹{∞} is exactly this support on complex points);
   - the map: `supportedPullback g Z Z' hZ n` is `supportPullback (pointMap g) …` on sheaf Ext with supports (rung `supported-class-pullback`), contravariant, from H²_{∞}(ℙ¹; ℚ) to H²_{{∞} × ℙ¹}(ℙ¹ × ℙ¹; ℚ).
   One difference from the sketch: the sketch's comment line names the module `HodgeLadder.Tests.SupportedPullbackTransport`; the candidate puts the theorem in a new leaf `HodgeLadder.Tests.SupportedPullbackTransportP1P1` and leaves R6's checked test file unchanged. That follows `docs/pin-walk.md` (new leaves over edits to checked files) and the ledger note records it; change D aligns the sketch.

2. **Literature.** In the literature, pr₁^*[pt] is the class of the fibre pt × ℙ¹ (flat pullback of cycle classes [`Fulton1998` ch. 19; numbering unverified]), and that class is nonzero in H²(ℙ¹ × ℙ¹; ℚ). The supported form H²_{pt}(ℙ¹) → H²_{pt × ℙ¹}(ℙ¹ × ℙ¹) is naturality of cohomology with supports [`Bredon1997` ch. II; `Iversen1986`; sections unverified]. The test claims only nonvanishing of the supported class, which the literature gives.

3. **Hypotheses.** None beyond instances. `p1p1` and `projectiveLine` carry the integral, smooth, T2 and projective instances from checked files; open paracompactness is supplied for ℙ¹ × ℙ¹ by `attribute [local instance] p1p1_openParacompactSpace` and for ℙ¹ by the in-proof `have`. `ParacompactSpace` is a `Prop`-valued class, so these local instances cannot change any data the statement elaborates to. Scratch (probe A): deleting the in-proof `have` fails with `failed to synthesize ∀ U : Opens (ComplexPoint projectiveLine), ParacompactSpace ↥U` at `transport_supportedPullback`, so it is needed.

4. **The nonvanishing is genuine.** If `supportedPullback` were the zero map the statement would read `0 ≠ 0`, false, so it cannot be proved for a trivial reason. The proof uses the hypothesis `h` (the pullback is 0) once, in `simp only [h, map_zero] at ht`, where `ht` is `transport_supportedPullback` at the actual `supportedPullback`. It then restricts to `p1p1FstChart.source` (`restrict_pullback_eq_chartNormalProjectionCoclass`, fed with `infty_transport_eq_lineAdaptedChart_coclass`, itself `cycle-class-germ` on ℙ¹) and contradicts `p1p1Fst_chartNormalProjectionCoclass_pullback_source_ne_zero`, whose nonvanishing comes from the chart coclass pairing to 1 with upstream's normal class (`chartNormalProjectionCoclass_flattened_ne_zero`). Every link is a checked theorem about the definitions of record; no junk value enters. The target group is nontrivial for the same reason. No short proof outside the transport was attempted in Lean: the target is the carrier of an Ext group with no decidable structure, and any nonvanishing argument has to identify the class, which is what the transport chain does.

5. **Checker.** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`, with `ACCEPTED (axioms: HodgeLadder.Tests.supportedPullback_fst_infty_ne_zero [Classical.choice, Quot.sound, propext])` and `ACCEPTED (build log: no placeholder warning)`. The `.olean` (10:08:10) is newer than the source (10:06:22), so `--no-build` checked the current file. The one ledger declaration is the theorem the sketch posts. No `set_option` in the file.

6. **Conventions and sign.** The conclusion is a nonvanishing, insensitive to sign and to nonzero rational scalars. It excludes the zero map and vacuity only. The sign of the pullback is fixed elsewhere and exactly: `transport_supportedPullback` (exact, no sign; R6 red team, finding 4), `chartNormalProjectionCoclass_pullback` (sign +), `cycle-class-germ` on both spaces (exact). One correction to the record: finding 4 of `docs/sketches/supported-pullback-transport.redteam.md` says "the degree-2 test excludes a twist (−1)^n once checked". A `≠ 0` statement excludes no sign, and in degree 2 a twist (−1)^n is 1 anyway. The sketch's own wording ("the degree-2 test excludes vacuity and leaves an even-degree twist to R2 and R3") is the accurate one, and R2 and R3 are exact theorems, so nothing is left open. The relevant register row, "Pullback of cohomology and of cohomology with supports", already records the exact agreement with `relativeCohomologyMap`; change B adds the degree-2 nonvanishing to its status column. No new convention enters this file.

7. **Equality first: the exact local identity is already within reach of this file's imports.** The test is a nonvanishing; the equality it is a step toward is `fibre-class-pullback`'s pr₁^*[∞] = [{∞} × ℙ¹] (open). Scratch probe C compiles, standard axioms (`[propext, Classical.choice, Quot.sound]`), about 31 s for the whole file including the candidate theorem, no option: on `p1p1FstChart.source`, the restriction of the transport of pr₁^*[∞] **equals** the restriction of the transport of `cycleComponentSupportedInjectiveClass p1p1 p1p1FibreFst coheight_p1p1FibreFst`, exactly, sign +. The proof is the candidate's `ht` and `hr` followed by `simp only [ht]` and `exact hr.trans p1p1FibreFst_transport_eq_p1p1FstChart_coclass.symm`. Two attempts failed at the default `maxRecDepth`: `rw [p1p1FibreFst_transport_eq_p1p1FstChart_coclass, ← hr]; exact congrArg _ ht`, and `exact (congrArg _ ht).trans (hr.trans …)`; the second compiles under `set_option maxRecDepth 4000`. Statement as compiled (in namespace `HodgeLadder.Tests`, same imports and `open`s as the candidate):

   ```lean
   theorem restrict_transport_supportedPullback_fst_infty :
       relativeCohomologyMap ℚ (2 * 1)
           (neighborhoodSupportInclusionPairMap
             (W := p1p1FstChart.source)
             (V := ((⊤ : Opens (ComplexPoint p1p1)) : Set (ComplexPoint p1p1)))
             (fun _ _ => trivial)
             (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)))
           (complexSupportInjectiveSectionCohomologyEquiv p1p1
             (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) ⊤ (2 * 1)
             (rationalSupportAddEquivSupportedInjectiveHomology p1p1
               (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) (2 * 1)
               (supportedPullback (prod.fst : p1p1 ⟶ projectiveLine)
                 (cycleComponentAnalyticClosedSupport projectiveLine infty)
                 (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst)
                 (fun z hz => (map_fst_mem_infty_support_iff z).mp hz) (2 * 1)
                 (cycleComponentSupportedInjectiveClass projectiveLine infty
                   (by rw [Nat.cast_one]; exact coheight_infty))))) =
       relativeCohomologyMap ℚ (2 * 1)
           (neighborhoodSupportInclusionPairMap
             (W := p1p1FstChart.source)
             (V := ((⊤ : Opens (ComplexPoint p1p1)) : Set (ComplexPoint p1p1)))
             (fun _ _ => trivial)
             (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst : Set (ComplexPoint p1p1)))
           (complexSupportInjectiveSectionCohomologyEquiv p1p1
             (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) ⊤ (2 * 1)
             (rationalSupportAddEquivSupportedInjectiveHomology p1p1
               (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) (2 * 1)
               (cycleComponentSupportedInjectiveClass p1p1 p1p1FibreFst coheight_p1p1FibreFst)))
   ```

   What `fibre-class-pullback` still needs at pr₁, as its ledger note already lists: a second chart pair at (∞, [0 : 1]), which `p1p1FstChart.source` (both coordinates in `lineChart.source`) misses; gluing the two chart identities into an equality of sections on Y ∖ T_sing = Y (here {∞} × ℙ¹ is smooth); injectivity of upstream's `cycleComponentSupportedClassNormalizationIso` (or `cycleComponentSupportedInjectiveClass_unique`) to get g^*[∞] = [{∞} × ℙ¹] in H²_{{∞} × ℙ¹}; then `forgetSupport_supportedPullback` for `pullbackCoh prod.fst 2 [∞] = [{∞} × ℙ¹]`. Normalization: both sides are read through upstream's orientation-normalized coclass, and probe C equates them with sign + on one chart, so the remaining steps carry no new sign. Change C records the identity in the consumer's note; optional change O1 lands it here.

7b. **Smallest test lemma.** The candidate itself, `HodgeLadder.Tests.supportedPullback_fst_infty_ne_zero`, in the API: `HodgeLadder.Supported.supportedPullback`, `prod.fst`, `HodgeLadder.Tests.p1p1`, `projectiveLine`, `infty`, `p1p1FibreFst`, `map_fst_mem_infty_support_iff`, `coheight_infty`, upstream's `AlgebraicGeometry.ComplexPoint.cycleComponentAnalyticClosedSupport` and `cycleComponentSupportedInjectiveClass`. It exists (this rung) and fails if `supportedPullback` were zero in degree 2 on proper supports, which R6's degree-0 test with support ⊤ left open.

8. **Pin drift.** None. `lakefile.toml` pins upstream `2ead713179628a3c738197d5996f51c8a9c886ac` and Lean `v4.35.0-rc4`; `ba185fc` changes no pin file. Every input was checked at `2ead713`.

9. **Bookkeeping.** Ledger: status `checked`, module `HodgeLadder.Tests.SupportedPullbackTransportP1P1`, the one declaration, contributors `claude-code`, `updated` already `2026-11-28`. The note's claims hold: `simp only [h, map_zero]` in place of `rw`, no heartbeat or recursion option, the lemma chain as written. Roadmap row: correct. `docs/gaps.md`: no general lemma added, no row needed. Missing: the handoff (change A); the conventions status (change B); the consumer's note (change C); the sketch comment (change D).

## Required changes

A. Add `docs/handoffs/2026-11-28-supported-pullback-transport-test.md`:

   ```markdown
   # Handoff 2026-11-28: `supported-pullback-transport-test`

   - Checked: `HodgeLadder/Tests/SupportedPullbackTransportP1P1.lean`, imported from `HodgeLadder.lean`; one declaration, `HodgeLadder.Tests.supportedPullback_fst_infty_ne_zero`, standard axioms only. Issue #308; statement as posted in `docs/sketches/supported-pullback-transport.md`.
   - Result: along pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹ the supported pullback of upstream's `cycleComponentSupportedInjectiveClass projectiveLine infty` to H²_{{∞} × ℙ¹}(ℙ¹ × ℙ¹; ℚ) is nonzero. Positive degree and proper support for the R6 transport.
   - Proof: `transport_supportedPullback` at ⊤, restriction to `p1p1FstChart.source` by `restrict_pullback_eq_chartNormalProjectionCoclass` with `infty_transport_eq_lineAdaptedChart_coclass`, then `p1p1Fst_chartNormalProjectionCoclass_pullback_source_ne_zero`. `simp only [h, map_zero]` in place of `rw` (which hits `maxRecDepth`); no option. Kernel type checking about 21 s.
   - New leaf module; R6's degree-0 test file is unchanged.
   - Red team: `docs/sketches/supported-pullback-transport-test.redteam.md`, pass with changes. Finding 7: the exact identity res(transport(pr₁^*[∞])) = res(transport([{∞} × ℙ¹])) on `p1p1FstChart.source` compiles from the same lemmas, sign +.
   - Next: `fibre-class-pullback` at pr₁ (second chart pair at (∞, [0 : 1]), gluing, upstream uniqueness, `forgetSupport_supportedPullback`); `supported-pullback-functorial`.
   ```

B. `docs/conventions.md`, row "Pullback of cohomology and of cohomology with supports", last column: after "functoriality checked at `2ead713` (red team 2026-11-27, `pullback-functorial`)" insert "; nonvanishing in degree 2 with proper support checked at `2ead713` (`HodgeLadder.Tests.supportedPullback_fst_infty_ne_zero`, rung `supported-pullback-transport-test`, pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, [∞] to H²_{{∞} × ℙ¹}; insensitive to sign; red team 2026-11-28)".

C. `ledger/ladder.json`, entry `fibre-class-pullback`: append to the note " Update 2026-11-28 (red team of supported-pullback-transport-test, finding 7): the exact local identity at pr₁ compiles in scratch, standard axioms, no option: on p1p1FstChart.source, relativeCohomologyMap ℚ (2 * 1) (neighborhoodSupportInclusionPairMap (W := p1p1FstChart.source) (V := ⊤) _ _) of complexSupportInjectiveSectionCohomologyEquiv p1p1 _ ⊤ (2 * 1) (rationalSupportAddEquivSupportedInjectiveHomology p1p1 _ (2 * 1) (supportedPullback prod.fst _ _ _ (2 * 1) [∞])) equals the same of cycleComponentSupportedInjectiveClass p1p1 p1p1FibreFst coheight_p1p1FibreFst, sign +; proof transport_supportedPullback, restrict_pullback_eq_chartNormalProjectionCoclass with infty_transport_eq_lineAdaptedChart_coclass, simp only [ht], p1p1FibreFst_transport_eq_p1p1FstChart_coclass. Full text in docs/sketches/supported-pullback-transport-test.redteam.md."

D. `docs/sketches/supported-pullback-transport.md`, the comment line above the test statement: replace "-- test (HodgeLadder.Tests.SupportedPullbackTransport), with attribute [local instance] p1p1_openParacompactSpace" by "-- test (HodgeLadder.Tests.SupportedPullbackTransportP1P1, a new leaf; checked), with attribute [local instance] p1p1_openParacompactSpace".

## Optional change

O1. Add `restrict_transport_supportedPullback_fst_infty` (finding 7, statement and proof as compiled) to `HodgeLadder/Tests/SupportedPullbackTransportP1P1.lean` after the candidate theorem, with the docstring "**The exact local identity pr₁^*[∞] = [{∞} × ℙ¹] on the product chart.** On `p1p1FstChart.source`, the restriction of the transport of the supported pullback of `[∞]` along pr₁ is the restriction of the transport of `[{∞} × ℙ¹]`. Exact, sign +; a step toward `fibre-class-pullback`.", list it under `Main results`, and add it to the ledger declarations. It turns the test into an equality on one chart at about 10 s of extra elaboration (31 s for the scratch file against the ledger's 21 s). Skip it if the coordinator prefers the consumer rung to own it; change C keeps the text either way.

## What was tried

| Attempt | Result |
|---|---|
| candidate without the in-proof `ParacompactSpace` `have` | fails: instance for opens of ℙ¹(ℂ) not found |
| exact local identity by `rw [p1p1FibreFst_transport_eq_p1p1FstChart_coclass, ← hr]; exact congrArg _ ht` | maximum recursion depth at the `rw` |
| same by `exact (congrArg _ ht).trans (hr.trans …)` | maximum recursion depth at the default; compiles with `maxRecDepth 4000` |
| same by `simp only [ht]; exact hr.trans p1p1FibreFst_transport_eq_p1p1FstChart_coclass.symm` | compiles, no option, standard axioms, about 31 s for the file |
| `python3 tools/check.py --no-build` | accepted; axioms line as in finding 5 |
