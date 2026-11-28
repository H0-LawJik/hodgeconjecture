# Red team: `supported-pullback-transport` (R6, closing step of the supported-pullback transport, issue #235)

Verdict: **pass with changes**

Date 2026-11-28. Candidate: WIP commit `7bb2c99` on `track/supported-pullback-transport`, `HodgeLadder/Supported/PullbackTransport.lean` (203 lines, namespace `HodgeLadder.Supported`), root-imported; ledger, roadmap and handoff not yet edited. Short pass: the R4 red team compiled the three statements in scratch (`docs/sketches/supported-pullback-section.redteam.md`, change H), so this pass covers what changed since change H, the heartbeat options, non-vacuity and the bookkeeping.

Read: `python3 tools/next.py supported-pullback-transport`; the ledger entries of this rung, of `supported-pullback-transport-test` and of the consumers `supported-pullback-functorial` and `fibre-class-pullback`; `docs/sketches/supported-pullback-transport.md` (statement block, R6 row, kill criteria, signs table); change H and findings 3, 4, 11 of the R4 red team; `docs/conventions.md` rows "Pair spellings of (X, X ∖ Z)" and "Pullback of cohomology and of cohomology with supports"; `docs/references.md` (`Bredon1997`, `Iversen1986`, `Hatcher2002`); upstream `relativeDualCochainCohomologyEquiv_naturality` (`Lemmas/AlgebraicTopology/Singular/RelativeCochainConeNaturality.lean:108`); `neighborhoodSupportPullbackPairMap` and `restrict_pullback_eq_chartNormalProjectionCoclass` (`HodgeLadder/Local/ClassPullback.lean`).

Scratch: `.redteam-r6-scratch/` in the worktree, fourteen Lean files compiled with `lake env lean` against the branch build; deleted at the end. Nothing under `.lake/packages` touched.

The kill criteria do not fire: no sign or scalar (finding 4), 44 to 65 s of kernel type checking for the file (finding 3, below 600 s), and R1 to R6 total 1409 lines (below 1500).

## Findings

1. **Statements against the sketch, the ledger and change H.** A whitespace-insensitive diff of the file against change H (helpers renamed: `pair_square` to `topPairIso_hom_comp_openPairPullback`, `cls_relPullback` to `mapHomologyIso_cls_relPullback`, `transport_eq_inv` to `transport_eq_supportedEquivPair`) shows four differences: the module header, docstrings and `namespace` lines; `open … HodgeLadder.Cup` without `HodgeLadder.Supported` (the file sits inside that namespace); line breaks; and the `set_option maxHeartbeats 1000000 in` on `supportedEquivPair_supportedPullback` dropped. Statements and proofs are otherwise change H's text. Against the sketch's statement block and the ledger note:
   - `supportedEquivPair_supportedPullback`: same binders `(g) (Z) (Z') (hZ : ⇑(Point.continuousMap g) ⁻¹' Z ⊆ Z') (n) (α : H_[Z]^n(X; ℚ))`, instances `IsIntegral`, `Smooth`, `T2Space`, open-paracompact on both X and X'; the map of pairs is `TopPair.ofSubsetHom (pointMap g) (fun _ ha => compl_le_of_preimage_subset g Z Z' hZ ha)`, from the X'-pair to the X-pair, so `relativeCohomologyMap` runs from H(X, X ∖ Z) to H(X', X' ∖ Z'), the direction of g^*. Matches the ledger's "Statement:" text verbatim.
   - `singular_pullbackCoh`: `rationalCohomologyAddEquivSingularCohomology X' n (pullbackCoh g n β) = cohomologyMap ℚ n (pointMap g) (rationalCohomologyAddEquivSingularCohomology X n β)`, the sketch's text and the ledger's "Ψ_{X'} (pullbackCoh g n β) = cohomologyMap ℚ n (pointMap g) (Ψ_X β)".
   - `transport_supportedPullback`: `[IsProjective X.hom] [IsProjective X'.hom]`, `complexSupportInjectiveSectionCohomologyEquiv … ⊤ n` on both sides, the map `neighborhoodSupportPullbackPairMap (Point.map g) (Point.continuous_map _) (W' := ((⊤ : Opens (ComplexPoint X')) : Set _)) (W := ((⊤ : Opens (ComplexPoint X)) : Set _)) (fun _ _ => trivial) (fun _ _ h => hZ h)`. Positionally the fourth argument is `hWW : Set.MapsTo f W' W` and the fifth `hSS : ∀ y ∈ W', f y ∈ S → y ∈ S'`, so W′ = ⊤ on the source X', W = ⊤ on X, `hWW := fun _ _ => trivial`, as the ledger note asks. This is the `(hVV, hSS)` slot of `restrict_pullback_eq_chartNormalProjectionCoclass` at V = V′ = ⊤, so that lemma applies by term, as the red team of `local-class-pullback-submersion` (finding 11) required.
   The only binder-order difference from the sketch: `g` comes before the instance block (it is a section `variable`), where the sketch writes it after. Instances are found by unification either way; no consumer is stated yet that passes them positionally.

2. **Literature.** The statement is naturality of the comparison H^n_Z(X; ℚ) ≅ H^n(X, X ∖ Z; ℚ) under continuous maps, for the comparison computed by the sheafified singular-cochain resolution of the constant sheaf [`Bredon1997`, ch. III; `Iversen1986`; sections unverified], with relative singular pullback along the map of pairs [`Hatcher2002`; section unverified for this use]. The left side uses this ladder's definitions (`supportedPullback`, the Ext-level g^* of rung `supported-class-pullback`; `supportedEquivPair`, rung `supported-pair-forget`), the right side upstream's `relativeCohomologyMap` and `cohomologyMap`. Field by field: support condition g⁻¹Z ⊆ Z′ (the literature's for the pullback of supported classes to be defined); coefficient ℚ on both sides; same degree n; the map of pairs is y ↦ g(y) on points (finding 1, `rfl`). No definition in the statement unfolds to something other than what its name says.

3. **The heartbeat options are needed for the proofs as written, and can be dropped with two rewritten proofs.** Scratch, each variant compiled against the branch build:

   | Variant | Result |
   |---|---|
   | both `maxHeartbeats 1000000` removed | timeout at `isDefEq` (200000) in `transport_eq_supportedEquivPair` (the `rw [… ← relativeCohomologyMap_comp, Iso.inv_hom_id …]` chain) and in `transport_supportedPullback` (the first rewrite, `transport_eq_supportedEquivPair (Y := X') Z'`) |
   | both at 400000 | the same two timeouts at 400000 |
   | removed on `transport_eq_supportedEquivPair` only | timeout there; `transport_supportedPullback` at 1000000 compiles, `sorryAx` through the helper |
   | `transport_eq_supportedEquivPair` by `congrArg` of `Iso.inv_hom_id`, `simp only … at e`, `LinearMap.congr_fun` (the pattern of `supportedEquivPair_eq_transport` in `Cup/SupportedPairForget.lean`), no option | compiles |
   | `transport_supportedPullback` by `refine (transport_eq_supportedEquivPair …).trans ?_` then the same `rw` chain, no option | timeout at `← hp` |
   | the same with the left side rewritten inside a `have … at e1`, then `refine e1.trans ?_` | timeout at `refine` |
   | `rw [← hp, relativeCohomologyMap_comp …]` first, then rewriting back with `← supportedEquivPair_eq_transport`, no option | timeout at the first rewrite |
   | `congrArg` of `hp`, `simp only [relativeCohomologyMap_comp] at e`, `refine (transport_eq_supportedEquivPair …).trans ?_`, `rw` of the two singular-side lemmas, `exact LinearMap.congr_fun e _`, no option | compiles |

   The two working proofs together with no heartbeat option anywhere in the file: no error, no warning, standard axioms, 44.1 s kernel type checking and 10.9 s tactic execution under `-Dprofiler=true` (the candidate as committed: 65.3 s and 29.7 s, run beside another job). The cost in the candidate comes from `rw` building motives over `relativeCohomologyMap` at `respectTransparency false`; rewriting an equation of linear maps and applying it by `LinearMap.congr_fun` avoids the motive. Change A replaces the two proofs. The options would be acceptable as a fallback: a set option adds no axiom, and the ladder carries others. The rewrite runs faster and removes the only heartbeat raise on the route.

4. **No sign, no scalar.** The file contains no `neg`, `smul`, `-1` or `•`. The proof is a chain of equalities of maps: R5's `supportedEquivPair_of_named` on X and X′ (no sign, its red team), R3's `supportedPullback_named` and R4's `pullbackCocycle_supCocycle` (exact), upstream's `relativeDualCochainCohomologyEquiv_naturality` (read at the pin: `extendHomologyIso_hom_naturality` of the linear dual of the chain map, no sign), `relativeCohomologyMap_comp` and `_id` (contravariant composition, exact), `topPairIso_hom_comp_openPairPullback` and the in-proof `hp` (both `Arrow.Hom.ext` and `rfl` on points), `supportedEquivPair_eq_transport` and `forgetRel_*` (rung `supported-pair-forget`, exact). Each theorem is an identity, proved exactly; with the nonzero instance of finding 6, the variant with a factor −1 is false in degree zero (the groups are ℚ-vector spaces), and the degree-2 test excludes a twist (−1)^n once checked.

5. **No trivial truth; hypotheses used.** The conclusions are equalities in `RelativeCohomology ℚ … n` and `SingularCohomology`, ℚ-modules; no `Prop` unfolds to `True`, no `ℕ∞` coercion, no empty index. `hZ` enters the pair map, `supportedPullback` and `openPairPullback`; T2 and open paracompactness enter `supportedEquivPair` and `rationalCohomologyAddEquivSingularCohomology`; `IsProjective` enters `complexSupportInjectiveSectionCohomologyEquiv` and `supportedEquivPair_eq_transport`. A ten-line proof would need both sides to vanish or the two pair maps to act equally for a reason unrelated to g; finding 6 gives a nonzero right side, and `relativeCohomologyMap` along `ofSubsetHom (pointMap g)` depends on g. I found no shortcut.

6. **Non-vacuity.** The theorems hold at α = 0 as 0 = 0. Degree zero, support ⊤: scratch `FinalTest.lean` (standard axioms) proves that along pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹ some α ∈ H^0_⊤(ℙ¹; ℚ) has `relativeCohomologyMap ℚ 0 (ofSubsetHom (pointMap pr₁) _) (supportedEquivPair ℙ¹ ⊤ 0 α) ≠ 0`, by rewriting with `supportedEquivPair_supportedPullback` backwards and the injectivity of `supportedEquivPair` on `supportedPullback_prodFst_ne_zero`. It needs `set_option maxRecDepth 4000` (`map_zero` at the `RelativeCohomology` target hits the default depth; `AddEquivClass.map_ne_zero_iff` hits it too). Change B adds it. Positive degree and proper support stay with `supported-pullback-transport-test` (finding 7).

7. **The test rung is posted and ready.** `supported-pullback-transport-test` (open, kind `test`) depends on this rung and on `local-class-pullback-submersion-p1p1` (checked). With this rung checked, every dependency is checked. Its statement is in the sketch (`supportedPullback_fst_infty_ne_zero`, the `-- test` block): scratch `TestStmt.lean` elaborates it with `sorry` against the branch build in 10 s, importing `HodgeLadder.Supported.PullbackTransport`, `HodgeLadder.Tests.P1p1FstPullback`, `HodgeLadder.Tests.SupportedPullback`, with `attribute [local instance] p1p1_openParacompactSpace`. The inputs the sketch names exist at the branch: `map_fst_mem_infty_support_iff`, `infty_transport_eq_lineAdaptedChart_coclass`, `p1p1Fst_chartNormalProjectionCoclass_pullback_source_ne_zero` (`Tests/P1p1FstPullback.lean`), `inclusion_comp_pullbackPairMap` (`Local/ClassPullback.lean`), `coheight_infty`, `p1p1FibreFst`. Its ledger entry has `module: null` and no statement spelling; change C puts both in. `supported-pullback-functorial` (depends on `supported-class-pullback` and this rung) also has every dependency checked after this rung.

8. **Smallest test lemma.** Change B's `HodgeLadder.Tests.relativeCohomologyMap_prodFst_supportedEquivPair_ne_zero`, in the API: `prod.fst`, `p1p1`, `projectiveLine`, `smooth_p1p1`, `p1p1_openParacompactSpace` (`HodgeLadder.Tests`), `HodgeLadder.Tests.supportedPullback_prodFst_ne_zero`, `HodgeLadder.Supported.supportedEquivPair_supportedPullback`, `HodgeLadder.Cup.supportedEquivPair`, upstream's `AlgebraicTopology.Singular.relativeCohomologyMap`, `TopPair.ofSubsetHom`. It does not exist yet. It would fail if the right side were identically zero.

9. **Checker.** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`. The ledger names no declaration of this rung yet, so the axiom scan does not cover it; scratch `#print axioms` on the built module gives `[propext, Classical.choice, Quot.sound]` for all six declarations, and for the three main theorems and the test under changes A and B. Recheck after change C names them.

10. **Gaps.** The three helpers are statements about this ladder's objects (`openPairPullback`, `relPullback`, `supportedEquivPair`) at varieties over Spec ℂ; none shadows a Mathlib or upstream area, so no "General lemmas kept local" row. `transport_eq_supportedEquivPair` is the inverse reading of `supportedEquivPair_eq_transport` (`Cup/SupportedPairForget.lean`). Known weaknesses: the `Supported.PullbackSection` row says "A leaf until R6"; it now has one importer. With change A no heartbeat line is needed; change E gives the fallback line if change A fails on rebuild.

11. **Conventions.** Used: the pair spellings (1) `TopPair.ofSubset` and (3) `openInclusionPair … (Opens.infLELeft ⊤ Z.compl)` related by `topPairIso`, and (1) and (4) `neighborhoodSupportComplementPair ⊤ Z` related by `ofSubsetIsoNeighborhoodTop`, each the identity on points (row "Pair spellings"); the pullback of cohomology with supports (row "Pullback of cohomology and of cohomology with supports"), whose status column says the agreement with `relativeCohomologyMap` and `cohomologyMap` is open at this rung; upstream's contravariant `relativeCohomologyMap` with Mathlib's diagrammatic `≫` (`relativeCohomologyMap_comp`: (f ≫ h)^* = f^* ∘ h^*). All three theorems are equalities, so their truth depends on each. Each matches the definitions it is stated against, checked in Lean by `rfl` on points where it matters. No new row; change D appends to two rows.

12. **Pin drift.** None: the branch base `2ca5696` and `main` (`99f6888`) have the same `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. `main` has moved on `ledger/ladder.json`, `docs/roadmap.md` and other docs since the base; the pull request needs a rebase or merge of the ledger. None of the six names occurs on `main`.

## Required changes

A. In `HodgeLadder/Supported/PullbackTransport.lean`, delete both `set_option maxHeartbeats 1000000 in` lines and replace two proofs (scratch-compiled as a whole file, no error, no warning, standard axioms, 44 s kernel type checking).

   Proof of `transport_eq_supportedEquivPair`:

   ```lean
     rw [supportedEquivPair_eq_transport]
     have e := congrArg (fun f => relativeCohomologyMap ℚ n f)
       (Iso.inv_hom_id (ofSubsetIsoNeighborhoodTop W))
     simp only [relativeCohomologyMap_comp, relativeCohomologyMap_id] at e
     exact (LinearMap.congr_fun e _).symm
   ```

   Proof of `transport_supportedPullback`, after the `have hp … := by apply MorphismProperty.Arrow.Hom.ext <;> ext y <;> rfl` block (keep that block):

   ```lean
     have e := congrArg (fun f => relativeCohomologyMap ℚ n f) hp
     simp only [relativeCohomologyMap_comp] at e
     refine (transport_eq_supportedEquivPair (Y := X') Z' n _).trans ?_
     rw [supportedEquivPair_supportedPullback, supportedEquivPair_eq_transport X Z n α]
     exact LinearMap.congr_fun e _
   ```

   Keep `backward.isDefEq.respectTransparency false` and `linter.auxLemma false` (not tested for removal). If a rebuild fails without the options, restore the candidate's proofs with both options and use change E's fallback line.

B. Add `HodgeLadder/Tests/SupportedPullbackTransport.lean` (scratch-compiled, standard axioms; the degree-2 test of `supported-pullback-transport-test` can later go in the same module, which the sketch names) and `public import HodgeLadder.Tests.SupportedPullbackTransport` in `HodgeLadder.lean` after `public import HodgeLadder.Supported.PullbackTransport`:

   ```lean
   module

   public import HodgeLadder.Supported.PullbackTransport
   public import HodgeLadder.Tests.SupportedPullback

   /-!
   # A nonzero instance of the supported pullback through the singular comparison

   Rung `supported-pullback-transport`. `supportedEquivPair_supportedPullback` holds at `α = 0` as
   `0 = 0`, so it needs a nonzero instance. Along pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, with support the whole
   space, in degree zero, the right side `relativeCohomologyMap` of the singular class of some `α`
   is nonzero: the left side is `supportedEquivPair` (an equivalence) of the nonzero supported
   pullback of `supportedPullback_prodFst_ne_zero`. Positive degrees and proper supports are rung
   `supported-pullback-transport-test`.

   ## Main results

   * `HodgeLadder.Tests.relativeCohomologyMap_prodFst_supportedEquivPair_ne_zero`
   -/

   @[expose] public noncomputable section

   open CategoryTheory Limits TopologicalSpace AlgebraicGeometry ComplexPoint
     AlgebraicTopology.Singular
   open HodgeLadder.Cup HodgeLadder.Supported

   namespace HodgeLadder.Tests

   /-- Upstream's `openParacompactSpace` on ℙ¹, as a local instance for the test below. -/
   local instance projectiveLine_openParacompactSpace_transport :
       ∀ U : Opens (ComplexPoint projectiveLine), ParacompactSpace U :=
     openParacompactSpace projectiveLine

   attribute [local instance] p1p1_openParacompactSpace in
   set_option maxRecDepth 4000 in
   set_option backward.isDefEq.respectTransparency false in
   /-- **Non-vacuity of `supportedEquivPair_supportedPullback`**: along pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, with
   support the whole space, some `α` in degree zero has nonzero image under `relativeCohomologyMap`
   of the map of pairs given by pr₁, applied to its singular class. -/
   theorem relativeCohomologyMap_prodFst_supportedEquivPair_ne_zero :
       ∃ α : H_[⊤]^0(projectiveLine; ℚ),
         relativeCohomologyMap ℚ 0
           (TopPair.ofSubsetHom (pointMap (prod.fst : p1p1 ⟶ projectiveLine))
             (fun _ ha => compl_le_of_preimage_subset (prod.fst : p1p1 ⟶ projectiveLine) ⊤ ⊤
               (Set.subset_univ _) ha))
           (supportedEquivPair projectiveLine ⊤ 0 α) ≠ 0 := by
     have : Smooth p1p1.hom := smooth_p1p1
     obtain ⟨α, hα⟩ := supportedPullback_prodFst_ne_zero
     refine ⟨α, ?_⟩
     rw [← supportedEquivPair_supportedPullback _ ⊤ ⊤ (Set.subset_univ _)]
     intro h
     exact hα ((supportedEquivPair p1p1 ⊤ 0).injective (h.trans (map_zero _).symm))

   end HodgeLadder.Tests

   end
   ```

C. `ledger/ladder.json`.
   - Entry `supported-pullback-transport`: `status` `checked`; `module` `HodgeLadder.Supported.PullbackTransport`; `declarations` `HodgeLadder.Supported.supportedEquivPair_supportedPullback`, `HodgeLadder.Supported.singular_pullbackCoh`, `HodgeLadder.Supported.transport_supportedPullback`, `HodgeLadder.Supported.topPairIso_hom_comp_openPairPullback`, `HodgeLadder.Supported.mapHomologyIso_cls_relPullback`, `HodgeLadder.Supported.transport_eq_supportedEquivPair`, `HodgeLadder.Tests.relativeCohomologyMap_prodFst_supportedEquivPair_ne_zero`; `depends_on` unchanged; `contributors` `["claude-code"]`; `note` replaced by: "Checked 2026-11-28. Sketch: docs/sketches/supported-pullback-transport.md (sub-rung R6, closing step), statements as posted. For g : X' ⟶ X over Spec ℂ, integral, smooth, T2 and paracompact on opens, closed Z, Z' with g⁻¹ Z ⊆ Z' and α ∈ H^n_Z(X; ℚ): supportedEquivPair X' Z' n (supportedPullback g Z Z' hZ n α) = relativeCohomologyMap ℚ n (TopPair.ofSubsetHom (pointMap g) _) (supportedEquivPair X Z n α); the absolute case singular_pullbackCoh (Ψ_{X'} ∘ pullbackCoh g n = cohomologyMap ℚ n (pointMap g) ∘ Ψ_X); for projective X, X', transport_supportedPullback through complexSupportInjectiveSectionCohomologyEquiv at ⊤ on both sides along neighborhoodSupportPullbackPairMap (Point.map g) at W′ = W = ⊤, the form restrict_pullback_eq_chartNormalProjectionCoclass takes by term. Exact, no sign, no scalar: R3 names g^*α by pullbackCocycle, R4 rewrites it to supCocycle (rawMap (relPullback x)), R5 reads both named classes as singular classes, upstream's relativeDualCochainCohomologyEquiv_naturality and the pair maps agreeing by rfl on points close it. Non-vacuity: relativeCohomologyMap_prodFst_supportedEquivPair_ne_zero (pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, support ⊤, degree 0); positive degree and proper support are supported-pullback-transport-test. No heartbeat option; kernel type checking about 44 s for the file. Red team docs/sketches/supported-pullback-transport.redteam.md."
   - Entry `supported-pullback-transport-test`: `module` `HodgeLadder.Tests.SupportedPullbackTransport`; append to the note: "Update 2026-11-28: all dependencies checked. Statement (elaborates at 2ead713 with sorry, red team of supported-pullback-transport, finding 7): theorem supportedPullback_fst_infty_ne_zero : supportedPullback (prod.fst : p1p1 ⟶ projectiveLine) (cycleComponentAnalyticClosedSupport projectiveLine infty) (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst) (fun z hz => (map_fst_mem_infty_support_iff z).mp hz) (2 * 1) (cycleComponentSupportedInjectiveClass projectiveLine infty (by rw [Nat.cast_one]; exact coheight_infty)) ≠ 0, in namespace HodgeLadder.Tests with attribute [local instance] p1p1_openParacompactSpace, importing HodgeLadder.Supported.PullbackTransport, HodgeLadder.Tests.P1p1FstPullback and HodgeLadder.Tests.SupportedPullback. Proof route in the sketch: transport_supportedPullback, restrict to the two chart sources (inclusion_comp_pullbackPairMap), infty_transport_eq_lineAdaptedChart_coclass, p1p1Fst_chartNormalProjectionCoclass_pullback_source_ne_zero."
   - Entry `supported-pullback-functorial`: append to the note: "Update 2026-11-28: all dependencies checked (supported-pullback-transport)."
   - Bump `updated` to `2026-11-28` if it has moved.

D. `docs/conventions.md`.
   - Row "Pair spellings of (X, X ∖ Z)", convention column: after "… by `Arrow.Hom.ext` and `rfl` (red team `supported-pullback-section`, scratch)." append "Checked as `topPairIso_hom_comp_openPairPullback` (rung `supported-pullback-transport`); in spelling (4) at ⊤, `(ofSubsetIsoNeighborhoodTop Z').inv ≫ TopPair.ofSubsetHom (pointMap g) _ ≫ (ofSubsetIsoNeighborhoodTop Z).hom = neighborhoodSupportPullbackPairMap (Point.map g) _ (W' := ⊤) (W := ⊤) _ _`, by the same `rfl` (inside `transport_supportedPullback`)."
   - Row "Pullback of cohomology and of cohomology with supports", status column: replace "agreement with `relativeCohomologyMap` and `cohomologyMap` on singular cohomology open (rung `supported-pullback-transport`)" by "agreement with `relativeCohomologyMap` and `cohomologyMap` on singular cohomology checked at `2ead713` (`supportedEquivPair_supportedPullback`, `singular_pullbackCoh`, `transport_supportedPullback`, rung `supported-pullback-transport`, exact, no sign; red team 2026-11-28, `docs/sketches/supported-pullback-transport.redteam.md`)".

E. `docs/gaps.md`, "Known weaknesses": in the `HodgeLadder.Supported.PullbackSection` row, replace "A leaf until R6; accepted" by "Imported by `Supported.PullbackTransport` only; accepted". No new row with change A. Fallback, only if change A fails on rebuild and the candidate's options return: "| `HodgeLadder.Supported.PullbackTransport` raises `maxHeartbeats` to 1000000 on `transport_eq_supportedEquivPair` and `transport_supportedPullback`; both time out at 200000 and at 400000 (`isDefEq` in `rw` over `relativeCohomologyMap` at `respectTransparency false`; red team 2026-11-28, finding 3) | A pin bump that slows `isDefEq` can push them past the raised limit | 2026-11-28 |". No "General lemmas kept local" row (finding 10).

F. `docs/roadmap.md`: replace the `supported-pullback-transport` row by "| `supported-pullback-transport` | foundation | checked | `supported-class-pullback`, `supported-pair-forget`, `supported-pullback-named`, `supported-pullback-section`, `supported-pair-named` | the supported pullback through the singular comparison is `relativeCohomologyMap` along the map of pairs given by g, with the absolute case and upstream's transport at ⊤, exact, no sign (sketch R6; `HodgeLadder.Supported.PullbackTransport`, nonzero test on pr₁ in degree 0) |". The `supported-pullback-transport-test` row stays open.

## What I tried

| Attempt | Result |
|---|---|
| diff of the file against change H, helper names mapped | statements and proofs identical; main theorem's heartbeat option dropped; namespace and docstrings added |
| file with both heartbeat options removed | two timeouts at 200000 (`transport_eq_supportedEquivPair`, `transport_supportedPullback`); the other four declarations compile |
| both options at 400000 | the same two timeouts |
| option removed on the helper only | helper times out; the main transport form compiles at 1000000 on top of a `sorry` helper |
| helper by `congrArg` of `Iso.inv_hom_id` and `LinearMap.congr_fun`, no option | compiles |
| transport form, three `rw`-based variants without the option (`refine … .trans` first; left side rewritten in a hypothesis; `← hp` first) | each times out at a `rw` or the `refine` |
| transport form by `congrArg` of `hp` and `LinearMap.congr_fun`, no option | compiles; whole file 44.1 s kernel, 10.9 s tactic, no warning |
| candidate as committed, profiler | compiles; 65.3 s kernel, 29.7 s tactic, standard axioms |
| degree-zero test with `map_eq_zero_iff`, with `AddEquivClass.map_ne_zero_iff`, with `symm_apply_apply` | maximum recursion depth at the default; `injective` and `map_zero` with `maxRecDepth 4000` compiles |
| `supported-pullback-transport-test` statement from the sketch, with `sorry` | elaborates in 10 s |
| sign search in the file and in upstream's `relativeDualCochainCohomologyEquiv_naturality` | none |
