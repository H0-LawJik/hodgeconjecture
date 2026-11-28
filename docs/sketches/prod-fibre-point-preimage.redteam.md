# Red team: `prod-fibre-point-preimage`

**Verdict: pass with changes** (R1 to R5 below). The statements are the posted ones, true, non-vacuous and fit ST0 and ST5; the closedness hypothesis `ha` (`hb`) is redundant, since every complex point is closed, and the hypothesis-free forms close in eleven lines (R1).

Candidate: commit `b080b00` on `track/prod-fibre-point-preimage`, modules `HodgeLadder.Fibre.PointPreimage` and `HodgeLadder.Tests.P1p1FibrePreimage`, pin `2ead713` (upstream), Lean `v4.35.0-rc4`. Red team 2026-11-28, scratch under the worktree (deleted).

## Findings

1. **Statement against the note (item 1).** `preimage_fst_closure_underlying` is the text of change 2 of `docs/sketches/smooth-tied-charts.redteam.md`, character for character. `preimage_snd_closure_underlying` is the posted mirror with one extra pair of parentheses around the set element. I checked the parse claim: the unparenthesized literal `closure {(prod.lift (𝟙 X) (…)).left (genericPoint X.left)}` fails at the pin with `unexpected token '}'; expected '|'` (the brace is read as set-builder notation), and the same statement written with `closure (Set.singleton (…))` elaborates against `preimage_snd_closure_underlying` by the bare term. The change is cosmetic.

   Literature: for a morphism X ×_S Y → X and a point x of X, the fibre is Spec κ(x) ×_S Y [Stacks, the section on fibres of morphisms in "Schemes"; tag unverified]. At a ℂ-point κ(x) = ℂ, so the fibre is Y, irreducible when Y is, with generic point the image of η_Y under the section b ↦ (a, b). The Lean statement is the topological form of this: the preimage of the closed set {x} equals the closure of s(η_Y). Field by field: the base is `Spec ↧ℂ`, the product is `X ⨯ Y` in `Over (Spec ↧ℂ)` (row "Complex points of a product and product charts"), the section is `prod.lift (const a) (𝟙 Y)` with `const a = Over.homMk Y.hom ≫ a`, the generic point is Mathlib's `genericPoint Y.left`. All match.

2. **Hypotheses satisfiable and used (item 2).** `[IsIntegral Y.left]` holds for ℙ¹ (instance in `HodgeLadder.Tests.ProjectiveLine`); `ha` holds at `inftyPoint` (`isClosed_inftyPoint_underlying`); the instances `preimage_fst_closure_infty`, `preimage_snd_closure_infty` carry no hypothesis. In the general lemma `preimage_closure_eq_closure_of_isPullback`, each hypothesis is used: `IrreducibleSpace B` for `genericPoint B` and `genericPoint_specializes`; `hx` to rewrite `closure {x} = {x}` and for the closed preimage; `ha` to place `c (genericPoint B)` over `x` for `Scheme.exists_preimage_of_isPullback`, and for `q (s η) = x`. The closedness hypothesis of the general lemma is necessary there: let P be A¹ with one extra isolated point mapped to 0 ∈ X = A¹, q the evident map, S = Spec of the function field and a the generic point; then q⁻¹ closure {η_X} = P, while the closure of the image of the generic fibre is the A¹ component only. So `hx` belongs in the general lemma.

3. **`ha` is redundant in the product statements.** Every complex point of any `X : Over (Spec ↧ℂ)` is closed: `a.left ≫ X.hom = 𝟙` (`Over.w a`), `Spec ℂ` is a one-point scheme, and Mathlib `isClosedImmersion_of_comp_eq_id` (`AlgebraicGeometry/Morphisms/ClosedImmersion.lean:425`, hypothesis `[Subsingleton Y]` only) makes `a.left` a closed immersion, whose range is `{a.underlying}`. Upstream uses the same step in `Other` (`complexPoint_isClosedImmersion`, `Other/AlgebraicGeometry/Cycle/SmoothPair/PointCoclassSection.lean:159`). Closed in scratch:

   ```lean
   theorem probe_isClosed_underlying {X : Over (Spec ↧ℂ)} (a : ComplexPoint X) :
       IsClosed ({a.underlying} : Set X.left) := by
     have : IsClosedImmersion a.left := isClosedImmersion_of_comp_eq_id X.hom a.left (Over.w a)
     convert a.left.isClosedEmbedding.isClosed_range
     ext z
     constructor
     · rintro rfl
       exact ⟨IsLocalRing.closedPoint ℂ, rfl⟩
     · rintro ⟨p, rfl⟩
       obtain rfl := Subsingleton.elim (α := Spec ↧ℂ) p (IsLocalRing.closedPoint ℂ)
       rfl
   ```

   and with it `preimage_fst_closure_underlying a (probe_isClosed_underlying a)` and the snd mirror elaborate with no closedness hypothesis. This contradicts the last bullet of "What I tried" in `docs/sketches/smooth-tied-charts.redteam.md`, which says the bare `Over (Spec ↧ℂ)` does not give closedness; finiteness is unneeded because a ℂ-point has residue field ℂ. The posted statement stays true and checked; R1 adds the stronger hypothesis-free form so that consumers on E × E or any later product skip the side goal, and R4 corrects the earlier claim.

4. **Trivial truth (item 3).** Tried to close the fst statement in under ten lines without the pullback square: `Set.preimage_univ` and `genericPoint_closure` apply only at the generic point, and `closure {a.underlying}` is a singleton; no definition unfolds to `True`, no index type is empty, no `ℕ∞` coercion occurs. The proof needs the pullback square and Mathlib's `Scheme.exists_preimage_of_isPullback`. The conclusion has content at ℙ¹ × ℙ¹ (finding 6).

5. **ST0 fit (attack 2).** ST0 `preimage_cycleComponentAnalyticClosedSupport` (now on `main` as #338, identical to `ff6e75e`) takes `hpre : ⇑g.left ⁻¹' closure {x} = closure {x'}`. In scratch, with ST0 pasted verbatim, `probe_st0 _ _ _ preimage_fst_closure_infty` elaborates at `g = prod.fst : p1p1 ⟶ projectiveLine`, `x = infty`, `x' = p1p1FibreFst`, and `probe_st0 _ _ _ preimage_snd_closure_infty` at `prod.snd`, `x' = p1p1FibreSnd`, with the instance arguments (`IsIntegral`, `Smooth`, `IsProjective` on ℙ¹ and ℙ¹ × ℙ¹) found by inference. For ST5 at a general closed complex point, `⟨_, preimage_fst_closure_underlying a ha⟩ : ∃ x', ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {a.underlying} = closure {x'}` elaborates by unification, so the shape is the one ST5's `hpre` asks for. The statement is about the underlying map of schemes (`⇑(…).left`), which is ST0's input.

6. **Instances genuine, not swapped (attack 3).** `fibreSectionFst = prod.lift constInfty (𝟙 _)` has first component constant at ∞, so its image is {∞} × ℙ¹ = pr₁⁻¹(∞), and `p1p1FibreFst` is its image of `⊤`; the fst test pairs `prod.fst` with `p1p1FibreFst`, the snd test `prod.snd` with `p1p1FibreSnd`. The rewrite by `inftyPoint_underlying` and `exact h` closes each, so the sections and `genericPoint projectiveLine.left = ⊤` agree by definition. Checked in scratch against a swap: `p1p1FibreSnd ∉ ⇑(prod.fst : p1p1 ⟶ projectiveLine).left ⁻¹' closure {infty}` (by `fst_p1p1FibreSnd`, `closure_infty` and `infty_ne_top`, six lines), `p1p1FibreFst ≠ p1p1FibreSnd`, and `closure {p1p1FibreFst} ≠ Set.univ`. A swapped instance would fail to elaborate; the right side is a proper closed subset, so the equality is non-vacuous.

7. **Mathlib equivalents (attack 4).** Mathlib has `Scheme.Hom.range_fiberι : Set.range (f.fiberι y) = f ⁻¹' {y}` (`AlgebraicGeometry/Fiber.lean:92`), over `Spec κ(y)`, and `Scheme.exists_preimage_of_isPullback` (`PullbackCarrier.lean:406`), which the proof uses. Neither states that the preimage is the closure of one point; no lemma about fibres of a pullback over a constant at a closed point is present at the pin. The local general lemma is justified (decision 0011), and the gaps row is in the right category (algebraic geometry) at the right layer: `python3 tools/pinwalk.py` lists the three general declarations at layer 1, above `HodgeLadder.General.ComplexPointProd` at layer 0. R1 adds one declaration to that row.

8. **Checker (item 5).** `lake build` of both modules succeeds; `python3 tools/check.py --no-build` exits 0 (`ACCEPTED: all checks passed`), and each of the eight ledger declarations reports `[Classical.choice, Quot.sound, propext]`. The names in the ledger are the declarations in the two modules, in the namespaces `HodgeLadder.Fibre` and `HodgeLadder.Tests`. No name clashes with `main` (`git grep` for each name on `main` is empty).

9. **Conventions (item 6).** No sign, orientation or scalar enters: the conclusion is an equality of sets of scheme points. Conventions the statement depends on: the product `X ⨯ Y` in `Over (Spec ↧ℂ)` with `prod.fst` the first factor (row "Complex points of a product and product charts"), and the identification of `p1p1FibreFst` with pr₁⁻¹(∞) (row "Point ∞ of ℙ¹ and the fibres of ℙ¹ × ℙ¹"). That row states the identification in prose; this rung checks it (R3). Factor order matters for truth: swapping fst and snd in either test is false (finding 6). Mathlib inputs for the drift list are missing from the register (R2).

10. **Equality first (item 7, 7b).** Both product statements and the general lemma are equalities of sets, proved exactly; no scalar. Smallest test that fails if the statement were trivial: `HodgeLadder.Tests.preimage_fst_closure_infty` together with `HodgeLadder.Tests.coheight_p1p1FibreFst : Order.coheight p1p1FibreFst = (1 : ℕ)` (exists, `P1p1Fibres.lean:388`), which rules out the generic point on the right side. A direct exclusion test, `p1p1FibreSnd ∉ ⇑(prod.fst : p1p1 ⟶ projectiveLine).left ⁻¹' closure {infty}`, does not exist; it closes in six lines (O1).

11. **Pin drift (item 8).** None. The branch base `b1c8bd4` and `main` (`43b5971`) pin upstream `2ead713` and Mathlib `v4.35.0-rc4`; `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` agree. `main` has moved five commits past the base (#335, #337, #338, #339 and a sketch); `HodgeLadder.lean`, `ledger/ladder.json`, `docs/roadmap.md`, `docs/gaps.md` and `docs/conventions.md` need a rebase before merge (O2).

## What I tried that failed or was set aside

- Proving the fst statement from `genericPoint_closure` and `Set.preimage_univ`: applies only at the generic point of X.
- Writing the snd literal without the outer parentheses, with and without a leading space: fails to parse, as the prover reported.
- Dropping `hx` from the general lemma: false (counterexample in finding 2).
- Looking for an upstream statement-closure lemma that complex points are closed: upstream has `cycleComponent_complexPoint_underlying_isClosed` (`Other/AlgebraicGeometry/Cycle/Component/NormalGeometry.lean:41`), for complex points of a cycle component, through `pointEquivClosedPoint`, and `complexPoint_isClosedImmersion` in `Other`; neither gives the closed singleton for a general `X` directly. Mathlib's `isClosedImmersion_of_comp_eq_id` does (finding 3).

## Required changes

R1. In `HodgeLadder/Fibre/PointPreimage.lean`, after `preimage_snd_closure_underlying` and before `end HodgeLadder.Fibre`, add the following (elaborated in scratch inside the module with its current imports; no new import is needed):

```lean
/-- Every complex point of a scheme over `Spec ℂ` is closed: `a.left` is a section of `X.hom` over
the one-point scheme `Spec ℂ`, hence a closed immersion (Mathlib
`isClosedImmersion_of_comp_eq_id`), whose range is `{a.underlying}`. -/
theorem isClosed_singleton_underlying {X : Over (Spec ↧ℂ)} (a : ComplexPoint X) :
    IsClosed ({a.underlying} : Set X.left) := by
  have : IsClosedImmersion a.left := isClosedImmersion_of_comp_eq_id X.hom a.left (Over.w a)
  convert a.left.isClosedEmbedding.isClosed_range
  ext z
  constructor
  · rintro rfl
    exact ⟨IsLocalRing.closedPoint ℂ, rfl⟩
  · rintro ⟨p, rfl⟩
    obtain rfl := Subsingleton.elim (α := Spec ↧ℂ) p (IsLocalRing.closedPoint ℂ)
    rfl

/-- `preimage_fst_closure_underlying` with no closedness hypothesis: the fibre of the first
projection over any complex point `a`. -/
theorem preimage_fst_closure_point {X Y : Over (Spec ↧ℂ)} [IsIntegral Y.left]
    (a : ComplexPoint X) :
    ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {a.underlying} =
      closure {(prod.lift ((Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ a)
        (𝟙 Y)).left (genericPoint Y.left)} :=
  preimage_fst_closure_underlying a (isClosed_singleton_underlying a)

/-- `preimage_snd_closure_underlying` with no closedness hypothesis: the fibre of the second
projection over any complex point `b`. -/
theorem preimage_snd_closure_point {X Y : Over (Spec ↧ℂ)} [IsIntegral X.left]
    (b : ComplexPoint Y) :
    ⇑(prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' closure {b.underlying} =
      closure {((prod.lift (𝟙 X) ((Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec ↧ℂ))) ≫ b)).left
        (genericPoint X.left))} :=
  preimage_snd_closure_underlying b (isClosed_singleton_underlying b)
```

Add the three names to the module docstring's "Main results", replace "a complex point `a` of `X` whose underlying point is closed" in the module docstring by "a complex point `a` of `X` (its underlying point is closed, `isClosed_singleton_underlying`)", and add `HodgeLadder.Fibre.isClosed_singleton_underlying`, `HodgeLadder.Fibre.preimage_fst_closure_point`, `HodgeLadder.Fibre.preimage_snd_closure_point` to the ledger `declarations`. Keep the posted statements as they are.

R2. `docs/conventions.md`, row "Tied chart pair", Fixed-where column: after "`Scheme.Pullback.range_fst`" append "; for `prod-fibre-point-preimage` (red team 2026-11-28): Mathlib `Scheme.exists_preimage_of_isPullback` (`AlgebraicGeometry/PullbackCarrier.lean`), `IsPullback.of_right`, `IsPullback.id_horiz`, `genericPoint_specializes`, `isClosedImmersion_of_comp_eq_id` (`AlgebraicGeometry/Morphisms/ClosedImmersion.lean`), and this repository's `isPullback_prod`".

R3. `docs/conventions.md`, row "Point ∞ of ℙ¹ and the fibres of ℙ¹ × ℙ¹", Choice column: after "`p1p1FibreSnd` of ℙ¹ × {∞} = pr₂⁻¹(∞)" insert " (checked on scheme points: `preimage_fst_closure_infty`, `preimage_snd_closure_infty`, rung `prod-fibre-point-preimage`; a swapped pairing is false, red team 2026-11-28)".

R4. `docs/sketches/smooth-tied-charts.redteam.md`, "What I tried that failed or was set aside", at the end of the bullet beginning "Stating `prod-fibre-point-preimage` without a closedness hypothesis", append: " Correction (red team of `prod-fibre-point-preimage`, 2026-11-28): the hypothesis is redundant. Every complex point of any `X : Over (Spec ↧ℂ)` is closed, since `a.left` is a section of `X.hom` over the one-point `Spec ℂ` and Mathlib `isClosedImmersion_of_comp_eq_id` needs no finiteness; `isClosed_singleton_underlying` and the hypothesis-free forms `preimage_fst_closure_point`, `preimage_snd_closure_point` are in `HodgeLadder.Fibre.PointPreimage`."

R5. Ledger note of `prod-fibre-point-preimage`: append " Red team 2026-11-28 (docs/sketches/prod-fibre-point-preimage.redteam.md): pass with changes; ha and hb are redundant, every complex point being closed (isClosed_singleton_underlying, by Mathlib isClosedImmersion_of_comp_eq_id), and preimage_fst_closure_point, preimage_snd_closure_point state the fibres with no closedness hypothesis; instances checked against a swap." In `docs/gaps.md`, row `HodgeLadder.Fibre.preimage_closure_eq_closure_of_isPullback`, append to the first column ", `isClosed_singleton_underlying` (every complex point of a scheme over `Spec ℂ` is closed)" and to the third column "; upstream `Other` has `complexPoint_isClosedImmersion` and, for cycle components, `cycleComponent_complexPoint_underlying_isClosed`, and the statement closure has neither for a general X".

## Optional

O1. Add to `HodgeLadder/Tests/P1p1FibrePreimage.lean` the exclusion test of finding 6, `p1p1FibreSnd_not_mem_preimage_fst_closure_infty : p1p1FibreSnd ∉ ⇑(prod.fst : p1p1 ⟶ projectiveLine).left ⁻¹' closure {infty}` (six lines: `Set.mem_preimage`, `fst_p1p1FibreSnd`, `closure_infty`, `infty_ne_top`), so a swap of the fibres in a later edit fails the build.

O2. Rebase the branch on `main` before merge (finding 11); no declaration names clash.
