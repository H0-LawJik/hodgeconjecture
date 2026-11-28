# Red team: `cycle-component-lift` (checked-rung pass)

Verdict: **pass with changes** (three required changes, listed at the end with exact text; three options; no statement is weakened or strengthened).

Candidate: WIP commit `5db764e` on `track/cycle-component-lift` (branch point `b1c8bd4`), module `HodgeLadder.General.CycleComponentLift`, upstream pin `2ead713` in `lakefile.toml` on the branch and on `main` (`1e087e6`). Short pass, 2026-11-28. Probes in a private scratch directory under the worktree (`Probe.lean`, `Nonreduced.lean`, `U.lean`), all elaborating at the pin, deleted at the end of the pass.

## Findings

1. **Literature statement (item 1).** The universal property of the reduced induced closed subscheme [`Stacks`, Schemes, "reduced induced scheme structure"; tag unverified]: for a closed subset T ⊆ X with reduced induced structure Z → X and a morphism f : Y → X with Y reduced and f(Y) ⊆ T, f factors uniquely through Z. Field by field against `exists_lift_cycleComponentι {W T : Scheme} [IsReduced W] (f : W ⟶ T) (t : T) (h : Set.range f ⊆ closure {t}) : ∃ l, l ≫ cycleComponentι T t = f`:

   | Literature | Lean |
   |---|---|
   | X, closed T ⊆ X | `T : Scheme`, the closed set `closure {t}` (the case of an irreducible closed set, all ST3 needs) |
   | Z, reduced induced structure on T | upstream `cycleComponent T t`, the subscheme of `vanishingIdeal ⟨closure {t}, isClosed_closure⟩` (`Definitions/AlgebraicGeometry/Cycle/Support.lean:47`), with instance `IsReduced (cycleComponent X x)` proved there from radicality of `PrimeSpectrum.vanishingIdeal` (line 63) |
   | Y reduced | `[IsReduced W]` |
   | f(Y) ⊆ T | `Set.range f ⊆ closure {t}` |
   | f factors through Z | `∃ l, l ≫ cycleComponentι T t = f` |
   | uniquely | not stated; it follows from `Mono (cycleComponentι T t)`, which is inferred at the pin (used in the probe of finding 3) |

   The vanishing ideal of a closed set is the largest ideal sheaf with that support, so `cycleComponent` is the reduced induced structure; the upstream docstring says so and the `IsReduced` instance checks it. The corollary `exists_cycleComponent_lift` is the sketch's original ST1 form. Uniqueness is omitted and no consumer needs it in the statement (option O2).

2. **Hypotheses satisfiable (item 2).** `f := cycleComponentι T t` itself, with `range_cycleComponentι`. The three ST3 lifts elaborate against these names at the pin (types plus the range proofs, scratch `Probe.lean`):
   - q : Z′ ⟶ Z from `exists_cycleComponent_lift _ x' x (by rw [← hpre]; exact Set.image_preimage_subset _ _)`, for `hpre : ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {x} = closure {x'}`.
   - σ : `cycleComponent X.left x ⟶ cycleComponent (X ⨯ Y).left x'` from `exists_lift_cycleComponentι g x' hg`, with `g := (prod.lift ι' c).left` in `Over (Spec ↧ℂ)` (`ι' := Over.homMk (cycleComponentι X.left x)` on `Over.mk (cycleComponentι X.left x ≫ X.hom)`, `c := Over.homMk (_.hom ≫ b.left)` for a complex point `b` of `Y`, the `w` obligation by `simp` with `Over.w b`); `hg` by `Over.comp_left`, `prod.lift_fst`, `range_cycleComponentι` and `hpre`, six lines.
   - the complex point lift `Spec ↧ℂ ⟶ cycleComponent X.left x` of `a.left` for `a : ComplexPoint X`. Instance inference does not find `IsReduced (Over.mk (𝟙 (Spec ↧ℂ))).left`, the syntactic source of `a.left`; `inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ)))` supplies it. The range hypothesis follows from `a.underlying ∈ closure {x}` in four lines: every point of the source is `IsLocalRing.closedPoint ℂ` (`@Subsingleton.elim (PrimeSpectrum ℂ) inferInstance`), and `exact ha` closes the goal by definitional unfolding of `Point.underlying`.

   ST3 is served as stated. The instance gap is a note for the ST3 prover (option O3).

3. **Trivial truth and the reduced hypothesis (item 3).** The conclusion would be trivial if `cycleComponentι T t` were an isomorphism whenever its range is everything, which would happen if upstream's structure were not the reduced one. It is the reduced one, and `[IsReduced W]` is necessary: on T = Spec ℂ[ε] (`DualNumber ℂ`) the identity has range in the closure of the only point, and a lift l with l ≫ ι = 𝟙 makes ι split epi and mono, hence an isomorphism, so T would be reduced and ε = 0. This elaborates at the pin with standard tactics (scratch `Nonreduced.lean`, 41 lines; every prime of ℂ[ε] is {x | fst x = 0}, so `PrimeSpectrum (DualNumber ℂ)` is a subsingleton):

   ```lean
   example : ∃ (T : Scheme.{0}) (t : T), Set.range (𝟙 T : T ⟶ T) ⊆ closure {t} ∧
       ¬ ∃ l : T ⟶ cycleComponent T t, l ≫ cycleComponentι T t = 𝟙 T
   ```

   The proof of `vanishingIdeal_le_ker_of_range_subset` uses reducedness exactly once, through `eq_zero_of_basicOpen_eq_bot`; every hypothesis is used. No `True`, no `ℕ∞`, no empty index type.

4. **Interface axioms (item 4).** None; the rung is a foundation lemma with no structure.

5. **Checker (item 5).** `lake build HodgeLadder.General.CycleComponentLift` succeeds; `python3 tools/check.py --no-build` exits with "ACCEPTED: all checks passed", and the three declarations the ledger names, `HodgeLadder.exists_lift_cycleComponentι`, `HodgeLadder.exists_cycleComponent_lift`, `HodgeLadder.vanishingIdeal_le_ker_of_range_subset`, each print `[Classical.choice, Quot.sound, propext]`. They are the ledger's declarations, universe polymorphic (`Scheme.{u_1}`), with the types quoted in the ledger note.

6. **Conventions (item 6).** No sign and no scalar. The one convention the statement depends on is that `cycleComponent` carries the reduced induced structure of the vanishing ideal, already recorded in `docs/conventions.md` row "Cycle components: scheme points, coheight, complex supports, smooth locus"; that row does not yet name this rung or upstream `range_cycleComponentι` (`Lemmas/AlgebraicGeometry/Cycle/Support.lean:45`), which the corollary uses. The truth of the statement depends on the reduced structure (finding 3), and is insensitive to every orientation and sign convention of the register. Change 2. Mathlib inputs for the drift list: `IsClosedImmersion.lift`, `IsClosedImmersion.lift_fac`, `Scheme.IdealSheafData.ker_subschemeι` (already listed in row "Tied chart pair"), `Scheme.IdealSheafData.le_ofIdeals_iff`, `vanishingIdeal_ideal`, `eq_zero_of_basicOpen_eq_bot`, `IsAffineOpen.range_fromSpec`, `IsAffineOpen.fromSpec_preimage_basicOpen`.

7. **Equality first (item 7).** The rung is a factorization; its commuting equation `l ≫ cycleComponentι T t = f` is exact. The kernel step is an inclusion; the equality it is a step toward is `f.ker = vanishingIdeal (closure (range f))`, which exists as `HodgeLadder.Tests.ker_eq_vanishingIdeal_of_isReduced` (layer 8). ST3 is itself an inclusion stepping toward `fibre-class-pullback-prod` (ST5), posted.

7b. **Non-vacuity.** The smallest test that would fail if the lift were trivially true is the counterexample of finding 3, stated through `cycleComponent` and `cycleComponentι`. It does not exist in the tree (option O1). The upstream instance `IsReduced (cycleComponent X x)` and the rung's own consumer ST3 carry the content in the meantime.

8. **Pin drift (item 8).** None: branch and `main` share pin `2ead713` (`git diff main -- lakefile.toml lake-manifest.json` is empty). `main` has moved from `b1c8bd4` to `1e087e6` since the branch point; no declaration named `exists_lift_cycleComponentι`, `exists_cycleComponent_lift` or `vanishingIdeal_le_ker_of_range_subset` appears on `main`. `git merge-tree` reports content conflicts in `HodgeLadder.lean` and `docs/roadmap.md` (both append-only edits) and clean merges of `docs/gaps.md` and `ledger/ladder.json`. Change 3.

9. **Mathlib equivalents and the Tests overlap (attacks 3, 4).** Mathlib at the pin has no lifting lemma for reduced sources through a reduced induced subscheme (searched `AlgebraicGeometry/` for `IsReduced` with `lift`, `reducedInduced`, `toImage`; the only hits are `IsClosedImmersion.lift` itself and the open-immersion lifts in `AffineScheme.lean`). It does have the ingredients of the equality form with no quasi-compactness: `Scheme.IdealSheafData.map_vanishingIdeal` (`IdealSheaf/Functorial.lean:166`), `Scheme.nilradical_eq_bot`, `vanishingIdeal_top`, `Hom.ker_comp`, and `vanishingIdeal_antimono` (`IdealSheaf/Basic.lean:628`). In scratch the kernel step closes from them in eight lines, importing only the module's own imports:

   ```lean
   have h1 : f.ker = (Scheme.Hom.ker (𝟙 W)).map f := by
     rw [← Scheme.Hom.ker_comp, Category.id_comp]
   rw [h1, Scheme.Hom.ker_eq_bot_of_isIso, ← Scheme.nilradical_eq_bot,
     ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
   refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
   rw [TopologicalSpace.Closeds.closure_le]
   simpa using h
   ```

   The checked proof (affine sections and basic opens, 20 lines) is correct and independent of this route; keeping it is fine (option O4). The gaps row's sentence "Mathlib has ... no kernel bound for reduced sources" is literally true and omits `map_vanishingIdeal`, the neighbour a pin bump should diff for a direct lemma; the Tests lemma is itself a five-line consequence of it. The overlap is acceptable as recorded, since `HodgeLadder.Tests.P1p1Fibres` sits at layer 8 and this module must stay at layer 0. The direction of any later merge should be fixed: the Tests lemma may be re-derived from a layer-0 statement, and this module must not import the Tests stack. Change 1.

10. **Ledger and gaps placement (attack 4).** Ledger entry: status `checked`, kind `foundation`, module and three declarations match the file, `depends_on` empty (correct: only Mathlib and upstream), `updated` 2026-11-28. Gaps row: category and layer 0 match `python3 tools/pinwalk.py` (layer 0 for all three declarations; the module is no frozen hub). Roadmap row matches the ledger.

## Attempts that failed

- Proving `exists_lift_cycleComponentι` without `[IsReduced W]`: refuted by the ℂ[ε] counterexample (finding 3).
- `exists_lift_cycleComponentι a.left x ha` for a complex point without a local instance: fails on `IsReduced (Over.mk (𝟙 (Spec ↧ℂ))).left` (finding 2).
- `Subsingleton.elim` on points of `(Over.mk (𝟙 (Spec ↧ℂ))).left` without naming `PrimeSpectrum ℂ`: no instance found; the explicit `@Subsingleton.elim (PrimeSpectrum ℂ)` works.
- A Mathlib lemma giving the lift directly: none found at the pin (finding 9).
- Importing the root `HodgeConjecture` in scratch: no root olean in the shared package build; imported the specific upstream module instead.

## Required changes

1. **Gaps row** (`docs/gaps.md`, row `HodgeLadder.vanishingIdeal_le_ker_of_range_subset`, column "Why local"). Replace the whole cell with:

   "Mathlib has `IsClosedImmersion.lift` and `ker_subschemeι` and no lifting lemma for reduced sources; the equality form f.ker = vanishingIdeal (closure (range f)) for reduced W follows from Mathlib's `Scheme.IdealSheafData.map_vanishingIdeal` (no quasi-compactness) with `Scheme.nilradical_eq_bot` and `vanishingIdeal_top`, and is checked as `HodgeLadder.Tests.ker_eq_vanishingIdeal_of_isReduced` (layer 8); the inclusion is kept here at layer 0 so that ST3 does not import the Tests stack. A later edit may re-derive the Tests lemma from a layer-0 statement; this module does not import `HodgeLadder.Tests`. At a bump check Mathlib `AlgebraicGeometry/IdealSheaf/` for a direct `ker` lemma for reduced sources and `Morphisms/ClosedImmersion.lean` for a reduced-source lift; rung `cycle-component-lift`"

2. **Conventions row** (`docs/conventions.md`, row "Cycle components: scheme points, coheight, complex supports, smooth locus"). In the source column, after "`Definitions/AlgebraicGeometry/Cycle/Support.lean` (`cycleComponent`, `cycleComponentι`, `cycleComponentSupport`)", insert ", `Lemmas/AlgebraicGeometry/Cycle/Support.lean` (`range_cycleComponentι`)". At the end of the consumers column, append: " `cycle-component-lift` (`exists_lift_cycleComponentι`) depends on the reduced structure: with a nonreduced source the lift fails (Spec ℂ[ε], `docs/sketches/cycle-component-lift.redteam.md` finding 3); no sign, no scalar." At the end of the status column, append: "; reduced structure and `IsReduced (cycleComponent X x)` read from source at `2ead713` (red team 2026-11-28, `cycle-component-lift`)".

3. **Merge onto current `main`.** Rebase `track/cycle-component-lift` on `main` (`1e087e6` or later) before the pull request and resolve the two append-only conflicts in `HodgeLadder.lean` (keep both new import lines) and `docs/roadmap.md` (keep `main`'s rows and this branch's `cycle-component-lift` row as `checked`); then rerun `python3 tools/check.py`.

## Options

- **O1.** Add the counterexample of finding 3 as a test, `HodgeLadder.Tests.not_exists_lift_cycleComponentι_dualNumber` in a new leaf `HodgeLadder/Tests/CycleComponentLiftNonreduced.lean` (statement as quoted in finding 3), named in this rung's ledger declarations. It guards the reduced structure of `cycleComponent` against upstream drift and shows `[IsReduced W]` is used.
- **O2.** A uniqueness corollary `lift_unique` (two lifts agree, by `cancel_mono`); ST3 can call `cancel_mono` directly, so this is cosmetic.
- **O3.** Add to the ledger note of `prod-fst-smooth-locus`: "the complex point lift needs `haveI : IsReduced (Over.mk (𝟙 (Spec ↧ℂ))).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ)))`; Set.range a.left ⊆ closure {x} follows from a.underlying ∈ closure {x} by `@Subsingleton.elim (PrimeSpectrum ℂ)` (red team of `cycle-component-lift`, finding 2)."
- **O4.** Replace the proof of `vanishingIdeal_le_ker_of_range_subset` by the eight-line Mathlib route of finding 9. The current proof is correct; replacing it shortens the file and ties it to the Mathlib lemma a bump diffs.
