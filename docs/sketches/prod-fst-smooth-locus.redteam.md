# Red team: `prod-fst-smooth-locus` (ST3 of `smooth-tied-charts`, checked-rung pass)

Verdict: **pass with changes** (five required changes, listed at the end with exact text; one is a strengthening of the statement, one adds a test leaf, and nothing is weakened).

Candidate: WIP commit `3427fa6` on `track/prod-fst-smooth-locus` (based on `main` at `0de595e`), module `HodgeLadder/Fibre/ProdSmoothLocus.lean` (160 lines), declaration `HodgeLadder.Fibre.map_fst_mem_smoothSupportAmbientOpen`, one in-file `example` at the generic points. Upstream pin `2ead713` on both the branch and current `main` (`06abeb9`). Issue #343. Scratch probes ran with `lake env lean` in the worktree (directory `scratch-rt-pfsl/`, deleted at the end); each is named P1 to P8 below.

## Findings

1. **Literature statement (item 1).** The mathematics is: for smooth projective X, Y over ℂ, Z ⊆ X an integral closed subvariety and Z′ = pr₁⁻¹ Z ⊆ X × Y, a smooth point y of Z′ over ℂ maps to a smooth point pr₁ y of Z. On local rings, 𝒪_{Z, pr₁ y} is a ℂ-algebra retract of 𝒪_{Z′, y} through the section z ↦ (z, pr₂ y), and formal smoothness passes to retracts [`Stacks`, tags unverified]. Field by field:

   | Mathematics | Lean |
   |---|---|
   | X, Y smooth projective over ℂ, X × Y integral | `X Y : Over (Spec ↧ℂ)`, `[Smooth _.hom] [IsProjective _.hom]` on each, `[IsIntegral (X ⨯ Y).left]`; also `[IsIntegral X.left]`, `[IsIntegral Y.left]` (unused, finding 3) |
   | Z = closure of a scheme point x, reduced | upstream `cycleComponent X.left x`, the subscheme of the vanishing ideal of `closure {x}` (`Cycle/Support.lean:47`) |
   | Z′ = pr₁⁻¹ Z as a set | `hpre : ⇑(prod.fst : X ⨯ Y ⟶ X).left ⁻¹' closure {x} = closure {x'}` |
   | y ∈ Z′(ℂ) | `hy : y ∈ cycleComponentAnalyticClosedSupport (X ⨯ Y) x'`, which is `underlying ⁻¹' closure {x'}` |
   | y off Z′_sing | `hyU : y ∈ cycleComponentSmoothSupportAmbientOpen (X ⨯ Y) x'` |
   | pr₁ y off Z_sing | `Point.map prod.fst y ∈ cycleComponentSmoothSupportAmbientOpen X x` |

   Upstream's `cycleComponentSmoothSupportAmbientOpen X x` is an `abbrev` for `(cycleComponentSingularAnalyticClosedFiltration X x 0).compl` (`Cycle/Component/SmoothSupportPurity.lean:32`). Probe P1 closes by `Iff.rfl`: `z ∈ cycleComponentSmoothSupportAmbientOpen X x ↔ ¬ ∃ w, w ∉ (cycleComponentι X.left x ≫ X.hom).smoothLocus ∧ cycleComponentι X.left x w = z.underlying`. Mathlib's `Scheme.Hom.smoothLocus` is formal smoothness of the stalk map, which for a morphism locally of finite presentation is smoothness at the point. So the open is X(ℂ) minus the complex points over the non-smooth locus of the reduced Z, the literature's X(ℂ) ∖ Z_sing(ℂ). The statement matches.

2. **Hypotheses satisfiable (item 2).** The in-file example instantiates them at x = η_X, x′ = η_{X ⨯ Y} for every X, Y in the class. A proper Z: probe P5 elaborates the theorem on `p1p1` at x = `infty`, x′ = `p1p1FibreFst`, y = `p1p1CornerPoint`, with `hy` by `p1p1CornerPoint_mem_p1p1FibreFst` and `hyU` by `mem_smoothSupportAmbientOpen_p1p1FibreFst`, taking `hpre` as a hypothesis on this branch. On `main` (`06abeb9`, PR #345) that `hpre` is the checked `HodgeLadder.Tests.preimage_fst_closure_infty`, whose type is exactly the hypothesis of P5. So all hypotheses hold at a codimension-one Z with no free hypothesis once the branch is rebased (change 3).

3. **Trivial truth and unused hypotheses (item 3).** Tried to close the theorem in ten lines with no retract: by `cycleComponentSmoothSupportAmbientOpen_genericPoint_eq_top` (applies only at x = η_X), and by unfolding the goal to `¬ ∃ a, …` and contradicting from `hyU` alone (fails: `hyU` speaks about Z′ and the goal about Z, and only the retract connects the stalks). No definition unfolds to `True`, no `ℕ∞` coercion or empty index type occurs. Three hypotheses are redundant:
   - `[IsIntegral X.left]` and `[IsIntegral Y.left]`. `#check @cycleComponentSmoothSupportAmbientOpen` gives `(X : Over (Spec ↧ℂ)) → [IsProjective X.hom] → ↥X.left → Opens (ComplexPoint X)`: the conclusion needs only projectivity. `hy` needs `IsIntegral (X ⨯ Y).left`, `Smooth (X ⨯ Y).hom` and `IsProjective (X ⨯ Y).hom`, which come from the product binder, the factor smoothness and `Segre.General`. Probe P4 restates the theorem without both binders and closes it with the unchanged proof body; probe P8 compiles the whole module, the example included, with the binders dropped. Dropping them is a strictly stronger statement (change 1). Mathematically they are implied by the integrality of X ⨯ Y (pr₁ is faithfully flat), which the pin cannot derive cheaply, so the stronger form also removes a burden a future caller could not discharge.
   - `hy`. Off Z′ the conclusion holds for a set-level reason: if y.underlying ∉ closure {x′} = pr₁⁻¹ closure {x}, then pr₁ y lies off Z, and every complex point off Z lies in the ambient open. Probe P7 proves the `hy`-free form in seven lines by a case split on top of the checked theorem. This is optional (O1): the consumer ST4 has `hy` in hand, and upstream's `exists_holomorphicAdaptedChart` carries the same pair `hyZ`, `hyU`.

4. **The statement serves ST4 (attack 1).** Probe P3 elaborates ST4's use, types only: from `hpre`, `hy`, `hyU` and `hx : Order.coheight x = p`, `HodgeLadder.Fibre.preimage_cycleComponentAnalyticClosedSupport` (ST0) gives pr₁ y ∈ Z(ℂ), this theorem gives pr₁ y ∈ X(ℂ) ∖ Z_sing(ℂ), and `HodgeLadder.Normalization.exists_holomorphicAdaptedChart X x hx _ hyZ (map_fst_mem_smoothSupportAmbientOpen x x' hpre y hy hyU)` produces the chart of X adapted to Z at pr₁ y that ST4's `prodChart X Y (e.trans L) (localChart Y e (pr₂ y))` needs. The argument order `(x) (x') (hpre) (y) (hy) (hyU)` matches the ledger note of `prod-fst-tied-charts`. Change 1 leaves this composition unchanged, since instance arguments that a caller has in context and the theorem omits cost nothing.

5. **The proof is honest (attack 2).** Read against the ledger route:
   - `w`: from `hy` and `range_cycleComponentι`, `ι′ w = y.underlying`; `hwU : w ∈ (ι′ ≫ (X ⨯ Y).hom).smoothLocus` by contradiction with `hyU`. This is the unfolding of finding 1 applied to Z′.
   - `q : Z′ ⟶ Z` from `exists_cycleComponent_lift` with `hq : q ≫ ι = ι′ ≫ pr₁.left`; the image hypothesis `pr₁ '' closure {x′} ⊆ closure {x}` comes from `hpre` by `Set.image_preimage_subset`.
   - `σ : Z ⟶ Z′` lifts `s.left`, `s = prod.lift (Over.homMk ι rfl) c` on `Over.mk (ι ≫ X.hom)` with `c` the constant map at `pr₂ y`; the range condition is `hpre` plus `prod.lift_fst`. The lift exists because `cycleComponent X.left x` is reduced (`cycle-component-lift`).
   - `σ ≫ q = 𝟙`: after `cancel_mono ι`, `σ ≫ q ≫ ι = σ ≫ ι′ ≫ pr₁.left = s.left ≫ pr₁.left = ι`. In diagrammatic order this is q ∘ σ = id_Z, so σ is a section of q, the shape `mem_smoothLocus_of_retract_of_comp_eq` needs. The reversed equation `q ≫ σ = 𝟙` has type `Z′ ⟶ Z′` and would fail to elaborate against the lemma.
   - `σ a = w`: `l : Spec ℂ ⟶ Z` lifts the complex point `pr₁ y` (reduced source, the `IsReduced` hint from the ledger), `l pt = a` by injectivity of `ι`; `Over.homMk l ≫ s = y` by `prod.hom_ext` (first component `hl`, second the constant `pr₂ y` precomposed with `l ≫ ι ≫ X.hom = 𝟙`); then `ι′ (σ a) = s.left (l pt) = y.underlying = ι′ w`, and `ι′` is injective.
   - The retract direction: `mem_smoothLocus_of_retract_of_comp_eq (ι ≫ X.hom) q (ι′ ≫ (X ⨯ Y).hom) hg σ hσq a (σ a ∈ g.smoothLocus)` concludes `a ∈ (ι ≫ X.hom).smoothLocus`: smoothness of Z′ at w = σ a gives smoothness of Z at a. On stalks 𝒪_{Z,a} → 𝒪_{Z′,σa} → 𝒪_{Z,a} composes to the identity, so 𝒪_{Z,a} is the retract, which is the direction in which formal smoothness descends. That lemma is checked with a ring-level counterexample test (`smooth-locus-retract`).
   - The checker accepts the declaration with `[Classical.choice, Quot.sound, propext]` (item 5 below). No smoothness of Z and no identification Z′ ≅ Z ×_ℂ Y is used.

6. **The in-file example is vacuous for the retract argument (attack 3).** At x = η_X both ambient opens are ⊤. Probe P2 closes the example's conclusion in one line, `rw [HodgeLadder.Tests.cycleComponentSmoothSupportAmbientOpen_genericPoint_eq_top]; trivial`, without the theorem. The example is an elaboration check that `hpre` and `hy` can be met in general; its docstring "Non-vacuity at codimension zero" overstates that (change 2).

7. **The ℙ¹ × ℙ¹ instance belongs in a Tests leaf here (attack 3).** Since #345 landed, `preimage_fst_closure_infty` supplies the scheme-level `hpre`, and probe P5 (with `hpre` as a hypothesis) shows the instance is a one-term application. Its conclusion, that every point of pr₁({∞} × ℙ¹) lies in `cycleComponentSmoothSupportAmbientOpen projectiveLine infty`, is checked nowhere else at the pin (grep of `HodgeLadder/` for `cycleComponentSmoothSupportAmbientOpen projectiveLine` and `cycleComponentι projectiveLine.left infty`: no hits). So the instance runs the retract with a non-identity q and σ at a codimension-one Z and derives the smoothness of {∞} at ∞ from the smoothness of {∞} × ℙ¹ (`smooth_cycleComponentι_p1p1FibreFst`). Z_sing = ∅ there, so it still cannot catch a false statement; it is the configuration ST4 and ST5 consume. The branch needs a rebase onto `main` regardless (`git merge-tree` reports a conflict in `docs/roadmap.md`), so the test costs about 25 lines with docstrings. A `Fibre` module importing `HodgeLadder.Tests` would invert the layers, hence a separate leaf (change 3).

8. **Non-vacuity (item 7b).** The smallest test that fails if the statement were trivially true is upstream-API-level: `∃ (x : X.left) (y : ComplexPoint X), y ∈ (cycleComponentAnalyticClosedSupport X x : Set (ComplexPoint X)) ∧ y ∉ cycleComponentSmoothSupportAmbientOpen X x` at X = ℙ², x the generic point of the cuspidal cubic, y = [0 : 0 : 1]: the open rung `p2-cusp-singular-point`, with no checked declaration yet. An ST3 instance that reaches a singular point would be the contrapositive on C × ℙ¹ ⊆ ℙ² × ℙ¹ and needs, besides that rung, the scheme-level `hpre` for a positive-dimensional Z (irreducibility of C × ℙ¹), which `prod-fibre-point-preimage` does not cover. No cheaper singular test exists at the pin. The recorded weakness in `docs/gaps.md` covers this, with a wording fix: its current text says the test is at Z = {∞}, while the branch tests only the generic points, and "does not reach the retract argument" (module docstring) misdescribes an instance where the retract runs and the conclusion holds for an independent reason (change 4).

9. **Checker (item 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`; the line for this rung reads `ACCEPTED (axioms: HodgeLadder.Fibre.map_fst_mem_smoothSupportAmbientOpen [Classical.choice, Quot.sound, propext])`. `#print axioms` in P1 agrees. The ledger names exactly this declaration, in module `HodgeLadder.Fibre.ProdSmoothLocus`, imported from `HodgeLadder.lean`.

10. **Conventions (item 6).**

    | Convention | Where | Register | Truth depends on it? |
    |---|---|---|---|
    | Z_sing is the complement of Mathlib's `smoothLocus` of `cycleComponentι ≫ hom`, on the reduced structure | upstream `SmoothSupportPurity.lean:32`, Mathlib `Morphisms/Smooth.lean:300` | row "Cycle components: scheme points, coheight, complex supports, smooth locus" | yes, the statement is about this set; matched by `Iff.rfl` (P1) |
    | Z(ℂ) is `underlying ⁻¹' closure {x}` | upstream `SmoothClosedLift.lean:112` | same row | yes for `hy`; matched |
    | `hpre` on scheme points, pr₁ = `prod.fst` in `Over (Spec ℂ)` | Mathlib binary products | row "Complex points of a product and product charts" | yes; pr₂ would fail at the `prod.lift_fst` step |
    | composition order in `σ ≫ q = 𝟙` | Mathlib diagrammatic `≫` | follows the row of `smooth-locus-retract` (its red team, finding 1) | yes; the reversed form does not elaborate |
    | `Point.map f y` is `y ≫ f` on complex points | upstream `Definitions/AlgebraicGeometry/ComplexPoint/Basic.lean:83` (`fun z ↦ z ≫ f`) | named in `docs/conventions.md` | used by `change`/`rfl`; matched |

    No sign, scalar or orientation enters: the statement is a set membership. No new row is needed. Borrowed inputs (`exists_cycleComponent_lift`, `exists_lift_cycleComponentι`, `mem_smoothLocus_of_retract_of_comp_eq`, `range_cycleComponentι`) are stated against the same upstream definitions; each is checked here or upstream at `2ead713`.

11. **Equality first (item 7).** An inclusion. The equality it steps toward is `fibre-class-pullback-prod` (ST5, pr₁^*[Z] = [Z′]), posted and open, through ST4 (`prod-fst-tied-charts`, open). A set equality also exists on Z′(ℂ): y ∈ Z′(ℂ) ∖ Z′_sing(ℂ) iff pr₁ y ∈ Z(ℂ) ∖ Z_sing(ℂ). The converse needs Z′ ≅ Z ×_ℂ Y and smoothness of base change and composition; no posted rung consumes it, so do not post it now (O4).

12. **Pin drift (item 8).** The branch and current `main` pin the same upstream commit `2ead713`, Lean and Mathlib `v4.35.0-rc4`; `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` show no diff. No drift to check.

13. **Ledger, gaps, roadmap (attack 4).** Status `checked`, declaration and module correct, `updated` is 2026-11-28. No general lemma is introduced: the theorem is specific to `prod.fst` and upstream's ambient open, so no "General lemmas kept local" row is due. `depends_on` lists `fibre-preimage-support`, which the module does not import and the proof does not use (the module compiles; ST0 is ST4's input). The test of change 3 adds `prod-fibre-point-preimage`. The note carries three sentences made stale by changes 1 to 3. The module also compiles without `public import HodgeLadder.General.ComplexPointProd` (probe P6, optional O2).

## What was tried and failed

- Closing the theorem from `hyU` without the retract: the goal is about stalks of Z and `hyU` about stalks of Z′; no rewriting connects them.
- Closing it from `cycleComponentSmoothSupportAmbientOpen_genericPoint_eq_top`: applies only at x = η_X (which is how P2 disposes of the example).
- A singular test within the hour: none; `p2-cusp-singular-point` is open and a C × ℙ¹ `hpre` is out of reach of `prod-fibre-point-preimage`.
- Compiling the ℙ¹ × ℙ¹ test against `preimage_fst_closure_infty` itself: that lemma is on `main` and absent from this branch; P5 uses its type as a hypothesis instead.

## Required changes

1. **Drop the unused integrality binders (stronger statement).** In `HodgeLadder/Fibre/ProdSmoothLocus.lean`, replace the binder lines of `map_fst_mem_smoothSupportAmbientOpen`
   ```
       [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
       [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] [IsIntegral (X ⨯ Y).left]
   ```
   with
   ```
       [Smooth X.hom] [IsProjective X.hom] [Smooth Y.hom] [IsProjective Y.hom]
       [IsIntegral (X ⨯ Y).left]
   ```
   (the example keeps its binders). In the module docstring replace "Let `X`, `Y` be smooth integral projective varieties over `ℂ` with integral product" with "Let `X`, `Y` be smooth projective schemes over `ℂ` with integral product", and replace the paragraph "The integrality of `X` and of `Y` is carried as in the posted statement and is not used by the proof; the integrality of `X ⨯ Y` is needed for the right side to elaborate." with "No integrality of `X` or of `Y` is bound: upstream's `cycleComponentSmoothSupportAmbientOpen X x` needs only `[IsProjective X.hom]`, and `[IsIntegral (X ⨯ Y).left]` is the one binder that `cycleComponentAnalyticClosedSupport (X ⨯ Y) x'` needs and instance search does not supply. The posted statement also bound `[IsIntegral X.left]` and `[IsIntegral Y.left]`; dropping them is stronger (red team, change 1)." In the ledger note replace "Checked 2026-11-28. map_fst_mem_smoothSupportAmbientOpen with the posted binders [IsIntegral _] [Smooth _.hom] [IsProjective _.hom] on X and Y and [IsIntegral (X ⨯ Y).left], bound on the theorem; IsIntegral X.left and IsIntegral Y.left are unused by the proof (the statement elaborates and the proof closes without them)." with "Checked 2026-11-28. map_fst_mem_smoothSupportAmbientOpen with binders [Smooth _.hom] [IsProjective _.hom] on X and Y and [IsIntegral (X ⨯ Y).left], bound on the theorem; the posted [IsIntegral X.left] and [IsIntegral Y.left] are dropped, a stronger statement (unused by the proof; upstream's cycleComponentSmoothSupportAmbientOpen needs only IsProjective; red team change 1)."

2. **Example docstring.** Replace "Non-vacuity at codimension zero: the generic points satisfy `hpre` and `hy`, and the conclusion reads `pr₁ y ∈ X(ℂ) ∖ X_sing(ℂ)` for every `y` off the singular locus of `X ⨯ Y`." with "Elaboration check at codimension zero: the generic points satisfy `hpre` and `hy`. Both ambient opens are `⊤` here, so the conclusion also follows from `HodgeLadder.Tests.cycleComponentSmoothSupportAmbientOpen_genericPoint_eq_top`, and this example does not test the retract argument; the instance at a proper `Z` is `HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst`."

3. **Rebase and add the ℙ¹ × ℙ¹ test leaf.** Rebase the branch onto `main` (`06abeb9` or later; resolve the `docs/roadmap.md` conflict). Add `HodgeLadder/Tests/ProdSmoothLocusP1p1.lean`:
   ```lean
   module

   public import HodgeLadder.Fibre.ProdSmoothLocus
   public import HodgeLadder.Tests.P1p1FibrePreimage
   public import HodgeLadder.Tests.AdaptedChartP1p1

   /-!
   # `prod-fst-smooth-locus` on `ℙ¹ × ℙ¹` at the fibre `{∞} × ℙ¹`

   Test of rung `prod-fst-smooth-locus` at a proper `Z`: `x = ∞`, `x' = p1p1FibreFst`, with the
   scheme-level `hpre` of `prod-fibre-point-preimage` and `Z'_sing = ∅` from the smoothness of the
   fibre. The conclusion, that `pr₁` maps `{∞} × ℙ¹` into the smooth ambient open of `{∞} ⊆ ℙ¹`,
   is checked nowhere else at the pin. `Z_sing = ∅` here, so the test cannot catch a false
   statement (`docs/gaps.md`, known weakness).

   ## Main results

   * `HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst`
   -/

   @[expose] public section

   open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint

   namespace HodgeLadder.Tests

   /-- Rung `prod-fst-smooth-locus` at `{∞} × ℙ¹ ⊆ ℙ¹ × ℙ¹`: every complex point of the fibre maps
   under `pr₁` into `ℙ¹(ℂ) ∖ {∞}_sing(ℂ)`. No hypothesis beyond the point being on the fibre. -/
   theorem map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst (y : ComplexPoint p1p1)
       (hy : y ∈ (cycleComponentAnalyticClosedSupport p1p1 p1p1FibreFst :
         Set (ComplexPoint p1p1))) :
       Point.map (prod.fst : p1p1 ⟶ projectiveLine) y ∈
         cycleComponentSmoothSupportAmbientOpen projectiveLine infty :=
     HodgeLadder.Fibre.map_fst_mem_smoothSupportAmbientOpen infty p1p1FibreFst
       preimage_fst_closure_infty y hy (mem_smoothSupportAmbientOpen_p1p1FibreFst y)

   end HodgeLadder.Tests
   ```
   (the term elaborates in scratch with `preimage_fst_closure_infty` replaced by a hypothesis of its type, probe P5); add `public import HodgeLadder.Tests.ProdSmoothLocusP1p1` to `HodgeLadder.lean`; append `"HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst"` to the rung's `declarations` and `"prod-fibre-point-preimage"` to its `depends_on`, and add `` `prod-fibre-point-preimage` `` to the dependency column of the rung's `docs/roadmap.md` row. In the ledger note replace "In-file test: an example at the generic points (hpre and hy by genericPoint_closure), where Z_sing = ∅ as well; no ℙ¹ instance in this module (scheme-level hpre at ℙ¹ × ℙ¹ is prod-fibre-point-preimage, open)." with "Tests: an in-file example at the generic points (hpre and hy by genericPoint_closure), an elaboration check whose conclusion also follows from HodgeLadder.Tests.cycleComponentSmoothSupportAmbientOpen_genericPoint_eq_top; and HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst (HodgeLadder.Tests.ProdSmoothLocusP1p1), pr₁ maps {∞} × ℙ¹ into the smooth ambient open of {∞} ⊆ ℙ¹, with hpre by preimage_fst_closure_infty and hyU by mem_smoothSupportAmbientOpen_p1p1FibreFst; its conclusion is checked nowhere else at the pin (red team change 3)."

4. **Weakness wording (module docstring, ledger, gaps).** In the module docstring replace the paragraph beginning "Known weakness (`docs/gaps.md`): the first instance" with "Known weakness (`docs/gaps.md`): the checked instances, the generic points below and `Z = {∞} ⊆ ℙ¹` (`HodgeLadder.Tests.ProdSmoothLocusP1p1`), have `Z_sing = ∅`, so the conclusion holds there for a reason independent of the retract argument; no integral `Z` with `Z_sing ≠ ∅` is checked at the pin." In the ledger note replace "Known weakness (docs/gaps.md): the first instance Z = {∞} has Z_sing = ∅, so the test does not reach the retract argument; no singular integral Z is checked at the pin." with "Known weakness (docs/gaps.md): every checked instance has Z_sing = ∅, so its conclusion holds for a reason independent of the retract argument; no singular integral Z is checked at the pin." In `docs/gaps.md` "Known weaknesses" replace the `prod-fst-smooth-locus` row with:
   "| `prod-fst-smooth-locus` (ST3) is checked at the generic points (Z = X, both ambient opens ⊤) and at Z = {∞} ⊆ ℙ¹ (`HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst`); both have Z_sing = ∅, so the conclusion holds there for a reason independent of the retract argument, which the proof runs at every instance. | No integral Z with Z_sing ≠ ∅ is checked at the pin; the cheapest guard is the cuspidal cubic y²z = x³ in ℙ² with [0 : 0 : 1] ∉ `cycleComponentSmoothSupportAmbientOpen` (open rung `p2-cusp-singular-point` states that point); an ST3 test on C × ℙ¹ would also need the scheme-level `hpre` for a positive-dimensional Z, which `prod-fibre-point-preimage` does not cover. The proof route uses no smoothness of Z (red team 2026-11-28, `docs/sketches/smooth-tied-charts.redteam.md`, finding 7; `docs/sketches/prod-fst-smooth-locus.redteam.md`). | 2026-11-28 |"

5. **Red-team pointer.** Append to the ledger note: "Red team pass with changes (docs/sketches/prod-fst-smooth-locus.redteam.md)." and add "red team `docs/sketches/prod-fst-smooth-locus.redteam.md`" to the module docstring's first sentence after the reference to `smooth-tied-charts.redteam.md`.

## Optional

- O1. A corollary without `hy` (finding 3; probe P7, seven lines by `by_cases hy : y.underlying ∈ closure {x'}`, the off-Z′ branch by `hpre` and `range_cycleComponentι`). ST4 has `hy`, so no consumer needs it now.
- O2. Drop `public import HodgeLadder.General.ComplexPointProd`: the module compiles without it (probe P6).
- O3. Drop `fibre-preimage-support` from `depends_on` and the roadmap row: the proof does not use ST0; ST4 does, and lists it.
- O4. Do not post the set equality of finding 11 until a consumer needs it.
