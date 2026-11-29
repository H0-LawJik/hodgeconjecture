# Red team: `holomorphic-form-chain-rule` (H2 of `holomorphic-form-pullback`)

**Verdict: pass with changes.** The four posted statements are the ledger's, on upstream's own objects, and proved exactly. The descent is genuine: upstream's `chartEvaluationKernel` quantifies over every chart centre and every coordinate in its domain, and the proof covers each pair (z', y') with the chart at z = g(e'⁻¹ y'). The extension-by-zero helper is a true identity at every point, and no junk value carries the chain rule. The identity test yields upstream's `chartEvaluation_fixedChartTransition` for every open, checked in scratch. The changes are bookkeeping (ledger note, convention status, a gaps row) and a new form for H3's planned `holomorphicFormPullback_id`. The `= LinearMap.id` form does not elaborate within the heartbeat limits. A restriction form, proved through any morphism that fixes complex points, elaborates in seconds; exact text in required change 4.

Scope: proof pass on `track/holomorphic-form-chain-rule` at 57d7e55 (parent `main` 5ff6c2e), upstream pin `2ead713`, toolchain `v4.35.0-rc4`; the pin files are unchanged against `main`. Read: the ledger entries `holomorphic-form-chain-rule`, `holomorphic-form-pullback-presheaf`, `de-rham-hypercohomology-pullback`; `HodgeLadder/Hodge/HolomorphicFormChainRule.lean`, `HodgeLadder/Hodge/HolomorphicFunctionPullback.lean`; the handoff `docs/handoffs/2026-11-28-holomorphic-form-chain-rule.md`; `docs/sketches/holomorphic-form-pullback.md` and its red-team file; `docs/conventions.md` row "Pullback of holomorphic forms"; `docs/gaps.md` manifold category. Upstream (read only): `Definitions/AlgebraicGeometry/Hodge/AnalyticDifferentialForms.lean` (`chartSectionDomain`, `extendedSection`, `chartSection`, `chartSectionDifferential`, `chartEvaluation`, `chartGeneratorEvaluation`, `chartEvaluation_mk`, `chartEvaluationAt`, `chartEvaluationKernel`, `mem_chartEvaluationKernel_iff`, `formRestriction`, `chartEvaluation_formRestriction`, `HolomorphicForm`, `holomorphicFormRestriction`, `holomorphicFunctionPresheafAlgebra`), `Lemmas/AlgebraicGeometry/Hodge/HolomorphicPoincare.lean` (`fixedChartTransition`, `chartEvaluation_fixedChartTransition`), `Definitions/Algebra/DeRham/Basic.lean` (`Form`, `map`, `map_mk`, `map_id`), `ComplexPoint/Basic.lean` (`Point.map_id`).

Method: `python3 tools/check.py --no-build` in the worktree (build current), then probes P1 to P13 with `lake env lean` on single files, one process at a time, in a scratch directory under the worktree, deleted at the end.

## Findings

1. **The statements are the ledger's (question 1).** The ledger title asks: the chart evaluation at y' (chart at z') of `Algebra.DeRham.map (holomorphicFunctionPullback g V) p θ` equals `(chartEvaluation θ at e_z (g (e'⁻¹ y'))).compContinuousLinearMap (fderiv ℂ (e_z ∘ Point.map g ∘ e'⁻¹) y')`, and the map carries `chartEvaluationKernel` into `chartEvaluationKernel`. Field by field against `chartEvaluation_map_holomorphicFunctionPullback`:
   - left side: `chartEvaluation X d (op ((Opens.map (Cup.pointMap g)).obj V)) z' p (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p θ) y'`, upstream's evaluation on the preimage open that Mathlib's `TopCat.Presheaf.pushforward` uses;
   - right side: `chartEvaluation Y e (op V) z p θ (extChartAt z (Point.map g ((extChartAt z').symm y')))` precomposed in every slot (`compContinuousLinearMap`) with `fderiv ℂ (extChartAt z ∘ Point.map g ∘ (extChartAt z').symm) y'`;
   - hypotheses: `hy'` (y' in upstream's `chartSectionDomain` of g⁻¹V at z') and `hz` (g(e'⁻¹ y') in the source of the chart at z). Both are needed: off the domain the left side is upstream's extension by zero and the right side need not vanish; without `hz` the point F y' can leave the chart at z.

   The literature's (g^*ω)_x(v₁, …, v_p) = ω_{g(x)}(dg_x v₁, …, dg_x v_p) ([Voisin2002], ch. 1; locator unverified) is this formula read in charts, as the statement red team recorded (`docs/sketches/holomorphic-form-pullback.redteam.md`, finding 1). The descent `map_holomorphicFunctionPullback_mem_chartEvaluationKernel` has exactly the posted type: θ in `chartEvaluationKernel Y e (op V) p` gives its image in `chartEvaluationKernel X d (op ((Opens.map (Cup.pointMap g)).obj V)) p`.

2. **The descent is genuine (attack 1).** Upstream's definition is `⨅ (z : ComplexPoint X), ⨅ (y : Fin d → ℂ), ⨅ (_ : y ∈ chartSectionDomain X d U z), LinearMap.ker (chartEvaluationAt X d U z p y)`: every chart centre of the space, every coordinate in that chart's domain over U. `mem_chartEvaluationKernel_iff` (upstream) turns this into `∀ z y, y ∈ chartSectionDomain X d U z → chartEvaluation X d U z p θ y = 0`. The proof introduces arbitrary `z'`, `y'`, `hy'` on the X side, so every pair is covered. For each it picks z := g(e'⁻¹ y') ∈ Y(ℂ); `hz` is then `mem_extChartAt_source`, which holds for every y' with no condition, so the choice covers the whole source chart domain. The Y-side hypothesis is used at the single pair (z, F y') with F y' ∈ `chartSectionDomain Y e (op V) z` by `mem_chartSectionDomain_chart_pointMap`, and the right side becomes `0.compContinuousLinearMap _ = 0`. No case is skipped and no hypothesis goes unused.

   The kernel is a proper subspace on a nonempty open, so the membership has content. Probe P11 (T3) checks, sorry-free, that `Algebra.DeRham.mk ℂ (OpenHolomorphicFunctions X d (op V)) 0 1 Fin.elim0 ∉ chartEvaluationKernel X d (op V) 0` whenever `x ∈ V`: its chart evaluation at e_x(x) is 1.

3. **The extension-by-zero helper is honest (attack 2).** `extendedSection_holomorphicFunctionPullback` states `extendedSection X d (op g⁻¹V) (f ∘ g) x = extendedSection Y e (op V) f (g x)` for every x. On g⁻¹V both sides are f(g x) by `Function.extend_apply`. Off g⁻¹V, g x ∉ V by definition of the preimage, so both are 0 by `Function.extend_apply'`. This is an identity of total functions, true at every point. In H2b it is used on the open set target(e') ∩ e'⁻¹(g⁻¹ source(e_z)), which can contain coordinates outside g⁻¹V. There the two sides agree at 0 = 0, a true equation. The derivative at y' depends only on a neighbourhood of y', and y' lies in the open `chartSectionDomain`. `fderivWithin_of_isOpen` on both domains turns `chartSectionDifferential` into the genuine `fderiv`. `fderiv` of F is the true derivative because H2a supplies `DifferentiableAt`, so `fderiv` takes its true value at y' (the junk value 0 is excluded). `chartSection_holomorphicFunctionPullback` needs only `hz`; the handoff records this as a simplification over the sketch, and it is correct.

4. **The identity test equals upstream's statement (attack 3).** `chartEvaluation_map_holomorphicFunctionPullback_id` has the same conclusion as `chartEvaluation_fixedChartTransition`, with the same hypotheses `hy`, `hyz`, at `U = op V`. Upstream's lemma takes an arbitrary `U : (Opens _)ᵒᵖ`. Probe P11 (T1) elaborates upstream's full statement, for every `U`, as `chartEvaluation_map_holomorphicFunctionPullback_id (unop U) z z' p θ hy hyz` (`op (unop U)` and `U` agree by structure eta), with no error. So the ladder's chain rule specializes at g = 𝟙 X to upstream's chart-change lemma, the same direction and the same precomposition. `chart_pointMap_id` is `rfl`, as the statement red team found (its probe P2).

   The left side passes through `chartEvaluation_map_holomorphicFunctionPullback_id_left`, a chart-level identity law proved by `mk_induction` from `chartSection_holomorphicFunctionPullback_id`, which rests on `extendedSection_holomorphicFunctionPullback` and `Point.map_id`. This route is a genuine proof, and it avoids the elaboration problem of finding 6.

5. **Hypotheses can be met (question 2).** Probe P11 (T2) shows, sorry-free, for any `g : X ⟶ Y`, open `V ⊆ Y(ℂ)` and `x ∈ g⁻¹V`: y' := e_x(x) lies in `chartSectionDomain X d (op g⁻¹V) x` and g(e_x⁻¹ y') lies in the source of the chart at g(x). Instances of X with points exist (`HodgeLadder.Tests.Witness`, Spec ℂ; the elliptic curve tests).

6. **The H3 identity law (attack 4).** The handoff's report reproduces. Probes, with the heartbeat cap stated:

   | Probe | Statement | Result |
   |---|---|---|
   | P1a | `(Opens.map (Cup.pointMap (𝟙 X))).obj V = V := rfl` | elaborates |
   | P4 | `OpenHolomorphicFunctions X d (op W) = OpenHolomorphicFunctions X d (op V) := rfl`, W the preimage along 𝟙; `CommRing` instances `HEq.rfl`; `KaehlerDifferential ℂ _` types `rfl` | elaborate at 20000 |
   | P6 | `Algebra ℂ (OpenHolomorphicFunctions X d (op W)) = Algebra ℂ (… (op V)) := rfl`; `HEq` of `holomorphicFunctionPresheafAlgebra X d (op W)` and `(op V)` | timeout at `whnf`, 20000 |
   | P1b | `Algebra.DeRham.Form ℂ (… (op W)) p = Algebra.DeRham.Form ℂ (… (op V)) p := rfl` | timeout at `whnf`, 50000 |
   | P4 | the same type equality by `congrArg (fun W => Form ℂ (OpenHolomorphicFunctions X d (op W)) p) rfl` | elaborates |
   | P1c | `Algebra.DeRham.map ℂ (holomorphicFunctionPullback (𝟙 X) V) p = LinearMap.id` by `rw [holomorphicFunctionPullback_id, Algebra.DeRham.map_id]` | statement elaborates; the `rw` times out (50000) |
   | P2a | `holomorphicFunctionPullback (𝟙 X) V = holomorphicRestrictionAlgHom X d (eqToHom (rfl : (Opens.map (Cup.pointMap (𝟙 X))).obj V = V)).op := rfl` | elaborates |
   | P2b, P7, P9 | the form-level analogue with `formRestriction X d (eqToHom rfl).op p` on the right, with and without `(e := d)`, proofs by `rw`, `simp only`, `congrArg`, `LinearMap.ext` with `mk_induction` | the statement itself times out (50000 and 200000) |
   | P8 | `Algebra.DeRham.map ℂ (holomorphicRestrictionAlgHom X d (eqToHom rfl).op) p = formRestriction X d (eqToHom rfl).op p := rfl` | elaborates |
   | P10, P13 | for `g : X ⟶ X` with `hg : ∀ x, Point.map g x = x`: pullback equals restriction along `homOfLE (g⁻¹V ≤ V)` at the function, Kähler-form and `HolomorphicForm` levels, then the instance at `𝟙 X` | all elaborate; the file takes 11 s wall, imports included |
   | P12 | the same with the Kähler-form step merged into the quotient-level `rw` | timeout at `isDefEq`, 200000 |

   Diagnosis: the carrier types over `op W` and `op V` unify cheaply, and the `Algebra ℂ` instance over them does not. Every statement that asks the elaborator to identify a `Form` or `HolomorphicForm` over `op ((Opens.map (Cup.pointMap (𝟙 X))).obj V)` with one over `op V` meets that comparison. This covers `= LinearMap.id`, `= θ`, and `formRestriction` along `eqToHom rfl` set against the pullback. The restriction form of P10 keeps g a variable while the equation is stated and proved, so both sides carry the same open `(Opens.map (Cup.pointMap g)).obj V` and the same instances; the instance at `𝟙 X` is a substitution into an already-checked type. It is also a stronger statement: any endomorphism acting as the identity on complex points pulls back as restriction.

   Workarounds weighed. (a) Chart level: H2's `_id_left` already gives it for Kähler forms; H3 has no upstream evaluation of `HolomorphicForm` to state it against, so a chart-level `_id` for H3 would restate H2. (b) An explicit cast: the `congrArg` transport of P4 elaborates, but a law stated through `cast` gives D3 nothing to rewrite with. (c) A variable open with `subst`: the preimage open is a term, so a hypothesis `h : (Opens.map (Cup.pointMap (𝟙 X))).obj V = W` cannot be substituted away without rebuilding the same comparison; P10's variable morphism is the working form of this idea. (d) The sheaf-level map after sheafification: H4's business, not probed. Through H3's presheaf morphism `holomorphicDeRhamPresheafPullback` the restriction form gives the presheaf map along `𝟙 X` componentwise as restriction along `homOfLE`. Comparing it with an identity of presheaves will need Mathlib's identification of `TopCat.Presheaf.pushforward` along the identity, and H4 should probe that when it states its own `_id`. Recommendation: required change 4.

7. **Checker and axioms (question 5).** `python3 tools/check.py --no-build` ends `ACCEPTED: all checks passed`. The thirteen ledger declarations print `[Classical.choice, Quot.sound, propext]`, and each name is the declaration of that name in `HodgeLadder/Hodge/HolomorphicFormChainRule.lean`. The module is imported from `HodgeLadder.lean`.

8. **Trivial truth (question 3).** No definition in the statements unfolds to `True` and no index type is empty. The chain rule's two sides are genuine evaluations (findings 3 and 4), and the descent's conclusion fails for the zero-kernel reading (finding 2, T3). A ten-line proof would need the right side to vanish independently of θ; it does not, by T1 (upstream's lemma, which has content on every chart overlap).

9. **Conventions (question 6).** One convention enters: the pullback precomposes every slot with the chart derivative `fderiv ℂ F y'`, F = e_z ∘ Point.map g ∘ e'⁻¹, upstream's chart-change convention in `chartEvaluation_fixedChartTransition`. No sign and no scalar: `wedgeCovectors_compContinuousLinearMap` and `smul_compContinuousLinearMap` are exact. The result is an equality and depends on the direction of precomposition (finding 4 of the statement red team: pushing forward along DF⁻¹ is a different statement, false for non-invertible DF). The row "Pullback of holomorphic forms" in `docs/conventions.md` states this correctly; its status cell still says "statements elaborated" (required change 2). Borrowed inputs: `chartEvaluation_mk`, `mem_chartEvaluationKernel_iff`, `isOpen_chartSectionDomain`, `chartSection_contDiffWithinAt` from upstream, all stated against the same `chartSectionDomain` and `extendedSection` the ladder uses; Mathlib's `fderiv_comp` composes in the order `(fderiv f (F y')).comp (fderiv F y')`, matching the statement.

10. **Equality first (question 7).** The chain rule is an identity, proved exactly. The kernel membership is the step that H3 consumes to define `holomorphicFormPullback` by `liftQ`; H3 (`holomorphic-form-pullback-presheaf`, open) carries the exact equalities `_mk`, `_restriction`, `_differential`, `_ofConstant`, `_wedge`.

11. **Non-vacuity (question 7b).** The smallest test is `HodgeLadder.chartEvaluation_map_holomorphicFunctionPullback_id`, which exists and yields upstream's `chartEvaluation_fixedChartTransition` (T1). A degenerate chain rule would make it yield a degenerate chart-change law, which upstream's lemma, applied on a chart overlap, contradicts. The elliptic test `elliptic-omega-cm` is still to come.

12. **Pin drift (question 8).** The candidate was built and checked at the current pin (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain` unchanged from `main` 5ff6c2e). No drift.

13. **Gaps (attack 5).** `isOpen_chart_pointMap_preimage` and `differentiableAt_chart_pointMap` are general facts about upstream's charted spaces: the chart reading of any `Point.map g` is complex differentiable, the analogue for morphisms of upstream's `analyticAt_fixedChartTransition`. They extend the `contMDiff_pointMap` row of the manifold category in `docs/gaps.md` and could clash with a future upstream pullback of analytic forms. The other declarations are about the ladder's `holomorphicFunctionPullback` and need no row. Required change 3.

## Required changes

1. **Ledger note.** In `ledger/ladder.json`, entry `holomorphic-form-chain-rule`, replace "Red team: docs/sketches/holomorphic-form-pullback.redteam.md (statement pass); proof red team pending." with "Red team: docs/sketches/holomorphic-form-pullback.redteam.md (statement pass); docs/sketches/holomorphic-form-chain-rule.redteam.md (proof pass with changes: the descent covers every chart pair; upstream's chartEvaluation_fixedChartTransition rederived for every open; H3's identity law in restriction form)."

2. **Convention status.** In `docs/conventions.md`, row "Pullback of holomorphic forms", replace "H2 at g = 𝟙 matched with upstream by `rfl` on F, H2a closed in scratch, statements elaborated" with "H2 at g = 𝟙 matched with upstream by `rfl` on F, H2a closed in scratch, statements elaborated; proof red team 2026-11-28 (`docs/sketches/holomorphic-form-chain-rule.redteam.md`): `chartEvaluation_map_holomorphicFunctionPullback` checked, exact, no sign; at g = 𝟙 it yields `chartEvaluation_fixedChartTransition` for every open".

3. **Gaps row.** In `docs/gaps.md`, manifold category (the table holding `HodgeLadder.contMDiff_pointMap`), add after that row:

   > | `HodgeLadder.isOpen_chart_pointMap_preimage`, `differentiableAt_chart_pointMap` (the chart reading e_z ∘ Point.map g ∘ e'⁻¹ of a morphism of smooth complex schemes is complex differentiable on the open set where it is defined) | `HodgeLadder.Hodge.HolomorphicFormChainRule` | 6 | the morphism analogue of upstream's `analyticAt_fixedChartTransition`, from `contMDiff_pointMap`; at a bump check upstream `Hodge/` and `ComplexPoint/` for a pullback of analytic forms or a chart-reading lemma for `Point.map`; rung `holomorphic-form-chain-rule` | 2026-11-28 |

4. **H3's identity law in restriction form.** The `= LinearMap.id` form times out (finding 6). In `ledger/ladder.json`, entry `holomorphic-form-pullback-presheaf`, replace "_id (holomorphicFormPullback (𝟙 X) V p = LinearMap.id, from Algebra.DeRham.map_id)" with "_eq_restriction (for g : X ⟶ X with hg : ∀ x, Point.map g x = x, holomorphicFormPullback g V p = holomorphicFormRestriction X d (homOfLE (pointMap_preimage_le hg V)).op p, through holomorphicFunctionPullback_eq_restriction) and _id (its instance at 𝟙 X by Point.map_id); the form = LinearMap.id times out in elaboration (red team docs/sketches/holomorphic-form-chain-rule.redteam.md, finding 6)". In `docs/sketches/holomorphic-form-pullback.md`, H3 row, replace "`holomorphicFormPullback_id` (`holomorphicFormPullback (𝟙 X) V p = LinearMap.id`)" with "`holomorphicFormPullback_eq_restriction` and `holomorphicFormPullback_id` (restriction form, red team `holomorphic-form-chain-rule` finding 6)". In the `de-rham-hypercohomology-pullback` note, "check the map at g = 𝟙 with holomorphicFormPullback_id" stays; that identity law is now the restriction form. The text below elaborated verbatim in P13 against a scratch `holomorphicFormPullback` defined as `(chartEvaluationKernel Y e (op V) p).liftQ ((chartEvaluationKernel X d (op ((Opens.map (Cup.pointMap g)).obj V)) p).mkQ.comp (Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p)) _`, with `X : Over (Spec ↧ℂ)`, `{d : ℕ}`, `[SmoothOfRelativeDimension d X.hom]` in scope:

   ```lean
   /-- A morphism `g : X ⟶ X` that fixes every complex point has `g⁻¹ V ≤ V`. -/
   theorem pointMap_preimage_le {g : X ⟶ X} (hg : ∀ x, Point.map g x = x)
       (V : Opens (TopCat.of (ComplexPoint X))) : (Opens.map (Cup.pointMap g)).obj V ≤ V :=
     fun x hx => by
       have : Point.map g x ∈ (V : Set (ComplexPoint X)) := hx
       rwa [hg x] at this

   /-- Pullback of functions along a morphism fixing every complex point is restriction. -/
   theorem holomorphicFunctionPullback_eq_restriction {g : X ⟶ X}
       (hg : ∀ x, Point.map g x = x) (V : Opens (TopCat.of (ComplexPoint X))) :
       holomorphicFunctionPullback (d := d) (e := d) g V =
         holomorphicRestrictionAlgHom X d (homOfLE (pointMap_preimage_le hg V)).op := by
     apply AlgHom.ext
     intro f
     apply ContMDiffMap.ext
     intro x
     exact congrArg f.1 (Subtype.ext (hg x.1))

   /-- Pullback of Kähler forms along a morphism fixing every complex point is restriction. -/
   theorem map_holomorphicFunctionPullback_eq_formRestriction {g : X ⟶ X}
       (hg : ∀ x, Point.map g x = x) (V : Opens (TopCat.of (ComplexPoint X))) (p : ℕ) :
       Algebra.DeRham.map ℂ (holomorphicFunctionPullback (d := d) (e := d) g V) p =
         formRestriction X d (homOfLE (pointMap_preimage_le hg V)).op p := by
     rw [formRestriction, holomorphicFunctionPullback_eq_restriction hg V]

   /-- Pullback of holomorphic forms along a morphism fixing every complex point is
   restriction. -/
   theorem holomorphicFormPullback_eq_restriction {g : X ⟶ X}
       (hg : ∀ x, Point.map g x = x) (V : Opens (TopCat.of (ComplexPoint X))) (p : ℕ) :
       holomorphicFormPullback (d := d) (e := d) g V p =
         holomorphicFormRestriction X d (homOfLE (pointMap_preimage_le hg V)).op p := by
     apply Submodule.linearMap_qext
     unfold holomorphicFormPullback holomorphicFormRestriction
     rw [Submodule.liftQ_mkQ, Submodule.liftQ_mkQ,
       map_holomorphicFunctionPullback_eq_formRestriction hg V]

   /-- **Identity law.** Along `𝟙 X`, pullback of holomorphic forms is restriction from `V` to
   its preimage along the identity, which is `V` as a set. -/
   theorem holomorphicFormPullback_id (V : Opens (TopCat.of (ComplexPoint X))) (p : ℕ) :
       holomorphicFormPullback (d := d) (e := d) (𝟙 X) V p =
         holomorphicFormRestriction X d
           (homOfLE (pointMap_preimage_le (g := 𝟙 X) (fun x => Point.map_id x) V)).op p :=
     holomorphicFormPullback_eq_restriction (fun x => Point.map_id x) V p
   ```

   Keep the Kähler-form step as its own lemma: merging it into one `rw` after `unfold` (`rw [Submodule.liftQ_mkQ, Submodule.liftQ_mkQ, formRestriction, holomorphicFunctionPullback_eq_restriction hg V]`) times out at `isDefEq` (200000, probe P12). This text, verbatim, elaborates (P13). Do not state `holomorphicFormPullback (𝟙 X) V p = LinearMap.id`, `= θ`, or a version with `eqToHom rfl` on the pullback's target: each sets a form over the preimage open against one over `V` and times out. `pointMap_preimage_le` and `holomorphicFunctionPullback_eq_restriction` are general enough to sit in H3's module; `HodgeLadder.Hodge.HolomorphicFunctionPullback` is checked and should stay unedited.

## Optional

- O1. The module docstring and the ledger note could say that `chartEvaluation_map_holomorphicFunctionPullback_id_left` is the chart-level identity law that H3's restriction form replaces at the quotient level, so H3's prover does not retry the `map_id` rewrite.

## Attempts that failed

- P1b, P6: direct `rfl` between the `Form` and `Algebra ℂ` types over the preimage along 𝟙 and over `V` (timeout at `whnf`).
- P1c: `rw [holomorphicFunctionPullback_id, Algebra.DeRham.map_id]` toward `LinearMap.id` (timeout).
- P2b, P2c, P7 (W1 to W3), P9: the form and quotient levels with `formRestriction` or `holomorphicFormRestriction` along `eqToHom rfl` on the right and the pullback along `𝟙 X` on the left; the statements time out before any proof runs, with and without `(e := d)`.
- P12: the quotient-level identity with the Kähler-form step merged into one `rw` (timeout); split in P13.
- P11 (T3), first two attempts: `simp` normalized `extChartAt` to `chartAt` before `chartSection_apply_of_mem` applied; fixed by rewriting with it first.
