# Red team: `smooth-relative-dimension` (checked pass, G0 of `smooth-tied-charts`)

Verdict: **pass with changes** (three required changes, exact text at the end; four optional items; no statement is weakened).

Candidate: commit `a5e949b` on `track/smooth-relative-dimension`, upstream pin `2ead713` (`lakefile.toml`, `lake-manifest.json` and the package checkout agree). Files: `HodgeLadder/General/SmoothRelativeDimension.lean` (three declarations), `HodgeLadder/Tests/SmoothRelativeDimensionP1p1.lean` (three declarations), with the ledger entry, the roadmap row and a `docs/gaps.md` row. Probes in a private scratch directory under the worktree, deleted at the end of the pass. Short pass, 2026-11-28.

## Findings

1. **Literature statement (item 1).** For a morphism f : X → Y of nonsingular varieties over an algebraically closed field with n = dim X − dim Y, f is smooth of relative dimension n exactly when Ω_{X/Y} is locally free of rank n, exactly when the tangent maps at closed points are surjective [Hartshorne, *Algebraic Geometry*, III Prop. 10.4; not in `docs/references.md`, unverified]. The rung is the direction "smooth implies relative dimension dim X − dim Y", which holds pointwise for any smooth morphism between schemes smooth of pure dimension over a field, because the relative dimension at x is the dimension of the fibre through x and dimensions add along flat morphisms of finite type [`Stacks`, tags unverified]. Field by field:

   | Literature | Lean (`HodgeLadder.smoothOfRelativeDimension_sub`) |
   |---|---|
   | ground field k algebraically closed | `Over (Spec ↧ℂ)` |
   | source X nonsingular of dimension n′ | `X′`, `[IsIntegral X′.left]`, `[SmoothOfRelativeDimension d′ X′.hom]`; `d′ = dim X′.left` by upstream `SmoothOfRelativeDimension.dim_eq` |
   | target Y nonsingular of dimension m | `X`, `[SmoothOfRelativeDimension d X.hom]`; no integrality of X (finding 3) |
   | f smooth | `[Smooth g.left]` (Mathlib, locally standard smooth on affine charts) |
   | f smooth of relative dimension n′ − m | `d ≤ d′ ∧ SmoothOfRelativeDimension (d′ − d) g.left`, Mathlib's class: around every source point, affine charts on which `g.appLE` is standard smooth of relative dimension `d′ − d` |

   Mathlib's `SmoothOfRelativeDimension` is the relative-dimension class of the literature (its docstring and the `HasRingHomProperty` instance with `Locally (IsStandardSmoothOfRelativeDimension n)`). The Lean statement matches the literature's direction with weaker hypotheses on X.

2. **Hypotheses satisfiable (item 2).** Yes, by the rung's own tests at `pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹` (d = 1, d′ = 2) and at `𝟙 ℙ¹` (d = d′ = 1). `IsIntegral p1p1.left` and both relative-dimension instances come from `HodgeLadder.Tests.P1p1Witness` (rung `p1p1-witness`, checked). `smooth_prodFst_p1p1` is the base-change argument the `smooth-tied-charts` red team named (finding 16 there).

3. **Dropped binders (attack 1).** The posted note lists only the per-declaration binders, and its title fixes X and X′ as smooth integral varieties. The Lean statement keeps `IsIntegral X′.left` and drops integrality of X and any smoothness of `X.hom` beyond the class. Both are unused in the proof: the relative dimension of `X.hom` enters only through Mathlib's `smoothOfRelativeDimension_comp` on `V ⟶ U ⟶ X ⟶ Spec ℂ`, and every `dim_eq` call is on an open of X′. Dropping them makes the statement stronger, and the posted form is an instance (`IsIntegral X.left` unused). Sound.

4. **Is `IsIntegral X′.left` needed? (attack 1).** Some hypothesis on X′ is needed, and nonemptiness is the part that matters. Checked in scratch: with X′ = ∅ (`Over.mk (Scheme.emptyTo (Spec ↧ℂ))`), X = ℙ¹, g = `Over.homMk (Scheme.emptyTo _) (Scheme.empty_ext _ _)`, the empty scheme is `SmoothOfRelativeDimension n` for every n (`⟨fun x ↦ isEmptyElim x⟩`), so `Smooth g.left` holds and the instance at d′ = 0 exists, while d = 1; so the first conjunct, stated without `IsIntegral X′.left`, is refuted (`example : ¬ (∀ X X′ g [Smooth g.left] d d′ [..] [..], d ≤ d′)`, compiles). The suggested counterexample "X′ = two components of different dimensions" is excluded by the hypothesis itself: `[SmoothOfRelativeDimension d′ X′.hom]` makes Ω of every nonzero affine chart free of rank d′ (Mathlib `IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential`), so X′ already has pure dimension d′ and the conclusion holds for it mathematically. Integrality is used for two things: `Nonempty X′.left` (the base point x₀ that fixes d ≤ d′) and `IsIntegral V` for the nonempty open V, which upstream's `dim_eq` requires. Mathematically `[Nonempty X′.left]` suffices; that is a stronger statement with no consumer (optional O4).

5. **Trivial truth (item 3).** The conclusion carries content. `SmoothOfRelativeDimension n f` with nonempty source fixes n (finding 4), and the test value 2 − 1 is reached by a real computation. Checked in scratch in nine lines, independent of the rung: `¬ SmoothOfRelativeDimension 0 (prod.fst : p1p1 ⟶ projectiveLine).left` (compose with `projectiveLine.hom`, rewrite by `Over.w`, then `dim_eq` at 0 + 1 and at 2 on `p1p1.hom`, `omega`). So the class of the test conclusion is false at the wrong number. No hypothesis is unused: `Smooth g.left` supplies the charts (`Smooth.exists_isStandardSmooth`), the two relative-dimension instances enter the two factorizations, and `IsIntegral X′.left` enters as in finding 4.

6. **Route honesty (attack 2).** The proof is a sound kernel argument with no hidden dependence on what `dim` means: `e₁ : dim V = n + (0 + d)` and `e₂ : dim V = 0 + d′` are two instances of the same upstream theorem on the same scheme, so `n + d = d′` follows whatever value `dim` takes. The square `g.resLE U V e ≫ U.ι ≫ X.hom = V.ι ≫ X′.hom` is `Scheme.Hom.resLE_comp_ι_assoc` with `Over.w`. Open immersions are relative dimension 0 (Mathlib instance at priority 900), hence the `0 + d` and `0 + d′`. The route differs from the posted note (no basic-open shrink; the shrink happens inside Mathlib's `smoothOfRelativeDimension_comp`), and the ledger's "Checked" sentence says so. Fine.

7. **Duplicate of an upstream lemma (attack 4, decision 0011).** `HodgeLadder.smoothOfRelativeDimension_resLE` is upstream's `AlgebraicGeometry.smoothOfRelativeDimension_resLE_of_isStandardSmooth` (`HodgeConjecture/Lemmas/AlgebraicGeometry/Smooth/AffineRelativeDimension.lean:32`): same binders, same conclusion, the same five-line proof up to `have`/`let`. Checked in scratch: the module compiles with the local theorem deleted, the import switched to `HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension` (which re-exports `Equidimensional`), and the call replaced by the upstream name; the layer stays 0. Decision 0011 keeps the rule that the ladder does not reprove what the pin has, so the local copy goes (required change 2). `python3 tools/pinwalk.py --clash` on the upstream tree does not flag it, because the names differ by the `_of_isStandardSmooth` suffix.

8. **Mathlib and upstream equivalents of the main result (attack 4).** None at the pin. Mathlib `AlgebraicGeometry/Morphisms/Smooth.lean` has `smoothOfRelativeDimension_comp`, the base-change instances and the open-immersion instance; `RingTheory/Smooth/StandardSmoothCotangent.lean` has the ring-level uniqueness `IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential` (and `Algebra.IsStandardSmooth.relativeDimension`); none is a scheme-level cancellation. Upstream's `Smooth.exists_smoothOfRelativeDimension`, `isStandardSmoothOfRelativeDimension_eq` and `SmoothOfRelativeDimension.of_isIntegral` are stated for maps to `Spec ℂ` only (`Equidimensional.lean:51`, `variable {X : Scheme} (f : X ⟶ Spec ↧ℂ)`); `DimensionFormula.lean` and `CatenaryDimension.lean` bound Krull dimensions and give no cancellation. The gaps row should name the Kähler-rank neighbour (required change 2 text).

9. **Checker (item 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`; the six named declarations each print `[Classical.choice, Quot.sound, propext]`. They are the ones the ledger means: `smoothOfRelativeDimension_sub` has the type in finding 1 (`#check` in scratch), the helper and the chart lemma are its two steps, and the three tests are the `pr₁` smoothness, the `pr₁` value and the identity value. After required change 2 the list has five names.

10. **Conventions (item 6).** No sign. Normalizations used: the relative dimension is a natural number fixed by Mathlib's class; `d′ − d` is truncated subtraction in ℕ, guarded by the first conjunct, so truncation is inactive; `smoothOfRelativeDimension_comp` writes f ≫ g in diagrammatic order with f's number first (`n + m`), which the proof's `n + (0 + d)` follows; upstream's `dim` is `TopologicalSpace.dim` and enters only through `dim_eq`. The truth of the result depends on the number d′ − d (it is an identification of a natural number), and G2 consumes it as d′ = r + d. `docs/conventions.md` has the row "Relative dimension of a one-equation presentation" (rung `elliptic-curve-smooth`) and no row for the relative dimension of a morphism between smooth schemes. Required change 3 adds it.

11. **Equality first (item 7).** The content is the exact identity n + d = d′ on every standard smooth chart of g, assembled into the class at d′ − d. Proved exactly; no scalar or bound enters. The rung is an identification of a number, so no inclusion target is involved.

12. **Non-vacuity (item 7b).** The smallest test that fails if the conclusion were trivially true is `¬ SmoothOfRelativeDimension 0 (prod.fst : p1p1 ⟶ projectiveLine).left` (finding 5). It is absent from the test module; the existing tests prove the positive value only. Recommended as O1 with the scratch proof.

13. **Pin drift (item 8).** None: the rung was built and checked at `2ead713`, the current pin. Upstream inputs for the drift list: `SmoothOfRelativeDimension.dim_eq` (`Equidimensional.lean:146`) and, after required change 2, `smoothOfRelativeDimension_resLE_of_isStandardSmooth` (`AffineRelativeDimension.lean:32`). Mathlib inputs: `SmoothOfRelativeDimension`, `smoothOfRelativeDimension_comp`, `Smooth.exists_isStandardSmooth`, `RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension` (upstream, `Equidimensional.lean:55`), `Scheme.Hom.resLE_comp_ι_assoc`. A change of `dim` cannot alter truth (finding 6); a change of `SmoothOfRelativeDimension` would, and the convention row names it.

14. **Contributors (attack 3).** The ledger entry reads `["H0-LawJik"]`. Agent-written rungs on the ladder record `claude-code` (133 entries, including the recent `segre-general`, `elliptic-curve-points`, `holomorphic-adapted-chart`). Required change 1.

15. **Ledger note, roadmap and gaps row (attack 4).** The note's "Checked 2026-11-28" sentence describes the route accurately and names the binder change. The roadmap row is accurate. The gaps row sits in "Algebraic geometry and commutative algebra" (right category) at layer 0 (`python3 tools/pinwalk.py` prints 0 for all three declarations). Both the note and the gaps row name the local helper that required change 2 removes, so both get new text. The ledger title still says "smooth integral varieties", which describes a special case; optional O3.

## Required changes

1. **Contributor.** In `ledger/ladder.json`, entry `smooth-relative-dimension`, set `"contributors": ["claude-code"]`.

2. **Use upstream's chart lemma (decision 0011).**
   - `HodgeLadder/General/SmoothRelativeDimension.lean`: replace `public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional` by `public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension`; delete the theorem `smoothOfRelativeDimension_resLE` with its docstring; in `add_eq_of_isStandardSmoothOfRelativeDimension_appLE` replace `smoothOfRelativeDimension_resLE g.left hU hV e h` by `smoothOfRelativeDimension_resLE_of_isStandardSmooth g.left hU hV e h`. In the module docstring replace "then `g.resLE U V e : V ⟶ U` is smooth of relative dimension `n`" by "then `g.resLE U V e : V ⟶ U` is smooth of relative dimension `n` (upstream's `smoothOfRelativeDimension_resLE_of_isStandardSmooth`)", and delete the `Main results` bullet for `HodgeLadder.smoothOfRelativeDimension_resLE`.
   - `ledger/ladder.json`: remove `"HodgeLadder.smoothOfRelativeDimension_resLE"` from `declarations`; in `note` replace "g.resLE U V e is smooth of relative dimension n (smoothOfRelativeDimension_resLE)" by "g.resLE U V e is smooth of relative dimension n (upstream smoothOfRelativeDimension_resLE_of_isStandardSmooth, Lemmas/AlgebraicGeometry/Smooth/AffineRelativeDimension.lean)", and append " Red team docs/sketches/smooth-relative-dimension.redteam.md (pass with changes)."
   - `docs/gaps.md`: replace the row by

     `| `HodgeLadder.add_eq_of_isStandardSmoothOfRelativeDimension_appLE` (on a standard smooth chart of g of relative dimension n, n + d = d′), `smoothOfRelativeDimension_sub` (a smooth g : X′ ⟶ X over Spec ℂ with X′ integral and structure maps of relative dimensions d, d′ has d ≤ d′ and `SmoothOfRelativeDimension (d′ − d) g.left`) | `HodgeLadder.General.SmoothRelativeDimension` | 0 | the chart step uses upstream's `smoothOfRelativeDimension_resLE_of_isStandardSmooth` (`Lemmas/AlgebraicGeometry/Smooth/AffineRelativeDimension.lean`); the main result generalizes upstream's `Smooth.exists_smoothOfRelativeDimension` (`Lemmas/AlgebraicGeometry/Smooth/Equidimensional.lean`, maps to Spec ℂ only) to a smooth morphism between two smooth schemes over ℂ; Mathlib has `smoothOfRelativeDimension_comp` (`AlgebraicGeometry/Morphisms/Smooth.lean`) and the ring-level uniqueness `IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential` (`RingTheory/Smooth/StandardSmoothCotangent.lean`) and no scheme-level cancellation; at a bump check Mathlib `AlgebraicGeometry/Morphisms/Smooth.lean` and upstream `Lemmas/AlgebraicGeometry/Smooth/` for a constant-dimension or cancellation lemma for `SmoothOfRelativeDimension`; rung `smooth-relative-dimension` | 2026-11-28 |`

   Then rerun `python3 tools/check.py`.

3. **Conventions row.** Add to `docs/conventions.md`, after the row "Relative dimension of a one-equation presentation":

   `| Relative dimension of a smooth morphism between smooth schemes over ℂ | this repository, `HodgeLadder.smoothOfRelativeDimension_sub`, `add_eq_of_isStandardSmoothOfRelativeDimension_appLE` (`HodgeLadder/General/SmoothRelativeDimension.lean`, rung `smooth-relative-dimension`); Mathlib `SmoothOfRelativeDimension`, `smoothOfRelativeDimension_comp`; upstream `SmoothOfRelativeDimension.dim_eq`, `smoothOfRelativeDimension_resLE_of_isStandardSmooth` | the relative dimension is a natural number fixed per morphism by Mathlib's class (standard smooth of relative dimension n on affine charts around every source point); `smoothOfRelativeDimension_comp` reads f ≫ g in diagrammatic order with f's number first (n + m); the target's d is subtracted from the source's d′ in ℕ after d ≤ d′ is proved, so the truncation is inactive | no sign. The number d′ − d is load-bearing for `smooth-etale-coordinates` (G2: r = d′ − d new coordinates, d′ = r + d). An empty X′ carries the class at every n and then d ≤ d′ can fail, which is why X′ carries `IsIntegral` (nonemptiness, and `dim_eq` on nonempty charts) | read from source; checked in scratch: X′ = ∅, X = ℙ¹, d = 1, d′ = 0 refutes the first conjunct without `IsIntegral X′.left`, and `¬ SmoothOfRelativeDimension 0 (prod.fst : ℙ¹ × ℙ¹ ⟶ ℙ¹).left` (red team 2026-11-28, `smooth-relative-dimension`) |`

## Optional

- **O1. Negative test.** Add to `HodgeLadder/Tests/SmoothRelativeDimensionP1p1.lean` (checked in scratch at the pin), and list it in the ledger declarations:

  ```lean
  /-- The projection `ℙ¹ × ℙ¹ ⟶ ℙ¹` is not smooth of relative dimension `0`: the value `2 - 1` of
  `smoothOfRelativeDimension_prodFst_p1p1` is the only one. -/
  theorem not_smoothOfRelativeDimension_zero_prodFst_p1p1 :
      ¬ SmoothOfRelativeDimension 0 (prod.fst : p1p1 ⟶ projectiveLine).left := by
    intro h
    have hc : SmoothOfRelativeDimension (0 + 1)
        ((prod.fst : p1p1 ⟶ projectiveLine).left ≫ projectiveLine.hom) := inferInstance
    rw [Over.w] at hc
    have e₁ := SmoothOfRelativeDimension.dim_eq p1p1.hom (0 + 1)
    have e₂ := SmoothOfRelativeDimension.dim_eq p1p1.hom 2
    omega
  ```

- **O2. Docstring on integrality.** In the module docstring replace "only `X'.left` needs to be integral (for `dim_eq` on the open `V`)" by "the proof uses integrality of `X'.left` for a base point and for `dim_eq` on the open `V`; some hypothesis on `X'` is needed, since the empty scheme is smooth of every relative dimension and then `d ≤ d'` fails".
- **O3. Ledger title.** "A smooth morphism g : X′ ⟶ X over Spec ℂ with X′ integral and structure maps smooth of relative dimensions d, d′ has d ≤ d′ and SmoothOfRelativeDimension (d′ − d) g.left".
- **O4. Stronger form.** `[Nonempty X′.left]` in place of `[IsIntegral X′.left]` is true (finding 4) and would need a local-dimension form of `dim_eq`. No consumer needs it; do not post it unless G2 meets a reducible X′.

## Attempts

- Proving the conclusion from the hypotheses without `Smooth g.left` or without the relative-dimension instances: each is used (finding 5).
- Dropping `IsIntegral X′.left`: refuted by the empty source (finding 4, compiles).
- The two-component counterexample: excluded by `[SmoothOfRelativeDimension d′ X′.hom]` (finding 4).
- Vacuity of the test conclusion: refuted by the negative test (finding 5, compiles).
- Upstream duplicate: found and the replacement compiles (finding 7).

## Verdict

**pass with changes**: required changes 1 to 3.
