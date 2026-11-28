# Red team: `rect-argument-principle`

Date: 2026-11-28. Branch `track/rect-argument-principle` at `ae9c839`, one commit on `a2fa595`; the commit leaves `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` alone, and `main` (`ec4c8e2`) has the same pins. `git merge-tree` against `main` reports textual conflicts in `docs/gaps.md` and `docs/roadmap.md` only (adjacent rows added by `rect-periodic`); no declaration name clashes with `HodgeLadder.Rect.Periodic`. Target: `HodgeLadder/Rect/ArgumentPrinciple.lean` (module `HodgeLadder.Rect.ArgumentPrinciple`, root-imported, ledger `checked` with 9 declarations). Read: `python3 tools/next.py rect-argument-principle` and `weierstrass-order-sum`; `docs/sketches/weierstrass-two-to-one.md` (step 3, sub-rung table rows 3 and 7); `docs/sketches/rect-winding.redteam.md`; `docs/conventions.md` row "Rectangle boundary orientation"; Mathlib `Analysis/Meromorphic/{Divisor,Order,RCLike,FactorizedRational}.lean`, `Analysis/Calculus/LogDeriv.lean`, `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`; `docs/references.md`, `docs/gaps.md`, `ledger/ladder.json`.

**Verdict: pass with changes.** The sign is right: zeros count positive, poles negative, and the value is +2πi times the divisor sum for the counterclockwise boundary. Two computations that bypass `rectIntegral_logDeriv` give the same values as the candidate's tests (2πi for p, −2πi for p⁻¹), and two further tests through the theorem exercise multiplicity (p² gives 4πi) and a zero outside the rectangle (p − 5 gives 0). The statement is the sketch's, character for character. The consumer can supply every hypothesis for ℘ − c. Every declaration uses only `propext`, `Classical.choice`, `Quot.sound`. The changes: add the two independent sign tests to the file, add a conventions row for Mathlib's divisor and `logDeriv`, extend the gaps category's pin-walk diff line to `Analysis/Meromorphic/`, point the ledger note at this file, and resolve the two merge conflicts on rebase.

## Findings

1. **Sign (attack 1), reported first: correct.** Mathlib's `MeromorphicOn.divisor f U z` is `(meromorphicOrderAt f z).untop₀` when `MeromorphicOn f U` and `z ∈ U`, else `0` (`Divisor.lean:41`, `divisor_apply` at line 70). `meromorphicOrderAt f z₀ = n` iff `f z = (z − z₀)ⁿ • g z` near `z₀` with `g` analytic and `g z₀ ≠ 0` (`meromorphicOrderAt_eq_int_iff`, `Order.lean:97`), so a zero of multiplicity m has order +m (`meromorphicOrderAt_id_sub_const` gives 1) and a pole of order m has order −m (`meromorphicOrderAt_inv`). `logDeriv f = deriv f / f` (`LogDeriv.lean:32`), no sign. Locally f = (p − u)^d · g gives logDeriv f = d (p − u)⁻¹ + g′/g, and `rectIntegral_sub_inv` (counterclockwise, +2πi) turns each interior u into 2πi · d u. The candidate's statement has exactly this sign. Independent checks, compiled at the pin in a scratch file and deleted:
   - P1: `rectIntegral (logDeriv fun p : ℂ ↦ p) (-1 - I) (1 + I) = 2 * π * I` by `funext` to `fun p ↦ p⁻¹` and `rectIntegral_inv_square`, four lines, no use of `rectIntegral_logDeriv`.
   - P2: `rectIntegral (logDeriv fun p : ℂ ↦ p⁻¹) (-1 - I) (1 + I) = -(2 * π * I)` by `logDeriv (p⁻¹) = (−1) · p⁻¹` (`deriv_inv`, `field_simp`, with the junk case p = 0 by `simp`), `rectIntegral_const_mul` and `rectIntegral_inv_square`.
   These agree with `rectIntegral_logDeriv_id` and `rectIntegral_logDeriv_inv`, which derive through the main theorem, so the sign is now pinned twice (required change 1).
   - P4a (through the theorem): `rectIntegral (logDeriv fun p : ℂ ↦ p ^ 2) (-1 - I) (1 + I) = 2 * (2 * π * I)`, by `meromorphicOrderAt_pow` and `meromorphicOrderAt_id_eq`; multiplicity enters with its value.
   - P4b (through the theorem): `rectIntegral (logDeriv fun p : ℂ ↦ p - 5) (-1 - I) (1 + I) = 0`; the zero at 5 lies outside the square and contributes nothing, so the finsum is restricted to the open rectangle as stated.

2. **Statement against the literature (item 1).** The argument principle: for f meromorphic in a region Ω with zeros aⱼ and poles bₖ, each repeated by multiplicity, and a cycle γ homologous to zero in Ω avoiding them, (1/2πi)∮_γ f′/f dz = Σ n(γ, aⱼ) − Σ n(γ, bₖ) (Ahlfors, Complex Analysis, ch. 4, unverified; no key in `docs/references.md`; the sketch cites ch. 7, also unverified). Field by field: Ω is ℂ (`hf : Meromorphic f`, stronger than a region around the closed rectangle; enough for the consumer); "f not identically zero" is `hord`; γ is Mathlib's rectangle boundary with n = 1 inside (`rectIntegral_sub_inv`) and n = 0 outside (`rectIntegral_sub_inv_of_notMem`); "γ avoids zeros and poles" is `hbd`; the multiplicities are Mathlib's divisor, zeros +, poles −. `hbd` asks `AnalyticAt ℂ f p` of the function itself, which is stronger than order 0 because a Lean function can carry a junk value at a removable singularity; ℘ − c meets it at every boundary point off Λ (`PeriodPair.analyticOnNhd_weierstrassP`). The rung is the literature statement for rectangles, specialized to globally meromorphic f.

3. **Hypotheses (attack 2, item 2).** Satisfiable: the two tests and P4a, P4b instantiate them. The consumer can supply `hf` and `hord` for f = ℘ − c: probe P3 proves `Meromorphic (fun p ↦ L.weierstrassP p - c)` by `fun_prop` (Mathlib's `PeriodPair.meromorphic_weierstrassP` is tagged `fun_prop`) and `∀ u, meromorphicOrderAt (fun p ↦ L.weierstrassP p - c) u ≠ ⊤` from `Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall` (`Analysis/Meromorphic/RCLike.lean:28`) at u = 0, where `meromorphicOrderAt_add_eq_left_of_lt` and `PeriodPair.order_weierstrassP` give order −2 (the same computation as `HodgeLadder/General/WeierstrassSurjective.lean`, lines 51 to 56). `hbd` is the consumer's job: choose the rectangle so the boundary misses Λ and the c-points (rung `lattice-fundamental-rectangle`).

4. **Redundant hypotheses (attack 2).**
   - `hre`, `him`: unused, as the docstring says. Probe P6 compiled a copy of the theorem with both binders deleted and the linter option removed; it checks with no warning. The docstring's reason is correct: if z.re ≥ w.re or z.im ≥ w.im the open rectangle is empty, `hbd` covers the closed rectangle, f has no zero or pole there, and both sides are 0.
   - `hord`: derivable from `hf` and `hbd`. Probe P5: z itself lies in the boundary set (z.re ∉ Ioo z.re w.re), `hbd z` gives order 0 at z, and `Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall` spreads finite order to every point, in eight lines.
   Recommendation: keep the statement as posted. The consumer has `hre`, `him` and `hord` in hand, and the corner order documents the orientation reading. The `set_option linter.unusedVariables false in` is scoped to that one declaration and is acceptable; `_hre`, `_him` would also work and would change only the binder names. A corollary without `hre`, `him`, `hord` is a strictly stronger statement and is optional (O1).

5. **Divisor and finite support (attack 3).** `divisor f univ` is the right object: f is meromorphic on `univ`, so `divisor_apply` reads it as the order at every point, and the consumer's statement sums the same `divisor (fun p ↦ L.weierstrassP p - c) univ`. The finsum `∑ᶠ u ∈ O, ((divisor f univ u : ℤ) : ℂ)` would be junk 0 on infinite support; the proof shows the support inside the open rectangle is finite (`divisor_ball_support_finite`, Mathlib `Divisor.lean:112`, on the ball U), so the finsum is the true finite sum. The consumer will need that finiteness again to turn the ℂ-valued finsum into the ℤ-valued `Finset` sum of `weierstrassP_sub_order_sum`; `MeromorphicOn.divisor_support_finite_of_subset` (`Divisor.lean:99`) on a closed ball gives it directly. The cast ℤ → ℂ is `Int.cast`, no scalar.

6. **Vacuity (item 3, item 7b).** The conclusion is an equation with a nonzero right side in the tests; nothing unfolds to `True`, there is no `ℕ∞` coercion and no empty index type. The junk value ⊤ ↦ 0 of `untop₀` is excluded by `hord`; the junk value 0 of `logDeriv` where f = 0 and of `deriv` where f is not differentiable are kept off the boundary by `hbd`. The smallest tests that fail if the statement were trivial are P1 with `rectIntegral_logDeriv_id` (2πi from both routes) and P4b (0 for a zero outside). I did not find a short proof of the theorem that avoids the factorization.

7. **Equality first (item 7).** The rung is an identity, proved exactly with value `2 * π * I * ∑ᶠ …`, no scalar.

8. **Mathlib equivalents (attack 4).** None at the pin: `grep -riE "argument principle|residue theorem"` over Mathlib is empty, and no lemma combines `logDeriv` with `circleIntegral` or an interval integral. Mathlib has the ingredients the proof uses (`MeromorphicOn.extract_zeros_poles`, `Function.FactorizedRational`, `logDeriv_fun_prod`, `logDeriv_fun_zpow`, `MeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds`). The local copy is justified under decision 0011.

9. **Proof review.** The factorization is taken on the ball U, and the divisor on U agrees with the divisor on `univ` at points of U (`hdd`), so the two divisors in the proof name the same numbers. At a boundary point p the codiscrete equality `f = φ • g` becomes an equality near p because both sides are analytic there (`MeromorphicNFAt` on each side), which is the step the sketch flagged; `rectIntegral_congr` then needs agreement on the boundary only. Points of S on the boundary are excluded by `hdB`; interior points go to `rectIntegral_sub_inv`, points of U outside the closed rectangle to `rectIntegral_sub_inv_of_notMem`; the same corner order as `rect-winding`, no sign flip.

10. **Checker and pins (items 5, 8).** The worktree olean postdates the source (08:48:18 against 08:47:32). `python3 tools/check.py --no-build` ends "ACCEPTED: all checks passed" and reports `[Classical.choice, Quot.sound, propext]` for each of the 9 ledger declarations, which are the 9 public theorems of the file under the names the ledger lists. No upstream definition is used; the Mathlib pin is the same on the branch and on `main`, so there is no drift to diff.

11. **Placement and bookkeeping (attack 5).** `HodgeLadder/Rect/ArgumentPrinciple.lean` is the module the `rect-winding` red team asked for. The gaps row sits under "Manifolds, charts and analytic functions" next to the `rect-winding` row; its grep claim is accurate. That category's "Diff at a bump" line names `Analysis/Complex/CauchyIntegral.lean` and not `Analysis/Meromorphic/`, where a Mathlib argument principle or a change to `divisor` or `extract_zeros_poles` would appear (required change 3). `docs/conventions.md` has no row for the divisor sign, which this rung's value depends on (required change 2). The ledger note does not yet name this file (required change 4). The test docstrings say the value is that of `rectIntegral_inv_square`, which is true, while their proofs go through the main theorem; the new direct tests make the comparison explicit.

12. **Consumer fit (`weierstrass-order-sum`).** The consumer applies this rung with f = ℘ − c on a fundamental rectangle (a, a + 1 + ω₂.im · I) and `rect-periodic` to get 0 on the left, so the orientation factor drops out and the conclusion Σ divisor = 0 is insensitive to the overall sign of `rectIntegral`. The count "c-points total 2" depends on the relative sign of zeros and poles, which comes from Mathlib's divisor on both sides (the −2 at Λ is the same `meromorphicOrderAt`), so it is consistent. The two corners (a + 1 + ω₂.im * I).re = a.re + 1 and .im = a.im + ω₂.im give `hre`, `him` from 0 < 1 and 0 < ω₂.im.

## Required changes

1. Add to `HodgeLadder/Rect/ArgumentPrinciple.lean`, after `rectIntegral_logDeriv_inv`, list them under "Main results", and add both names to the ledger `declarations`:

```lean
/-- Independent test of the zero sign: `logDeriv` of the identity is `p ↦ p⁻¹`, so the boundary
integral is `rectIntegral_inv_square`, with no use of `rectIntegral_logDeriv`. It agrees with
`rectIntegral_logDeriv_id`. -/
theorem rectIntegral_logDeriv_id_direct :
    rectIntegral (logDeriv fun p : ℂ ↦ p) (-1 - I) (1 + I) = 2 * π * I := by
  have : logDeriv (fun p : ℂ ↦ p) = fun p ↦ p⁻¹ := by
    funext p; simp [logDeriv_apply, div_eq_mul_inv]
  rw [this, rectIntegral_inv_square]

/-- Independent test of the pole sign: `logDeriv` of `p ↦ p⁻¹` is `p ↦ −p⁻¹`, so the boundary
integral is `−rectIntegral_inv_square`, with no use of `rectIntegral_logDeriv`. It agrees with
`rectIntegral_logDeriv_inv`. -/
theorem rectIntegral_logDeriv_inv_direct :
    rectIntegral (logDeriv fun p : ℂ ↦ p⁻¹) (-1 - I) (1 + I) = -(2 * π * I) := by
  have : logDeriv (fun p : ℂ ↦ p⁻¹) = fun p ↦ (-1) * p⁻¹ := by
    funext p
    by_cases hp : p = 0
    · simp [logDeriv_apply, hp]
    · rw [logDeriv_apply, deriv_inv]; field_simp
  rw [this, rectIntegral_const_mul, rectIntegral_inv_square]; ring
```

2. Add this row to the register in `docs/conventions.md`, after "Rectangle boundary orientation":

| Divisor and logarithmic derivative | Mathlib `MeromorphicOn.divisor` (`Analysis/Meromorphic/Divisor.lean`), `meromorphicOrderAt` (`Analysis/Meromorphic/Order.lean`), `logDeriv` (`Analysis/Calculus/LogDeriv.lean`); used by `HodgeLadder.Rect.rectIntegral_logDeriv` (rung `rect-argument-principle`) | `divisor f U z = (meromorphicOrderAt f z).untop₀` for f meromorphic on U and z ∈ U, else 0; the order is n when f z = (z − z₀)ⁿ • g z near z₀ with g analytic and g z₀ ≠ 0, so a zero of multiplicity m counts +m and a pole of order m counts −m; order ⊤ (f locally zero) reads as 0, which `hord` excludes; `logDeriv f = deriv f / f`, value 0 where f = 0 | the value 2πi · Σ divisor of `rect-argument-principle` (an equality; a flipped divisor sign negates it); the total order 2 of the c-points in `weierstrass-order-sum` against the order −2 of ℘ − c at Λ (`PeriodPair.order_weierstrassP`, the same `meromorphicOrderAt`) | checked at the pin: `rectIntegral_logDeriv_id` and `rectIntegral_logDeriv_id_direct` (simple zero, 2πi), `rectIntegral_logDeriv_inv` and `rectIntegral_logDeriv_inv_direct` (simple pole, −2πi) (red team 2026-11-28) |

3. In `docs/gaps.md`, append `Analysis/Meromorphic/Divisor.lean`, `Analysis/Meromorphic/FactorizedRational.lean` to the Mathlib list of the "Diff at a bump" line of the category holding the `HodgeLadder.Rect.ArgumentPrinciple` row (on `main` that line already ends its Mathlib list with `MeasureTheory/Integral/IntervalIntegral/Periodic.lean`).

4. In `ledger/ladder.json`, rung `rect-argument-principle`, replace the note's sentence beginning "Value +2πi · Σ divisor, counterclockwise" through "simple pole, −2πi)." with:

   "Value +2πi · Σ divisor, counterclockwise (row "Rectangle boundary orientation"); zeros positive, poles negative (row "Divisor and logarithmic derivative"): tests rectIntegral_logDeriv_id (simple zero, 2πi) and rectIntegral_logDeriv_inv (simple pole, −2πi) through the theorem, and rectIntegral_logDeriv_id_direct, rectIntegral_logDeriv_inv_direct from rectIntegral_inv_square without it. Red team: docs/sketches/rect-argument-principle.redteam.md (pass with changes)."

5. Rebase on `main` and resolve the conflicts in `docs/gaps.md` (keep both the `rect-periodic` row and this rung's row, the latter after it) and `docs/roadmap.md` (keep `main`'s `rect-periodic` row `checked` and this branch's `rect-argument-principle` row); rerun `python3 tools/check.py`.

## Optional changes

- O1. A stronger corollary with no `hre`, `him`, `hord`, proved from the theorem by the argument of finding 4 (P5 for `hord`; for `hre`, `him` copy the proof, which checks without them, or split on the corner order). The posted statement stays as it is.
- O2. The tests P4a (`p ^ 2`, value `2 * (2 * π * I)`) and P4b (`p - 5`, value `0`) as declarations, to exercise multiplicity and the outside branch through the theorem.
- O3. A consumer note on `weierstrass-order-sum`: get `hf` by `fun_prop`, `hord` from `Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall` and the order −2 at 0, and finite support for the ℤ-valued sum from `MeromorphicOn.divisor_support_finite_of_subset` on a closed ball.

## What I tried

- P1, P2 (independent sign tests): compiled. P3 (`hf`, `hord` for ℘ − c): first attempts with dot notation `hm.exists_…` failed because `Meromorphic` unfolds to a ∀; the full name with the import `Mathlib.Analysis.Meromorphic.RCLike` works. P4a, P4b: compiled after replacing a nonexistent `meromorphicOrderAt_fun_pow` with `change` to `(fun p ↦ p) ^ 2` and `meromorphicOrderAt_pow`. P5 (`hord` redundant): compiled. P6 (theorem without `hre`, `him`): compiled with no linter warning.
- A ten-line proof of the theorem: not found; every route I tried needs the local factorization.
