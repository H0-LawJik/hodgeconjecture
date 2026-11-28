# Red team: `weierstrass-order-sum`

Date: 2026-11-28. Branch `track/weierstrass-order-sum` at `76a6ae9`, one commit on `main` (`4d70ca0`, also the merge base). The commit leaves `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` alone. Issue #312, sub-rung 7 of `docs/sketches/weierstrass-two-to-one.md`. Probes ran in a scratch directory under the worktree with `lake env lean` (about 5 s each) and were deleted afterwards.

**Verdict: pass with changes.** The statement is the sketch's row 7 word for word, an exact equality in ℤ, and it carries the content sub-rung 8 needs: from it the full `weierstrassP_eq_iff` for every period pair and the test `℘(ω₁/2) ≠ ℘(ω₂/2)` elaborate in scratch with no `sorry`, using two small lemmas of sub-rung 8 (both also proved in scratch) and `period-pair-normalize`. The sign is pinned by an independent positivity lemma. The changes: a forced card-2 test, a module rename that keeps "order sum" in one path component, a gaps diff line that names the Mathlib files the proof uses, a conventions row update, and ledger notes that hand sub-rung 8 its path.

## Findings

1. **The statement against the sketch (attack 2).** Clause by clause against row 7 of the sketch's sub-rung table: (i) `∀ u ∈ F, u ∉ L.lattice ∧ L.weierstrassP u = c`, (ii) `∀ u ∈ F, ∀ v ∈ F, u - v ∈ L.lattice → u = v`, (iii) `∀ z ∉ L.lattice, L.weierstrassP z = c → ∃ u ∈ F, z - u ∈ L.lattice`, (iv) `∑ u ∈ F, divisor (fun p ↦ L.weierstrassP p - c) univ u = 2`. All four are identical, with the same hypotheses `h₁ : L.ω₁ = 1`, `h₂ : 0 < L.ω₂.im` and `c` arbitrary. The divisor is Mathlib's `MeromorphicOn.divisor` on `univ`, which at a point agrees with the divisor on any open neighbourhood (both are `(meromorphicOrderAt f u).untop₀`, `divisor_apply`), so `univ` loses nothing. The existential over `F` does not let the value float: clauses (i) to (iii) make `F` a complete, irredundant set of representatives of the `c`-points modulo Λ, and the divisor of ℘ − c is Λ-periodic (probe P1a, `divisor_add_coe`, eight lines from Mathlib's `meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt`), so every such `F` has the same sum.

2. **Against the literature (item 1).** `Silverman2009` ch. VI (locator unverified): for a nonconstant elliptic function, the orders at the points of a fundamental parallelogram sum to 0, and ℘ has a single double pole there, so ℘ − c has order 2, counted with multiplicity, for every c. The Lean form is that statement for f = ℘ − c with the pole's −2 moved to the right side and the parallelogram replaced by a set of representatives off Λ. The restriction ω₁ = 1, Im ω₂ > 0 is the normalization of sub-rung 6; probe P1c transfers the consequence to every `PeriodPair` through `Period.exists_normalized`, so the restriction costs nothing downstream.

3. **Hypotheses satisfiable (item 2).** `Period.gaussianPair` meets `h₁` by `rfl` and `h₂` by `simp`; the candidate's test and probes P2, P3 instantiate them. Every period pair reduces to one that meets them (P1c).

4. **Trivial truth (item 3).** Attempts, all failed: `F = ∅` makes the sum 0; a junk divisor (a function not meromorphic on `univ` has divisor 0) would make every sum 0, and ℘ − c is meromorphic by `fun_prop`; the order ⊤ case (`untop₀ ⊤ = 0`) is excluded by `meromorphicOrderAt_weierstrassP_sub_ne_top`; the value is in ℤ, so no `ℕ∞` coercion enters; `h₁` and `h₂` are used to build the rectangle; Mathlib's junk value ℘ = 0 on Λ is kept out of `F` by clause (i), which matters at c = 0. No proof under ten lines exists short of the counting argument.

5. **The statement serves sub-rung 8 (attack 1).** Elaborated in scratch, all sorry-free (Appendix):
   - P1b `eq_imp_normalized`: for ω₁ = 1, Im ω₂ > 0 and z, w ∉ Λ, ℘ z = ℘ w → z − w ∈ Λ ∨ z + w ∈ Λ. Take F for c = ℘ w and representatives u of w, u′ of −w, v of z. If 2w ∈ Λ, the divisor at u equals the divisor at w (P1a), which is at least 2, so the bound `D u + #(F.erase u) ≤ 2` empties `F.erase u` and v = u. If 2w ∉ Λ, then u ≠ u′ (their difference is 2w modulo Λ), `F.erase u` has at most one element and holds u′, so v ∈ {u, u′}.
   - P1c `eq_imp`: the same for every `PeriodPair`, by `Period.exists_normalized` (μ z ∈ Λ′ ↔ z ∈ Λ and ℘′(μ z) = μ⁻² ℘(z)).
   - `eq_iff`: the reverse direction by `weierstrassP_add_coe` and `weierstrassP_neg`, so `weierstrassP_eq_iff` as stated in the sketch compiles.
   - `half_ne`: ℘(ω₁/2) ≠ ℘(ω₂/2) for every pair, from `eq_iff` and Mathlib's `mul_ω₁_add_mul_ω₂_mem_lattice` at (1/2, ∓1/2).
   - P3 `half_card_one`: at the 2-torsion value ℘(1/2), `F.card = 1`; P2 (below) gives `F.card = 2` with every divisor 1 at c = ℘(1/4).
   Sub-rung 8 still needs, beyond assembly: `divisor_add_coe` (Λ-periodicity of the divisor), `derivWeierstrassP_eq_zero_of_two_mul_mem` (℘′ w = 0 when 2w ∈ Λ, from `derivWeierstrassP_add_coe` at −w and `derivWeierstrassP_neg`, three lines), and `two_le_divisor_of_two_mul_mem` (from `natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero`, `iteratedDeriv_one`, `deriv_sub_const`, `PeriodPair.deriv_weierstrassP`, about twenty lines). The Appendix holds about 150 lines that close the parent's two statements together with the existing `weierstrassP_surjOn`; sub-rung 8 is one prover session (required change 5).

6. **Nonvacuity tests (item 7b).** `gaussianPair_order_sum_zero` restates `weierstrassP_sub_order_sum_card` at (1, i), c = 0; it does not force a particular count. The smallest test that fails if the total were anything other than 2 and the classes were not separated is P2: for ω₁ = 1, Im ω₂ > 0 and c = ℘(1/4), the theorem forces `F.card = 2` and divisor 1 at every point of `F` (1/4 and −1/4 are distinct classes since 1/2 ∉ Λ; each term is at least 1 by `divisor_weierstrassP_sub_pos`; the sum is 2). It elaborates in 45 lines from the candidate's declarations and Mathlib's `mul_ω₁_add_mul_ω₂_mem_lattice` only, with a one-line Gaussian instance (required change 2). It does not exist in the candidate.

7. **Signs and normalizations (item 6).**
   - Divisor sign: Mathlib's `divisor`, zeros +m, poles −m (row "Divisor and logarithmic derivative"). The equality is sign-sensitive: under the opposite convention the c-points would total −2. Two kernel-checked lemmas pin the sign independently of the sum: `divisor_weierstrassP_sub_of_mem` (−2 on Λ, from Mathlib's `PeriodPair.order_weierstrassP`, the same `meromorphicOrderAt`) and `divisor_weierstrassP_sub_pos` (positive at c-points, from `AnalyticOnNhd.divisor_nonneg`). Both match the source.
   - Rectangle orientation: drops out, since the periodic boundary integral is 0 (row "Rectangle boundary orientation" already names this rung).
   - Junk value ℘ = 0 on Λ: enters neither the divisor (`meromorphicOrderAt` reads a punctured neighbourhood, so ℘ − c has order −2 on Λ for every c) nor the integral (the boundary misses Λ). The row "Weierstrass ℘ of a period pair" does not yet say so (required change 4).
   - Lattice basis: only through `h₁`, `h₂`; the statement depends on the set Λ, and P1c removes the normalization.
   No borrowed result carries a convention other than Mathlib's own.

8. **Equality first (item 7).** The rung is an exact identity in ℤ with no scalar. It is a step toward `weierstrassP_eq_iff`, ledger rung `weierstrass-two-to-one` (open), whose statement elaborates from it (finding 5).

9. **Mathlib equivalents (attack 4).** At the pin `Analysis/SpecialFunctions/Elliptic/` holds one file, `Weierstrass.lean`, with no occurrence of `divisor` and no order-sum, degree or value-count statement; no residue theorem or argument principle anywhere in Mathlib (grep `residue theorem`, `argument principle`, `doubly periodic`). `countable_weierstrassP_eq` follows the pattern of `MeromorphicOn.countable_compl_analyticAt_inter` (`Analysis/Meromorphic/Basic.lean:749`), which counts non-analytic points and does not apply to zeros. `pinwalk.py --clash` on `Analysis/SpecialFunctions/Elliptic` and `Analysis/Meromorphic` reports no candidate for the new names. `pinwalk.py` has no phrase list for the category "Complex analysis and elliptic functions" (observation O3).

10. **Checker and declarations (item 5).** `python3 tools/check.py --no-build` reports ACCEPTED for all ten declarations the ledger names, each with `[Classical.choice, Quot.sound, propext]`, and "all checks passed". The names match the file and the ledger's intent.

11. **Pin drift (item 8).** None: checked against the current pin, and the rung uses no upstream definition.

12. **Placement (attack 5).** Every module under `HodgeLadder/General/` imports only Mathlib and other `General/` modules; this one imports `HodgeLadder.Rect.*` and `HodgeLadder.Period.FundamentalRectangle`, so it belongs in a topic directory, following `Rect/` and `Period/` (rect-winding red team, finding 10). The path `Weierstrass/Order/Sum.lean` is `next.py`'s fallback and splits the term "order sum" across two directory levels, the case that red team corrected for `Rect/ArgumentPrinciple.lean`. Rename to `HodgeLadder/Weierstrass/OrderSum.lean` now, before a consumer imports it, so sub-rung 8 can sit beside it as `HodgeLadder/Weierstrass/TwoToOne.lean` (required change 1). `General/WeierstrassSurjective.lean` stays where it is (Mathlib only, layer 0). The gaps row's category "Complex analysis and elliptic functions" is right and its layer 2 matches `pinwalk.py` (Rect.ArgumentPrinciple 1, Period.FundamentalRectangle 1). The row asks a bump to check "`Analysis/Meromorphic/` for countability", while the category's diff line names only `Analysis/Meromorphic/Order.lean`; the proof also rests on `Analysis/Meromorphic/Divisor.lean` (`divisor_apply`, `divisor_support_finite_of_subset`) and the near-equivalent sits in `Analysis/Meromorphic/Basic.lean` (required change 3).

13. **Optional stronger forms (new rungs if wanted; neither is needed by sub-rung 8).** (a) The universal form: for every `F` satisfying clauses (i) to (iii), the sum is 2, from this rung and `divisor_add_coe` by a bijection of representatives. (b) The form for every `PeriodPair`, through `exists_normalized` and the homogeneity of the divisor under z ↦ μ z.

## Observations outside this rung (not required here)

- O1. The gaps row for `HodgeLadder.Rect.ArgumentPrinciple` gives layer 0; `pinwalk.py` reports layer 1 (it imports `Rect.Winding`).
- O2. The roadmap row of `weierstrass-two-to-one` has an empty depends column and the pre-sketch summary; the ledger entry has `depends_on` set.
- O3. `tools/pinwalk.py` has no phrase list for the category "Complex analysis and elliptic functions", so `--clash` finds name candidates only there.

## Required changes

1. **Rename the module.** Move `HodgeLadder/Weierstrass/Order/Sum.lean` to `HodgeLadder/Weierstrass/OrderSum.lean` (remove the empty `Order/` directory). In `HodgeLadder.lean` replace `public import HodgeLadder.Weierstrass.Order.Sum` by `public import HodgeLadder.Weierstrass.OrderSum`. In `ledger/ladder.json`, entry `weierstrass-order-sum`, set `"module": "HodgeLadder.Weierstrass.OrderSum"`. In the `docs/gaps.md` row, replace `` `HodgeLadder.Weierstrass.Order.Sum` `` by `` `HodgeLadder.Weierstrass.OrderSum` ``.

2. **Add the forced card-2 test.** Append to the module, before `end HodgeLadder`, and add the bullet `` * Test `HodgeLadder.weierstrassP_sub_order_sum_quarter`, `HodgeLadder.gaussianPair_order_sum_quarter`: at `c = ℘(1/4)` the theorem forces two classes of simple `c`-points. `` to the module docstring's "Main results":

   ```lean
   /-- If the integers `D u ≥ 1` over `F` sum to `2`, then for `x ∈ F`,
   `D x + #(F.erase x) ≤ 2`. -/
   theorem add_card_erase_le_of_sum_eq_two {F : Finset ℂ} {D : ℂ → ℤ} (hpos : ∀ u ∈ F, 1 ≤ D u)
       (hsum : ∑ u ∈ F, D u = 2) {x : ℂ} (hx : x ∈ F) : D x + ((F.erase x).card : ℤ) ≤ 2 := by
     rw [← hsum, ← Finset.add_sum_erase F D hx]
     have := Finset.card_nsmul_le_sum (F.erase x) D 1
       (fun y hy ↦ hpos y (Finset.mem_of_mem_erase hy))
     simp only [nsmul_eq_mul, mul_one] at this
     linarith

   /-- Test: for `ω₁ = 1`, `Im ω₂ > 0` and `c = ℘(1/4)`, the points `1/4` and `−1/4` lie in distinct
   classes, so the theorem forces two classes of simple `c`-points: `F.card = 2` and every divisor is
   `1`. -/
   theorem weierstrassP_sub_order_sum_quarter (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) :
       ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ L.lattice ∧ L.weierstrassP u = L.weierstrassP (1 / 4)) ∧
         F.card = 2 ∧
         ∀ u ∈ F, divisor (fun p ↦ L.weierstrassP p - L.weierstrassP (1 / 4)) univ u = 1 := by
     classical
     obtain ⟨F, hF, -, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP (1 / 4))
     have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP (1 / 4)) univ u :=
       fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
     have hq : ∀ q : ℚ, q.den ≠ 1 → (q : ℂ) ∉ L.lattice := fun q hq h ↦ hq
       ((L.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).1 (by simpa [h₁] using h)).1
     have hw : (1 / 4 : ℂ) ∉ L.lattice := by simpa using hq (1 / 4) (by simp)
     have hmw : -(1 / 4 : ℂ) ∉ L.lattice := fun h ↦ hw (by simpa using neg_mem h)
     obtain ⟨u, huF, hwu⟩ := hcov _ hw rfl
     obtain ⟨u', hu'F, hwu'⟩ := hcov _ hmw (by rw [L.weierstrassP_neg])
     have huu' : u ≠ u' := by
       rintro rfl
       have h := sub_mem hwu hwu'
       exact hq (1 / 2) (by simp) (by convert h using 1; push_cast; ring)
     have h2 : 2 ≤ F.card := Finset.one_lt_card.2 ⟨u, huF, u', hu'F, huu'⟩
     have hle := add_card_erase_le_of_sum_eq_two hpos hsum huF
     have hc : (F.erase u).card = F.card - 1 := Finset.card_erase_of_mem huF
     have hpu := hpos u huF
     refine ⟨F, hF, by omega, fun x hx ↦ ?_⟩
     have hlex := add_card_erase_le_of_sum_eq_two hpos hsum hx
     have hcx : (F.erase x).card = F.card - 1 := Finset.card_erase_of_mem hx
     have := hpos x hx
     omega

   /-- The same test at the Gaussian pair `(1, i)`. -/
   theorem gaussianPair_order_sum_quarter :
       ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ Period.gaussianPair.lattice ∧
           Period.gaussianPair.weierstrassP u = Period.gaussianPair.weierstrassP (1 / 4)) ∧
         F.card = 2 ∧ ∀ u ∈ F, divisor (fun p ↦ Period.gaussianPair.weierstrassP p -
           Period.gaussianPair.weierstrassP (1 / 4)) univ u = 1 :=
     weierstrassP_sub_order_sum_quarter Period.gaussianPair rfl (by simp [Period.gaussianPair])
   ```

   Add `"HodgeLadder.add_card_erase_le_of_sum_eq_two"`, `"HodgeLadder.weierstrassP_sub_order_sum_quarter"` and `"HodgeLadder.gaussianPair_order_sum_quarter"` to the ledger's `declarations`, and the same three names, followed by the parenthetical `(the forced card-2 test at c = ℘(1/4))`, to the gaps row's declaration column. The text elaborated in scratch against the candidate (no warning).

3. **Gaps diff line.** In `docs/gaps.md`, category "Complex analysis and elliptic functions", replace the diff line by
   `Diff at a bump: Mathlib `Analysis/SpecialFunctions/Elliptic/`, `Analysis/Complex/`, `Analysis/Meromorphic/Basic.lean`, `Analysis/Meromorphic/Divisor.lean`, `Analysis/Meromorphic/Order.lean`, `Algebra/Module/ZLattice/Basic.lean`, `Topology/Algebra/Module/Cardinality.lean`, `NumberTheory/ModularForms/EisensteinSeries/`.`
   In the `weierstrass-order-sum` row replace `` and `Analysis/Meromorphic/` for countability of zeros of a meromorphic function `` by `` and `Analysis/Meromorphic/Basic.lean` (next to `countable_compl_analyticAt`) for countability of zeros of a meromorphic function ``.

4. **Conventions row "Weierstrass ℘ of a period pair".** Append to its fourth column (truth depends on it):
   ` For `weierstrass-order-sum` the junk value enters neither the divisor (`meromorphicOrderAt` reads a punctured neighbourhood, so ℘ − c has order −2 on Λ for every c, `HodgeLadder.meromorphicOrderAt_weierstrassP_sub_of_mem`) nor the boundary integral (the boundary misses Λ); clause 1 keeps lattice points out of F, which matters at c = 0.`
   Append to its fifth column (how checked):
   `; red team 2026-11-28, `weierstrass-order-sum`: the two-to-one step for every pair and the card-2 instance at c = ℘(1/4) elaborated from the rung in scratch`

5. **Ledger notes.** In entry `weierstrass-order-sum`, replace the closing sentence `Mathlib and ladder Rect/Period modules only.` by
   `Mathlib and ladder Rect/Period modules only. Test weierstrassP_sub_order_sum_quarter: at c = ℘(1/4), F.card = 2 and every divisor is 1 (1/4 and −1/4 are distinct classes). Red team: pass with changes (docs/sketches/weierstrass-order-sum.redteam.md).`
   In entry `weierstrass-two-to-one`, append to `note`:
   ` Consumer note from weierstrass-order-sum (red team, finding 5 and Appendix): the forward direction for ω₁ = 1, Im ω₂ > 0 takes F for c = ℘ w and representatives of w, −w and z; if 2w ∈ Λ the divisor at the representative of w is at least 2 and F has one element, otherwise the two representatives of ±w are distinct and F has no third; the general pair by Period.exists_normalized. Needs three lemmas, all elaborated in scratch: divisor_add_coe (Λ-periodicity of the divisor of ℘ − c, by meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt), derivWeierstrassP_eq_zero_of_two_mul_mem (derivWeierstrassP_add_coe at −w, derivWeierstrassP_neg), two_le_divisor_of_two_mul_mem (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero, iteratedDeriv_one, deriv_sub_const, PeriodPair.deriv_weierstrassP); the test ℘(ω₁/2) ≠ ℘(ω₂/2) by mul_ω₁_add_mul_ω₂_mem_lattice at (1/2, ∓1/2). About 150 lines; module HodgeLadder.Weierstrass.TwoToOne.`

## Appendix: the scratch scaffold for sub-rung 8

Elaborated with `lake env lean` against the candidate, no `sorry`, no warning. Names are scratch names; sub-rung 8 should put them in `HodgeLadder` with docstrings, and may replace `sum_bound` by `add_card_erase_le_of_sum_eq_two` from required change 2.

```lean
import HodgeLadder.Weierstrass.Order.Sum

open Complex Set MeromorphicOn HodgeLadder

namespace RTScratch

/-- P1a: the divisor of ℘ − c is Λ-periodic. -/
theorem divisor_add_coe (L : PeriodPair) (c u : ℂ) (l : L.lattice) :
    divisor (fun p ↦ L.weierstrassP p - c) univ (u + l) =
      divisor (fun p ↦ L.weierstrassP p - c) univ u := by
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - c) := by fun_prop
  rw [divisor_apply hf.meromorphicOn (mem_univ _), divisor_apply hf.meromorphicOn (mem_univ _)]
  congr 1
  rw [← meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  congr 1
  funext p; simp [L.weierstrassP_add_coe]

theorem derivWeierstrassP_eq_zero_of_two_mul_mem (L : PeriodPair) {w : ℂ}
    (h2 : 2 * w ∈ L.lattice) : L.derivWeierstrassP w = 0 := by
  have h := L.derivWeierstrassP_add_coe (-w) ⟨2 * w, h2⟩
  rw [L.derivWeierstrassP_neg, show -w + ((⟨2 * w, h2⟩ : L.lattice) : ℂ) = w by simp; ring] at h
  linear_combination h / 2

theorem two_le_divisor_of_two_mul_mem (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice)
    (h2 : 2 * w ∈ L.lattice) :
    2 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w := by
  have hd := derivWeierstrassP_eq_zero_of_two_mul_mem L h2
  have ha : AnalyticAt ℂ (fun p ↦ L.weierstrassP p - L.weierstrassP w) w :=
    (L.analyticOnNhd_weierstrassP w hw).sub analyticAt_const
  have hord : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun p ↦ L.weierstrassP p - L.weierstrassP w) w := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    intro i hi
    interval_cases i
    · simp
    · rw [iteratedDeriv_one, deriv_sub_const, PeriodPair.deriv_weierstrassP, hd]
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - L.weierstrassP w) := by fun_prop
  have htop := meromorphicOrderAt_weierstrassP_sub_ne_top L (L.weierstrassP w) w
  rw [divisor_apply hf.meromorphicOn (mem_univ _)]
  rw [ha.meromorphicOrderAt_eq] at htop ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℕ, analyticOrderAt (fun p ↦ L.weierstrassP p - L.weierstrassP w) w = n := by
    cases h : analyticOrderAt (fun p ↦ L.weierstrassP p - L.weierstrassP w) w with
    | top => simp [h] at htop
    | coe n => exact ⟨n, rfl⟩
  rw [hn] at hord ⊢
  have : 2 ≤ n := by exact_mod_cast hord
  simpa using this

theorem sum_bound {F : Finset ℂ} {D : ℂ → ℤ} (hpos : ∀ u ∈ F, 1 ≤ D u)
    (hsum : ∑ u ∈ F, D u = 2) {x : ℂ} (hx : x ∈ F) : D x + ((F.erase x).card : ℤ) ≤ 2 := by
  rw [← hsum, ← Finset.add_sum_erase F D hx]
  have := Finset.card_nsmul_le_sum (F.erase x) D 1
    (fun y hy ↦ hpos y (Finset.mem_of_mem_erase hy))
  simp only [nsmul_eq_mul, mul_one] at this
  linarith

/-- P1b: the forward direction of weierstrassP_eq_iff for a normalized pair, from the rung. -/
theorem eq_imp_normalized (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) {z w : ℂ}
    (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (h : L.weierstrassP z = L.weierstrassP w) :
    z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  classical
  obtain ⟨F, hF, hirr, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP w)
  have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u :=
    fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
  obtain ⟨u, huF, hwu⟩ := hcov w hw rfl
  obtain ⟨v, hvF, hzv⟩ := hcov z hz h
  have hmw : -w ∉ L.lattice := fun h' ↦ hw (by simpa using neg_mem h')
  obtain ⟨u', hu'F, hwu'⟩ := hcov (-w) hmw (by simp [L.weierstrassP_neg])
  have hle := sum_bound hpos hsum huF
  by_cases h2 : 2 * w ∈ L.lattice
  · have hDu : divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u =
        divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w := by
      have := divisor_add_coe L (L.weierstrassP w) u ⟨w - u, hwu⟩
      simpa using this.symm
    have hD := two_le_divisor_of_two_mul_mem L hw h2
    have hcard : (F.erase u).card = 0 := by omega
    have hvu : v = u := by
      by_contra hne
      have : v ∈ F.erase u := Finset.mem_erase.2 ⟨hne, hvF⟩
      rw [Finset.card_eq_zero] at hcard; simp [hcard] at this
    subst hvu
    left; have := sub_mem hzv hwu; simpa using this
  · have huu' : u ≠ u' := by
      rintro rfl
      apply h2
      have := sub_mem hwu hwu'
      convert this using 1; ring
    have hpu := hpos u huF
    have hcard : (F.erase u).card ≤ 1 := by omega
    have hu'mem : u' ∈ F.erase u := Finset.mem_erase.2 ⟨huu'.symm, hu'F⟩
    have hv : v = u ∨ v = u' := by
      by_contra hne; push Not at hne
      have hvmem : v ∈ F.erase u := Finset.mem_erase.2 ⟨hne.1, hvF⟩
      have : 1 < (F.erase u).card := Finset.one_lt_card.2 ⟨v, hvmem, u', hu'mem, hne.2⟩
      omega
    rcases hv with rfl | rfl
    · left; have := sub_mem hzv hwu; simpa using this
    · right; have := sub_mem hzv hwu'; convert this using 1; ring

/-- P1c: transfer to every period pair through period-pair-normalize. -/
theorem eq_imp (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (h : L.weierstrassP z = L.weierstrassP w) : z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  obtain ⟨L', μ, hμ, h₁, h₂, hlat, hP⟩ := Period.exists_normalized L
  have hz' : μ * z ∉ L'.lattice := fun h' ↦ hz ((hlat z).1 h')
  have hw' : μ * w ∉ L'.lattice := fun h' ↦ hw ((hlat w).1 h')
  have h' : L'.weierstrassP (μ * z) = L'.weierstrassP (μ * w) := by rw [hP, hP, h]
  rcases eq_imp_normalized L' h₁ h₂ hz' hw' h' with h | h
  · left; rw [← hlat]; rwa [mul_sub]
  · right; rw [← hlat]; rwa [mul_add]

/-- P3: at the 2-torsion value ℘(1/2) of a normalized pair, F = one class of order 2. -/
theorem half_card_one (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) :
    ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ L.lattice ∧ L.weierstrassP u = L.weierstrassP (1 / 2)) ∧
      F.card = 1 := by
  classical
  obtain ⟨F, hF, -, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP (1 / 2))
  have hw : (1 / 2 : ℂ) ∉ L.lattice := by
    have := L.ω₁_div_two_notMem_lattice; rwa [h₁] at this
  have h2 : 2 * (1 / 2 : ℂ) ∈ L.lattice := by
    have := L.ω₁_mem_lattice; rw [h₁] at this; convert this using 1; norm_num
  have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP (1 / 2)) univ u :=
    fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
  obtain ⟨u, huF, hwu⟩ := hcov _ hw rfl
  have hDu := divisor_add_coe L (L.weierstrassP (1 / 2)) u ⟨1 / 2 - u, hwu⟩
  simp only [add_sub_cancel] at hDu
  have hD := two_le_divisor_of_two_mul_mem L hw h2
  have hle := sum_bound hpos hsum huF
  have hc : (F.erase u).card = F.card - 1 := Finset.card_erase_of_mem huF
  have : 1 ≤ F.card := Finset.card_pos.2 ⟨u, huF⟩
  exact ⟨F, hF, by omega⟩

theorem eq_iff (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) :
    L.weierstrassP z = L.weierstrassP w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  refine ⟨eq_imp L hz hw, ?_⟩
  rintro (h | h)
  · have := L.weierstrassP_add_coe w ⟨z - w, h⟩
    simpa using this
  · have := L.weierstrassP_add_coe (-w) ⟨z + w, h⟩
    rw [show -w + (z + w) = z by ring, L.weierstrassP_neg] at this
    exact this

theorem half_ne (L : PeriodPair) : L.weierstrassP (L.ω₁ / 2) ≠ L.weierstrassP (L.ω₂ / 2) := by
  intro h
  rcases (eq_iff L L.ω₁_div_two_notMem_lattice L.ω₂_div_two_notMem_lattice).1 h with h' | h'
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).1
      (by convert h' using 1; push_cast; ring)
    norm_num at this
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).1
      (by convert h' using 1; push_cast; ring)
    norm_num at this

end RTScratch
```
