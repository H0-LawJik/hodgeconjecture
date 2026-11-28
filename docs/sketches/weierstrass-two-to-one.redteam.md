# Red team: `weierstrass-two-to-one`

Date: 2026-11-28. Branch `track/weierstrass-two-to-one` at `6478945`, one commit on `4ada6b5` (`weierstrass-order-sum` merged). Between `4ada6b5` and the current `main` (`70cebfa`) `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are unchanged, and the worktree's `.lake/packages` is the main tree's. Issue #229, sub-rung 8 and the parent of `docs/sketches/weierstrass-two-to-one.md`. Probes ran in a scratch directory under the worktree with `lake env lean` (about 5 s each) and were deleted afterwards.

**Verdict: pass with changes.** The rung's type is the sketch's two statements, for every `PeriodPair` with no normalization hypothesis, and it is the literature's fibre description of ℘ on ℂ/Λ together with surjectivity off Λ. The proof is the scaffold of the `weierstrass-order-sum` red team with names changed and one helper replaced by its merged copy. The junk value on Λ cannot enter: dropping `z, w ∉ Λ` makes the iff false (probe J). The changes add what C3 `elliptic-curve-uniformization` needs and cannot get cheaply elsewhere, the zeros of ℘′ (`℘′ w = 0 ↔ 2w ∈ Λ` off Λ) and the injectivity of (℘, ℘′) off Λ, plus a two-class test; about 110 lines, all elaborated in scratch against the candidate with no message.

## Findings

1. **The statement against the ledger and the sketch (attack 1).** `weierstrassP_two_to_one (L : PeriodPair)` is the conjunction of `∀ z w, z ∉ L.lattice → w ∉ L.lattice → (L.weierstrassP z = L.weierstrassP w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice)` and `∀ c, ∃ z ∉ L.lattice, L.weierstrassP z = c`. The first conjunct is the sketch's `weierstrassP_eq_iff` with the implicit binders made explicit, the second is `weierstrassP_surjOn` word for word. No `h₁ : L.ω₁ = 1` or `h₂ : 0 < L.ω₂.im` remains: `weierstrassP_eq_imp` removes them through `Period.exists_normalized`. The ledger title matches.

2. **Against the literature (item 1).** `Silverman2009` ch. VI (locators unverified): a lattice Λ ⊂ ℂ is a discrete subgroup containing an ℝ-basis of ℂ; ℘ is holomorphic on ℂ ∖ Λ with double poles on Λ, even, Λ-periodic, an elliptic function of order 2; hence ℘(z) = ℘(w) for z, w ∉ Λ exactly when z ≡ ±w mod Λ, and ℘ − c has a zero for every c (the injectivity and surjectivity steps of z ↦ [℘ z : ℘′ z : 1], ℂ/Λ ≅ E(ℂ)). Field by field:
   - Lattice: Mathlib's `PeriodPair.lattice = Submodule.span ℤ {ω₁, ω₂}` with `indep : LinearIndependent ℝ ![ω₁, ω₂]`. Every lattice in Silverman's sense has such a basis, and the theorem quantifies over every `PeriodPair`, so it covers every lattice and every basis of it.
   - ℘: Mathlib's `Σ' l ∈ Λ, (1/(z − l)² − 1/l²)` with the l = 0 term 1/z² is Silverman's ℘ (row "Weierstrass ℘ of a period pair").
   - Domain: Silverman's ℘ lives on ℂ ∖ Λ; the hypotheses `z, w ∉ Λ` and the clause `z ∉ L.lattice` in the second conjunct keep every statement there.
   - Conclusion: "z ≡ w or z ≡ −w mod Λ" is `z - w ∈ L.lattice ∨ z + w ∈ L.lattice` exactly.
   - Surjectivity: "℘ − c has a zero" is `∃ z ∉ L.lattice, L.weierstrassP z = c`, with the zero off Λ.
   The multiplicity statement (two classes counted with order) is `weierstrass-order-sum`; this rung needs only its consequence on classes.

3. **Hypotheses satisfiable, conclusion not vacuous (items 2, 3).** The theorem has no hypothesis beyond `L`, and `Period.gaussianPair` is a `PeriodPair`. Attempts to prove the forward direction cheaply:
   - Probe V, `¬ ∀ z w : ℂ, z - w ∈ L.lattice ∨ z + w ∈ L.lattice` for every `L`, at z = ω₁/4, w = ω₁/4 + ω₂/2 (the difference −ω₂/2 and the sum ω₁/2 + ω₂/2 lie off Λ by `mul_ω₁_add_mul_ω₂_mem_lattice`). Elaborated in six lines. So the forward direction has content.
   - Parity and periodicity (`weierstrassP_neg`, `weierstrassP_add_coe`) give the reverse direction only. In the candidate the forward direction reaches `weierstrassP_sub_order_sum` through `weierstrassP_eq_imp_of_normalized`; no ten-line route exists in Mathlib at the pin (no fibre, degree or injectivity lemma in `Analysis/SpecialFunctions/Elliptic/`).
   - Probe J, the junk value: `¬ ∀ z w, (L.weierstrassP z = L.weierstrassP w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice)`: take w ∉ Λ with ℘ w = 0 from `weierstrassP_surjOn`, then ℘ 0 = 0 = ℘ w (`weierstrassP_coe`) while ±w ∉ Λ. Elaborated in seven lines. The hypotheses `z, w ∉ Λ` are load-bearing; no junk value enters.
   - In `two_le_divisor_of_two_mul_mem` the bound is in ℤ (`divisor` is ℤ-valued); the ℕ∞ step goes through `analyticOrderAt` with `htop` excluding ⊤, so a ⊤ order cannot read as 0 and make the bound fail or hold for the wrong reason.

4. **The proof against the scaffold (attack 2).** Extracted the Appendix of `docs/sketches/weierstrass-order-sum.redteam.md`, renamed `divisor_add_coe`, `eq_imp_normalized`, `eq_imp`, `eq_iff`, `half_card_one`, `half_ne` to the candidate's names, and diffed. The only differences: the scaffold's `sum_bound` is replaced by the merged `add_card_erase_le_of_sum_eq_two` (same statement); the unused `hirr` binder became `-`; line breaks; `weierstrassP_eq_iff` moved after `weierstrassP_eq_imp`. No step changed. `lake env lean HodgeLadder/Weierstrass/TwoToOne.lean` prints no message.

5. **Tests (attack 3, item 7b).** `weierstrassP_half_ne` (℘(ω₁/2) ≠ ℘(ω₂/2) for every pair) fails if the forward direction is dropped or weakened to "2(z − w) ∈ Λ", but both points are 2-torsion: it exercises the `2 * w ∈ L.lattice` case only. `weierstrassP_sub_order_sum_half` (one class at c = ℘(1/2)) is the 2-torsion case of the order sum. Nothing exercises the case 2w ∉ Λ, where the fibre has two classes.
   The two-class test proposed in the brief, z = 1/4, w = 1/4 + 1/2, is a positive instance: z + w = 1 ∈ Λ, so ℘(1/4) = ℘(3/4), with z − w = −1/2 ∉ Λ. That equality is the test of the second disjunct (without `z + w ∈ L.lattice` the iff would be false). For the forward direction off 2-torsion use w = ω₁/4 + ω₂/2 (2w = ω₁/2 + ω₂ ∉ Λ). `weierstrassP_quarter_eq_ne` (required change 1) states both for every pair: `℘(ω₁/4) = ℘(3ω₁/4) ∧ ℘(ω₁/4) ≠ ℘(ω₁/4 + ω₂/2)`. Elaborated in scratch.

6. **The consumer C3 (attack 4).** The plan (node C3) proves injectivity of Φ z = [℘ z : ℘′ z / 2 : 1] by "if ℘ z = ℘ w and ℘′ z = ℘′ w with z ≡ −w, then ℘′ w = 0, so 2w ∈ Λ and z ≡ w". The step "℘′ w = 0, so 2w ∈ Λ" is the hard direction of `℘′ w = 0 ↔ 2w ∈ Λ`; the candidate has only the easy one (`derivWeierstrassP_eq_zero_of_two_mul_mem`). From Mathlib alone it needs either the order sum or the three half-period values as the roots of 4x³ − g₂x − g₃. With this rung's lemmas it is short: in the normalized case, if ℘′ w = 0 and 2w ∉ Λ, the representatives u, u′ of w, −w are distinct, the divisor at u is at least 2 (the candidate's `two_le_divisor` proof uses only ℘′ w = 0), so the order sum is at least 3. The transfer to every pair uses `Period.normalize`, `Period.derivWeierstrassP_smul` and `Period.derivWeierstrassP_congr`. Elaborated in scratch: `two_le_divisor_of_derivWeierstrassP_eq_zero` (the candidate's proof with the hypothesis ℘′ w = 0; `two_le_divisor_of_two_mul_mem` becomes a one-line corollary), `two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized`, `derivWeierstrassP_eq_zero_iff`, and the injectivity in the form C3 uses, `weierstrassP_derivWeierstrassP_eq_iff (hz : z ∉ Λ) (hw : w ∉ Λ) : (℘ z = ℘ w ∧ ℘′ z = ℘′ w) ↔ z − w ∈ Λ`. They belong in this module, where the order-sum consequences live; a separate rung would re-import the same file for about 75 lines (required change 1). The factor 1/2 on the y-coordinate of Φ does not matter: the iff is unchanged under ℘′ ↦ a℘′, a ≠ 0.
   A side effect: `derivWeierstrassP_quarter_ne_zero` (℘′(ω₁/4) ≠ 0 for every pair) discharges the hypothesis "℘′ ≢ 0 (standard, not formalized)" that the conventions row "Period-pair normalization and homogeneity of ℘" records for the μ⁻³ against μ³ separation `derivWeierstrassP_gaussianPair_I_mul`. No circularity: the proof of `derivWeierstrassP_eq_zero_iff` uses `derivWeierstrassP_smul` only as μ⁻³ · 0 = 0, true for any weight (required change 4).

7. **Checker and declarations (item 5).** `python3 tools/check.py --no-build` (build current: `TwoToOne.olean` newer than the source) reports ACCEPTED with `[Classical.choice, Quot.sound, propext]` for all nine declarations the ledger names, and "all checks passed". The names match the file and the ledger's intent. `weierstrassP_surjOn` should stay out of this rung's `declarations`: it is the declaration of the checked rung `weierstrass-surjective`, the axiom check of `weierstrassP_two_to_one` covers it transitively, and the note already names it as the second conjunct.

8. **Signs and normalizations (item 6).** Every convention the statement or proof uses, against `docs/conventions.md`:
   - ℘ and ℘′ of a period pair (row "Weierstrass ℘ of a period pair"): the iff is unchanged under ℘ ↦ a℘ + b with a ≠ 0, and under a change of basis of Λ; the ℘′ statements of required change 1 are unchanged under ℘′ ↦ a℘′. Truth does not depend on the normalization of ℘, only on ℘ being the ℘ of the same `L.lattice`, which it is by definition.
   - Junk values ℘ = 0, ℘′ = 0 on Λ: excluded from the iff by hypothesis (probe J). `derivWeierstrassP_eq_zero_of_two_mul_mem` holds on Λ by the junk value, as its docstring says; `derivWeierstrassP_eq_zero_iff` would also hold on Λ, and keeps `hw` to state only the content.
   - Divisor sign (row "Divisor and logarithmic derivative"): in the proof only. It uses the lower bounds 1 (at c-points, `divisor_weierstrassP_sub_pos`) and 2 (where ℘′ = 0) against the sum 2; under the opposite sign the order sum would read −2 and the bounds would fail, both pinned by the `weierstrass-order-sum` red team. The statements are sign-free.
   - Homogeneity weights μ⁻², μ⁻³ (row "Period-pair normalization and homogeneity of ℘"): the transfer in `weierstrassP_eq_imp` uses `hP` on both sides of ℘ z = ℘ w, and the transfer in `derivWeierstrassP_eq_zero_iff` multiplies 0; both hold for any weight. Lattice transport μz ∈ μΛ ↔ z ∈ Λ is the load-bearing part, checked by `not_forall_mem_smul_two_iff_two_mul_mem`.
   - Basis orientation: none; `exists_normalized` removes it.
   No borrowed result carries a convention other than Mathlib's. No new row is needed; two rows get a how-checked entry (required change 4).

9. **Equality first (item 7).** The rung is an exact characterization (an iff of membership statements) and an existence statement, with no scalar. It is the input of C3 `elliptic-curve-uniformization` (open), whose bijection ℂ/Λ ≃ E(ℂ) is the equality the elliptic route aims at.

10. **Pin drift (item 8).** None. The rung is checked at the current pin and uses no upstream (`Paul-Lez/HodgeConjecture`) definition; the Mathlib definitions it rests on (`PeriodPair`, `lattice`, `weierstrassP`, `derivWeierstrassP`) are the ones listed in the conventions row.

11. **Placement, ledger, gaps (attack 5).** `HodgeLadder/Weierstrass/TwoToOne.lean` sits beside `OrderSum.lean` as the `weierstrass-order-sum` red team asked (its required change 1). `tools/pinwalk.py` reports layer 3 for `HodgeLadder.Weierstrass.TwoToOne` (OrderSum 2), matching the gaps row; `--clash` on Mathlib `Analysis/SpecialFunctions/Elliptic` reports no name candidate. The gaps row's category "Complex analysis and elliptic functions" is right. The ledger note replaced the open-rung history, including the inherited kill criterion; that criterion (a counting sub-rung stated before two releases) is met by `weierstrass-order-sum`, and one sentence saying so keeps the record (required change 2). The note's closing "Red team: pending." needs the verdict.

## Required changes

1. **Lean: zeros of ℘′, injectivity of (℘, ℘′), two tests.** Apply this patch to `HodgeLadder/Weierstrass/TwoToOne.lean` (elaborated in scratch, no message; `patch` applies it cleanly to `6478945`):

   ```diff
--- HodgeLadder/Weierstrass/TwoToOne.lean
   +++ HodgeLadder/Weierstrass/TwoToOne.lean
   @@ -20,11 +20,19 @@
      forward direction, first for `ω₁ = 1`, `Im ω₂ > 0`, then for every pair.
    * `HodgeLadder.divisor_weierstrassP_sub_add_coe`: the divisor of `℘ − c` is `Λ`-periodic.
    * `HodgeLadder.derivWeierstrassP_eq_zero_of_two_mul_mem`: `℘′ w = 0` when `2w ∈ Λ`.
   -* `HodgeLadder.two_le_divisor_of_two_mul_mem`: then `℘ − ℘ w` vanishes to order at least `2`
   -  at `w`.
   +* `HodgeLadder.two_le_divisor_of_derivWeierstrassP_eq_zero`,
   +  `HodgeLadder.two_le_divisor_of_two_mul_mem`: if `℘′ w = 0` (in particular if `2w ∈ Λ`), then
   +  `℘ − ℘ w` vanishes to order at least `2` at `w`.
   +* `HodgeLadder.two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized`,
   +  `HodgeLadder.derivWeierstrassP_eq_zero_iff`: off `Λ`, `℘′ w = 0 ↔ 2w ∈ Λ`.
   +* `HodgeLadder.weierstrassP_derivWeierstrassP_eq_iff`: off `Λ`,
   +  `℘ z = ℘ w ∧ ℘′ z = ℘′ w ↔ z − w ∈ Λ`.
    * Test `HodgeLadder.weierstrassP_sub_order_sum_half`: at the 2-torsion value `℘(1/2)` of a
      normalized pair, a single class of `c`-points.
    * Test `HodgeLadder.weierstrassP_half_ne`: `℘(ω₁/2) ≠ ℘(ω₂/2)`, which uses the forward direction.
   +* Test `HodgeLadder.weierstrassP_quarter_eq_ne`: `℘(ω₁/4) = ℘(3ω₁/4)` and
   +  `℘(ω₁/4) ≠ ℘(ω₁/4 + ω₂/2)`, the two-class case.
   +* Test `HodgeLadder.derivWeierstrassP_quarter_ne_zero`: `℘′(ω₁/4) ≠ 0`.
    
    ## Proof
    
   @@ -72,12 +80,11 @@
      rw [L.derivWeierstrassP_neg, show -w + ((⟨2 * w, h2⟩ : L.lattice) : ℂ) = w by simp; ring] at h
      linear_combination h / 2
    
   -/-- If `w ∉ Λ` and `2w ∈ Λ`, then `℘ − ℘ w` vanishes to order at least `2` at `w`: its divisor
   +/-- If `w ∉ Λ` and `℘′ w = 0`, then `℘ − ℘ w` vanishes to order at least `2` at `w`: its divisor
    there is at least `2`. -/
   -theorem two_le_divisor_of_two_mul_mem (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice)
   -    (h2 : 2 * w ∈ L.lattice) :
   +theorem two_le_divisor_of_derivWeierstrassP_eq_zero (L : PeriodPair) {w : ℂ}
   +    (hw : w ∉ L.lattice) (hd : L.derivWeierstrassP w = 0) :
        2 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w := by
   -  have hd := derivWeierstrassP_eq_zero_of_two_mul_mem L h2
      have ha : AnalyticAt ℂ (fun p ↦ L.weierstrassP p - L.weierstrassP w) w :=
        (L.analyticOnNhd_weierstrassP w hw).sub analyticAt_const
      have hord : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun p ↦ L.weierstrassP p - L.weierstrassP w) w := by
   @@ -99,6 +106,13 @@
      have : 2 ≤ n := by exact_mod_cast hord
      simpa using this
    
   +/-- If `w ∉ Λ` and `2w ∈ Λ`, then `℘ − ℘ w` vanishes to order at least `2` at `w`: its divisor
   +there is at least `2`. -/
   +theorem two_le_divisor_of_two_mul_mem (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice)
   +    (h2 : 2 * w ∈ L.lattice) :
   +    2 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w :=
   +  two_le_divisor_of_derivWeierstrassP_eq_zero L hw (derivWeierstrassP_eq_zero_of_two_mul_mem L h2)
   +
    /-- The forward direction of `weierstrassP_eq_iff` for a normalized pair (`ω₁ = 1`,
    `Im ω₂ > 0`), from `weierstrassP_sub_order_sum` at `c = ℘ w`. -/
    theorem weierstrassP_eq_imp_of_normalized (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im)
   @@ -170,6 +184,79 @@
        rw [show -w + (z + w) = z by ring, L.weierstrassP_neg] at this
        exact this
    
   +/-- For a normalized pair (`ω₁ = 1`, `Im ω₂ > 0`), `℘′ w = 0` at `w ∉ Λ` forces `2w ∈ Λ`: otherwise
   +the classes of `w` and `−w` are distinct and the divisor at `w` is at least `2`, so the order sum
   +`weierstrassP_sub_order_sum` at `c = ℘ w` would be at least `3`. -/
   +theorem two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized (L : PeriodPair)
   +    (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) {w : ℂ} (hw : w ∉ L.lattice)
   +    (hd : L.derivWeierstrassP w = 0) : 2 * w ∈ L.lattice := by
   +  classical
   +  by_contra h2
   +  obtain ⟨F, hF, -, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP w)
   +  have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u :=
   +    fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
   +  obtain ⟨u, huF, hwu⟩ := hcov w hw rfl
   +  have hmw : -w ∉ L.lattice := fun h' ↦ hw (by simpa using neg_mem h')
   +  obtain ⟨u', hu'F, hwu'⟩ := hcov (-w) hmw (by simp [L.weierstrassP_neg])
   +  have hle := add_card_erase_le_of_sum_eq_two hpos hsum huF
   +  have hDu : divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u =
   +      divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w := by
   +    have := divisor_weierstrassP_sub_add_coe L (L.weierstrassP w) u ⟨w - u, hwu⟩
   +    simpa using this.symm
   +  have hD := two_le_divisor_of_derivWeierstrassP_eq_zero L hw hd
   +  have huu' : u ≠ u' := by
   +    rintro rfl
   +    apply h2
   +    have := sub_mem hwu hwu'
   +    convert this using 1; ring
   +  have hu'mem : u' ∈ F.erase u := Finset.mem_erase.2 ⟨huu'.symm, hu'F⟩
   +  have : 0 < (F.erase u).card := Finset.card_pos.2 ⟨u', hu'mem⟩
   +  omega
   +
   +/-- For every period pair and `w ∉ Λ`: `℘′ w = 0` exactly when `2w ∈ Λ`. The reverse direction is
   +`derivWeierstrassP_eq_zero_of_two_mul_mem`; the forward direction transfers the normalized case
   +along `Period.normalize` with `Period.derivWeierstrassP_smul` (weight `−3`). -/
   +theorem derivWeierstrassP_eq_zero_iff (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
   +    L.derivWeierstrassP w = 0 ↔ 2 * w ∈ L.lattice := by
   +  refine ⟨fun hd ↦ ?_, derivWeierstrassP_eq_zero_of_two_mul_mem L⟩
   +  set μ := Period.normalizeScale L
   +  have hlat : ∀ z, μ * z ∈ (Period.normalize L).lattice ↔ z ∈ L.lattice := by
   +    intro z; rw [Period.normalize, Period.mem_smul_lattice, Period.oriented_lattice]
   +  have hd' : (Period.normalize L).derivWeierstrassP (μ * w) = 0 := by
   +    rw [Period.normalize, Period.derivWeierstrassP_smul,
   +      Period.derivWeierstrassP_congr (Period.oriented_lattice L), hd, mul_zero]
   +  have hw' : μ * w ∉ (Period.normalize L).lattice := fun h ↦ hw ((hlat w).1 h)
   +  have h0 : 0 < (Period.normalize L).ω₂.im := by
   +    rw [Period.normalize_ω₂]; exact Period.im_div_oriented_pos L
   +  have := two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized _ (Period.normalize_ω₁ L) h0
   +    hw' hd'
   +  rw [← hlat]; convert this using 1; ring
   +
   +/-- For every period pair and `z, w ∉ Λ`: `℘ z = ℘ w` and `℘′ z = ℘′ w` exactly when
   +`z − w ∈ Λ`. This is the injectivity of `z ↦ (℘ z, ℘′ z)` on `(ℂ ∖ Λ)/Λ` that
   +`elliptic-curve-uniformization` uses. -/
   +theorem weierstrassP_derivWeierstrassP_eq_iff (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice)
   +    (hw : w ∉ L.lattice) :
   +    (L.weierstrassP z = L.weierstrassP w ∧ L.derivWeierstrassP z = L.derivWeierstrassP w) ↔
   +      z - w ∈ L.lattice := by
   +  constructor
   +  · rintro ⟨hp, hd⟩
   +    rcases (weierstrassP_eq_iff L hz hw).1 hp with h | h
   +    · exact h
   +    · have hz' : L.derivWeierstrassP z = - L.derivWeierstrassP w := by
   +        have := L.derivWeierstrassP_add_coe (-w) ⟨z + w, h⟩
   +        rw [show -w + (z + w) = z by ring, L.derivWeierstrassP_neg] at this
   +        exact this
   +      have h0 : L.derivWeierstrassP w = 0 := by linear_combination -(hz'.symm.trans hd) / 2
   +      have h2 := (derivWeierstrassP_eq_zero_iff L hw).1 h0
   +      have := sub_mem h h2
   +      convert this using 1; ring
   +  · intro h
   +    have hp := (weierstrassP_eq_iff L hz hw).2 (Or.inl h)
   +    refine ⟨hp, ?_⟩
   +    have := L.derivWeierstrassP_add_coe w ⟨z - w, h⟩
   +    simpa using this
   +
    /-- Rung `weierstrass-two-to-one`: for every period pair `L`, `℘` is two-to-one on `ℂ/Λ` off
    the lattice (`℘ z = ℘ w ↔ z − w ∈ Λ ∨ z + w ∈ Λ` for `z, w ∉ Λ`) and takes every complex
    value at a point off `Λ`. -/
   @@ -216,4 +303,38 @@
          (by convert h' using 1; push_cast; ring)
        norm_num at this
    
   +/-- Test, for every period pair: `℘(ω₁/4) = ℘(3ω₁/4)` (the sum `ω₁` lies in `Λ`, the difference
   +`ω₁/2` does not), and `℘(ω₁/4) ≠ ℘(ω₁/4 + ω₂/2)`, where neither the difference nor the sum lies in
   +`Λ` and `2w ∉ Λ` (the branch of the proof with two classes). -/
   +theorem weierstrassP_quarter_eq_ne (L : PeriodPair) :
   +    L.weierstrassP (L.ω₁ / 4) = L.weierstrassP (3 * L.ω₁ / 4) ∧
   +      L.weierstrassP (L.ω₁ / 4) ≠ L.weierstrassP (L.ω₁ / 4 + L.ω₂ / 2) := by
   +  have hq : ∀ α β : ℚ, ¬ (α.den = 1 ∧ β.den = 1) →
   +      (α : ℂ) * L.ω₁ + β * L.ω₂ ∉ L.lattice :=
   +    fun α β h h' ↦ h (L.mul_ω₁_add_mul_ω₂_mem_lattice.1 h')
   +  have h1 : L.ω₁ / 4 ∉ L.lattice := by
   +    have := hq (1 / 4) 0 (by simp); convert this using 2; push_cast; ring
   +  have h3 : 3 * L.ω₁ / 4 ∉ L.lattice := by
   +    intro h; apply h1; have := sub_mem L.ω₁_mem_lattice h; convert this using 1; ring
   +  have h5 : L.ω₁ / 4 + L.ω₂ / 2 ∉ L.lattice := by
   +    have := hq (1 / 4) (1 / 2) (by simp); convert this using 2; push_cast; ring
   +  refine ⟨(weierstrassP_eq_iff L h1 h3).2 (Or.inr ?_), fun h ↦ ?_⟩
   +  · convert L.ω₁_mem_lattice using 1; ring
   +  · rcases (weierstrassP_eq_iff L h1 h5).1 h with h' | h'
   +    · exact L.ω₂_div_two_notMem_lattice (by convert neg_mem h' using 1; ring)
   +    · exact hq (1 / 2) (1 / 2) (by simp) (by convert h' using 1; push_cast; ring)
   +
   +/-- Test: `℘′(ω₁/4) ≠ 0` for every period pair, since `ω₁/2 ∉ Λ`; so `℘′` is not identically zero
   +off `Λ`. -/
   +theorem derivWeierstrassP_quarter_ne_zero (L : PeriodPair) :
   +    L.derivWeierstrassP (L.ω₁ / 4) ≠ 0 := by
   +  have hq : ∀ α β : ℚ, ¬ (α.den = 1 ∧ β.den = 1) →
   +      (α : ℂ) * L.ω₁ + β * L.ω₂ ∉ L.lattice :=
   +    fun α β h h' ↦ h (L.mul_ω₁_add_mul_ω₂_mem_lattice.1 h')
   +  have h1 : L.ω₁ / 4 ∉ L.lattice := by
   +    have := hq (1 / 4) 0 (by simp); convert this using 2; push_cast; ring
   +  rw [Ne, derivWeierstrassP_eq_zero_iff L h1]
   +  intro h
   +  exact hq (1 / 2) 0 (by simp) (by convert h using 1; push_cast; ring)
   +
    end HodgeLadder
   ```

2. **Ledger, entry `weierstrass-two-to-one`.** Insert into `declarations`, after `"HodgeLadder.derivWeierstrassP_eq_zero_of_two_mul_mem"`: `"HodgeLadder.two_le_divisor_of_derivWeierstrassP_eq_zero"`; after `"HodgeLadder.two_le_divisor_of_two_mul_mem"`: `"HodgeLadder.two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized"`, `"HodgeLadder.derivWeierstrassP_eq_zero_iff"`, `"HodgeLadder.weierstrassP_derivWeierstrassP_eq_iff"`; at the end: `"HodgeLadder.weierstrassP_quarter_eq_ne"`, `"HodgeLadder.derivWeierstrassP_quarter_ne_zero"`. In `note`, replace `Red team: pending.` by
   `Zeros of ℘′ (red team): two_le_divisor_of_derivWeierstrassP_eq_zero (order at least 2 where ℘′ = 0), derivWeierstrassP_eq_zero_iff (for w ∉ Λ, ℘′ w = 0 ↔ 2w ∈ Λ, from the order sum at c = ℘ w: otherwise the classes of ±w would give at least 3) and weierstrassP_derivWeierstrassP_eq_iff (for z, w ∉ Λ, ℘ z = ℘ w ∧ ℘′ z = ℘′ w ↔ z − w ∈ Λ, the injectivity C3 uses). Tests weierstrassP_quarter_eq_ne (℘(ω₁/4) = ℘(3ω₁/4) and ℘(ω₁/4) ≠ ℘(ω₁/4 + ω₂/2), the two-class case) and derivWeierstrassP_quarter_ne_zero (℘′ ≢ 0 off Λ). Kill criterion inherited from cup-odd-degree-test met: the counting sub-rung weierstrass-order-sum is checked. Red team: pass with changes (docs/sketches/weierstrass-two-to-one.redteam.md).`

3. **Ledger, entry `elliptic-curve-uniformization`.** Append to `note`:
   ` Injectivity input (red team of weierstrass-two-to-one): HodgeLadder.weierstrassP_derivWeierstrassP_eq_iff, for every PeriodPair and z, w ∉ Λ, ℘ z = ℘ w ∧ ℘′ z = ℘′ w ↔ z − w ∈ Λ (unchanged under ℘′ ↦ ℘′/2); surjectivity input weierstrassP_surjOn with the sign choice ±z; zeros of ℘′ by derivWeierstrassP_eq_zero_iff.`

4. **Conventions.** Row "Weierstrass ℘ of a period pair", fifth column: append `; red team 2026-11-28, `weierstrass-two-to-one`: the iff shown false without z, w ∉ Λ (℘ 0 = 0 = ℘ w at a zero w ∉ Λ of ℘), the two-class case ℘(ω₁/4) ≠ ℘(ω₁/4 + ω₂/2) checked, and ℘′ w = 0 ↔ 2w ∈ Λ off Λ checked (`HodgeLadder.derivWeierstrassP_eq_zero_iff`)`. Row "Period-pair normalization and homogeneity of ℘", fifth column: replace `separates μ⁻³ from μ³ given ℘′ ≢ 0 (standard, not formalized)` by `separates μ⁻³ from μ³ given ℘′ ≢ 0 (`HodgeLadder.derivWeierstrassP_quarter_ne_zero`, rung `weierstrass-two-to-one`, whose proof uses `derivWeierstrassP_smul` only at the value 0)`.

5. **Gaps row** (`HodgeLadder.Weierstrass.TwoToOne`). In the first column replace
   `` `two_le_divisor_of_two_mul_mem`, `weierstrassP_sub_order_sum_half`, `weierstrassP_half_ne` (for every period pair and z, w ∉ Λ, ℘ z = ℘ w ↔ z − w ∈ Λ ∨ z + w ∈ Λ, with surjectivity off Λ; Λ-periodic divisor of ℘ − c, ℘′ = 0 and order at least 2 at 2-torsion points; tests ℘(ω₁/2) ≠ ℘(ω₂/2) and one class at c = ℘(1/2)) ``
   by
   `` `two_le_divisor_of_derivWeierstrassP_eq_zero`, `two_le_divisor_of_two_mul_mem`, `two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized`, `derivWeierstrassP_eq_zero_iff`, `weierstrassP_derivWeierstrassP_eq_iff`, `weierstrassP_sub_order_sum_half`, `weierstrassP_half_ne`, `weierstrassP_quarter_eq_ne`, `derivWeierstrassP_quarter_ne_zero` (for every period pair and z, w ∉ Λ, ℘ z = ℘ w ↔ z − w ∈ Λ ∨ z + w ∈ Λ, with surjectivity off Λ; off Λ, ℘′ w = 0 ↔ 2w ∈ Λ and (℘ z, ℘′ z) = (℘ w, ℘′ w) ↔ z − w ∈ Λ; Λ-periodic divisor of ℘ − c, order at least 2 where ℘′ = 0; tests ℘(ω₁/2) ≠ ℘(ω₂/2), one class at c = ℘(1/2), ℘(ω₁/4) = ℘(3ω₁/4) ≠ ℘(ω₁/4 + ω₂/2), ℘′(ω₁/4) ≠ 0) ``.
   In the fourth column replace `no statement on the fibres of ℘` by `no statement on the fibres of ℘ or the zeros of ℘′`, and `for an injectivity or degree-two statement for ℘ on ℂ/Λ` by `for an injectivity or degree-two statement for ℘ on ℂ/Λ, or a 2-torsion characterization of the zeros of ℘′`.

6. **Handoff.** In `docs/handoffs/2026-11-28-weierstrass-two-to-one.md` replace `- Red team: pending.` by `- Red team: pass with changes (docs/sketches/weierstrass-two-to-one.redteam.md): zeros of ℘′ and the (℘, ℘′) injectivity for C3, the two-class test and ℘′ ≢ 0 added.`

Then rerun `python3 tools/check.py`.

## What was tried

- Probe V (forward direction trivially true): refuted for every pair in six lines.
- Probe J (iff without `z, w ∉ Λ`): refuted for every pair in seven lines.
- The brief's two-class pair (1/4, 3/4): an equality instance (z + w = 1), kept as the first conjunct of `weierstrassP_quarter_eq_ne`.
- Rational-coordinate facts: `decide` does not reduce `(1/4 : ℚ).den`; `simp` closes the 1/n cases, so the tests use only α, β ∈ {0, 1/4, 1/2} and derive 3ω₁/4 ∉ Λ from ω₁/4 ∉ Λ by `sub_mem`. `convert … using 1` on a goal `x ∉ S` leaves a `Prop` equality that only `ring_nf` closes; the tests use `using 2`.
- An alternative for `℘′ w = 0 → 2w ∈ Λ` through the roots of 4x³ − g₂x − g₃ (the three half-period values are distinct by `weierstrassP_eq_iff`): set aside, longer than the order-sum argument and tied to the cubic.
