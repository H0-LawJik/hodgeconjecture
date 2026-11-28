# Red team: `weil-surface-rank`

Date: 2026-11-28. Candidate: commit `bd4dc62` on `track/weil-surface-rank` (issue #280), file `HodgeLadder/Weil/Surface/Rank.lean` (module `HodgeLadder.Weil.Surface.Rank`, namespace `HodgeLadder.Weil`, 16 declarations named in the ledger), root-imported from `HodgeLadder.lean`; ledger entry set `checked` with `depends_on` extended by `weil-surface-reduction`, roadmap row and gaps row added. Merge base `ea09b75`; `main` has since moved to `3e35821` (ledger and roadmap only, so the branch needs a rebase before merge). Pin upstream `2ead713`, Lean and Mathlib `v4.35.0-rc4`; `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` identical on branch and `main`.

Read: `python3 tools/next.py weil-surface-rank`; ledger entries `weil-surface-rank`, `weil-surface-reduction`, `elliptic-square-cohomology`, `weil-elliptic-square`, `weil-elliptic-square-nonzero`, `weil-elliptic-square-grpobj`, `weil-surface`; decision 0013; plan `docs/notes/2026-11-27-t1-plan.md` node F2; red-team files `weil-surface-statement` (option O2) and `weil-surface-reduction`; `docs/conventions.md` rows "Weil space", "Weil type (balance) and the root i√d", "de Rham cup order", "Pullback on de Rham cohomology", "Base change ℂ ⊗_ℚ M and the rank of an infinite-dimensional space"; `docs/references.md` keys `Weil1977`, `vanGeemen1994`, `Mumford1970`; `HodgeLadder/Weil/{Space,Algebraic,Surface/Statement,Surface/Reduction}.lean`; `HodgeLadder/Hodge/DeRhamPullback.lean` (definition of `deRhamPullback`); Mathlib `RingTheory/Flat/Equalizer.lean`, `RingTheory/Flat/Basic.lean`, `LinearAlgebra/TensorProduct/Tower.lean`, `Algebra/Module/Submodule/Bilinear.lean`.

Scratch: `rt-wsr-scratch/` in the worktree (`Probe.lean`, `Probe2.lean`, `Probe3.lean`), each run with `lake env lean` against the built `.olean`; deleted after the pass. Lean claims marked "scratch" below elaborated there.

**Verdict: pass with changes.** `finrank_weilSpace_of_rank_span` is the ledger's statement, slightly stronger (no dimension hypothesis), proved exactly with standard axioms, and true for the right reason: rank 4 and conjugation split `H¹_dR` into two planes, rank 6 and the span make `H²_dR ≅ ∧²H¹_dR`, and the `−d`-eigenspace is `∧²V₊ ⊕ ∧²V₋`. The sign test separates the two eigenvalue conventions (2 against 4). No step of the proof reads the balance clause of `IsWeilTypeSurface`; the count holds from `0 < d` and `(f^*)² = −d` alone (compiled in scratch), and that stronger form is the one the instance test `weil-elliptic-square-nonzero` can consume before `hodge-filtration-pullback` closes. No posted future rung supplies the rank-6 hypothesis on `E × E`. Mathlib has the kernel-of-base-change identity as `Module.Flat.ker_lTensor_eq`, which the gaps row denies. The changes add the balance-free form, correct the gaps row and the ledger and convention text; no statement is weakened.

## Findings

1. **Fidelity: the statement is the ledger's, and the count is the literature's.** Literature ([Weil1977]; [vanGeemen1994] §5; locators unverified): for a complex abelian surface A with K = ℚ(√−d) acting, H¹(A; ℚ) is a 2-dimensional K-vector space and W_K = ∧²_K H¹(A; ℚ) is a K-line, so dim_ℚ W_K = 2, with W_K ⊗ ℂ = ∧²V₊ ⊕ ∧²V₋ (the count follows from the definition; no source locator is checked). Field by field against `bd4dc62`:

   | Field | Literature / ledger title | Lean | Match |
   |---|---|---|---|
   | variety | abelian surface; ledger: "smooth projective integral surface" | `A : Over (Spec ↧ℂ)`, `[IsIntegral A.left] [Smooth A.hom] [IsProjective A.hom]`, no `dim`, no `GrpObj` | stronger; the module docstring and the ledger note say "no dimension hypothesis", the title still says "surface" (O3) |
   | K-action | f with f² = [−d] and signature (1, 1) | `IsWeilTypeSurface A f d` | as posted; only `0 < d` and condition 2 are used (finding 3) |
   | b₁ = 4 | rank H¹ = 4 | `finrank ℂ H_dR^1(A) = 4` | yes through `deRhamBaseChangeEquiv` (rung `de-rham-rational-base-change`), as in `weil-surface-reduction` |
   | H² = ∧²H¹ | the cup map ∧²H¹ → H² is an isomorphism | span hypothesis (verbatim the one of `weil-surface-reduction`) and `finrank ℂ H_dR^2(A) = 6` | yes: span gives surjectivity, rank 6 = C(4, 2) gives injectivity; the ledger note explains why span alone gives only `≤ 2` |
   | W_K | ∧²_K H¹ | `weilSpace A f d = ker (pullbackCohLinear f 2 + d • id)`, the `−d`-eigenspace, `d : ℕ` cast to ℚ | yes (rung `weil-space`, row "Weil space") |
   | conclusion | dim_ℚ W_K = 2 | `Module.finrank ℚ (weilSpace A f d) = 2` | yes; `finrank` 2 ≠ 0 forces finite dimension, so the `finrank`-of-infinite-is-0 trap of row "Base change" does not apply |

   T1's rank count is not stated upstream; this rung restates nothing of record.

2. **Hypotheses are satisfiable in the model; no scheme is known to meet them at the pin.** The abstract count `finrank_ker_sub_smul_eq_two` is applied with every hypothesis discharged on `ℂ⁴`, `∧²ℂ⁴`, `modelEndo`, `modelWedgeEndo` (`finrank_ker_modelWedgeEndo_both`); I recomputed the eigenspaces by hand: `−1`: `e02 − e13`, `e03 + e12`; `+1`: `e01`, `e23`, `e02 + e13`, `e03 − e12`, ranks 2 and 4, as the file proves. On schemes the hypotheses meet no known `A`: no projective X with `H¹ ≠ 0` has a computed `H¹_dR` rank at the pin. The planned instance is `E × E`, and the posted rungs do not cover the hypotheses exactly:
   - `elliptic-square-cohomology` (open) posts `finrank H_dR^1 = 4` and the span, and no `finrank ℂ H_dR^2 = 6` (change 4, O4);
   - `IsWeilTypeSurface` on `E × E` is a step of `weil-elliptic-square` (open), which needs balance and so `hodge-filtration-pullback` (open); the balance-free form of change 1 needs only `(f^*)² = −1` on `H¹(E × E; ℚ)` (from `elliptic-curve-cohomology` through `pullback-functorial`);
   - `weil-elliptic-square-nonzero` (open, depends on `elliptic-square-cohomology`, `weil-space`) posts `finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2` with explicit elements; its rank half is the balance-free form at `d = 1` once rank 6 is supplied (change 4).

3. **Not trivially true; one hypothesis unused.** Scratch `Probe2.lean`: with no hypotheses, `simp [weilSpace]` unfolds the goal to `finrank ℚ ↥(Pullback.pullbackCohLinear f 2 + ↑d • LinearMap.id).ker = 2` and stops; `omega`, `decide`, `rfl` fail. No definition unfolds to `True`, no `ℕ∞` coercion, no empty index type. Use of each hypothesis, read from the proof:
   - `hrank1`: `finrank_ker_eq_two_of_conj` (ranks of `V±`); with ranks (3, 1), allowed without conjugation, the `−d`-eigenspace is `∧²P` of rank 3;
   - `hrank2`: `finrank_ker_sub_smul_eq_two` (`hW`); without it the count is `≤ 2` (a quotient of `∧²ℂ⁴` killing `e02 − e13` gives rank 1);
   - `hspan`: `htop`; without it `H²` can carry an extra `−d`-eigenvector outside the products;
   - `0 < d`: `weilRoot_ne_zero`, so `s ≠ 0`, `s * s ≠ 0`;
   - condition 2 of `IsWeilTypeSurface`: `hW.deRhamPullback_sq` gives `hT`;
   - **balance (`hW.2.2`) is unused.** Scratch `Probe.lean` compiles `deRhamPullback_sq_of_sq` and `finrank_weilSpace_of_sq` (text in change 1) from `0 < d` and `∀ x, f^* (f^* x) = −d • x` only, standard axioms, and derives `finrank_weilSpace_of_rank_span` from it in one term. Mathematically right: the rank of W_K does not depend on the signature (it is 2 also in signature (2, 0), where W_K ⊗ ℂ = H^{2,0} ⊕ H^{0,2}). The unused hypothesis does not make the theorem trivial; it makes it weaker than it needs to be, and blocks the instance test on `hodge-filtration-pullback` (finding 2).

4. **Interface axioms.** Not an interface rung; no structure, no axiom (decision 0003).

5. **Checker, axioms, declarations.** `python3 tools/check.py --no-build` in the worktree (build current, `Rank.olean` of 15:15): `ACCEPTED: all checks passed`. Axioms lines for the 16 ledger declarations: `[Classical.choice, Quot.sound, propext]` for 15, `[Quot.sound, propext]` for `conj_baseChange_add_smul`. Every ledger name is the declaration of that name in `HodgeLadder/Weil/Surface/Rank.lean` (namespace `HodgeLadder.Weil`, read in full). No `sorry`, `admit`, `native_decide`, `axiom`, `set_option`, instance or attribute in the file.

6. **Signs and normalizations.**

   | Convention | Where | Truth depends on it? | Check |
   |---|---|---|---|
   | eigenvalue `−d` on `H²` | `weilSpace`, row "Weil space" | yes: the reversed convention is `weilSpace A f (−d)` (scratch `Probe2.lean`: `ker (pullbackCohLinear f 2 − d • id) = weilSpace X f (−d)`), of rank 4 under the same hypotheses | enters once, as `s * s` with `weilRoot_sq : (i√d)² = −d`, in `finrank_weilSpace_of_rank_span` (`← sq, weilRoot_sq, neg_smul, sub_neg_eq_add`) and in the sign test (`← sq, weilRoot_sq`, `Rat.cast_neg`); `finrank_weilSpace_eq` turns `c : ℚ` into `(c : ℂ)` through `eq_ratCast` and `Rat.cast_natCast`, no scalar |
   | sign test | `finrank_weilSpace_neg_of_rank_span` | separates the conventions: 2 for `−d`, 4 for `+d`, on hypotheses satisfied by the model (finding 2) | checked |
   | root `i√d`, `conj (i√d) = −i√d` | row "Weil type (balance) and the root i√d" | no: the count is symmetric in `V₊`, `V₋` | `Complex.conj_ofReal` |
   | Koszul sign `(−1)^{1·1}` | `deRhamCup_self_of_odd`, row "de Rham cup order" | the proof needs `x ∪ x = 0` on `H¹` (`hB`): with a symmetric product the plane products span rank 3 each and the count fails; the statement involves `deRhamCup` only through the span hypothesis, invariant under a sign or a nonzero scalar on the product, and alternation is also invariant under both | checked rung `de-rham-cup-antisymm-h1` (change 5b) |
   | `Ψ` and its `−1` in degree (1, 1) | row "Cup product" | not used: the rung lives on `H_dR` and `H²(A; ℚ)` through `deRhamBaseChangeEquiv`, no singular comparison | none |
   | ℂ ⊗_ℚ M, left factor; `deRhamPullback` as the conjugate of the base change | rows "Base change", "Pullback on de Rham cohomology" | no for ranks: `finrank_ker_conj` and `finrank_ker_baseChange` hold for any linear equivalence and any field extension | `deRhamPullback_add_smul_eq` is `rfl` after `conj_baseChange_add_smul`, matching the definition `deRhamBaseChangeEquiv X n ∘ₗ (pullbackCohLinear g n).baseChange ℂ ∘ₗ (deRhamBaseChangeEquiv Y n).symm` (change 5c) |
   | flatness of ℂ over ℚ | Mathlib `Module.Flat` instance for a field | no choice involved; any field extension is flat | instance found by search; `ker_baseChange_eq` is Mathlib's `Module.Flat.ker_lTensor_eq A A φ` (finding 9) |

   No new row is needed; changes 5a to 5c append to three existing rows.

7. **Equality first (decision 0004).** The rung is an identity of natural numbers, proved exactly (`= 2`, `= 4`), no scalar. It is the companion of the inclusion `weilSpace A f d ≤ Hdg^1(A; ℚ)` of `weil-surface-reduction` (checked): under the reduction's hypotheses plus rank 6 the inclusion holds on a rank-2 space. A one-line corollary pairing the two (O5) would put that on record; the equality the inclusion serves is `Hdg^1 = algebraicCycleClassSpan 1` (`lefschetz-1-1-equality`, checked).

7b. **Non-vacuity.** Abstract level: `HodgeLadder.Weil.finrank_ker_modelWedgeEndo_both` exists and discharges every hypothesis of `finrank_ker_sub_smul_eq_two`. Scheme level, the smallest test that fails if the hypotheses were contradictory is `Module.finrank ℚ (HodgeLadder.Weil.weilSpace HodgeLadder.Tests.ellipticSquare HodgeLadder.Tests.ellipticWeilEndo 1) = 2`, rung `weil-elliptic-square-nonzero` (open), stated against upstream's `AlgebraicGeometry.ComplexPoint` cohomology `H^2(X; ℚ)` and `deRhamHypercohomology`. It does not exist yet; change 1 and the rank-6 fact of change 4 make it a corollary of this rung.

8. **Pin drift.** None: branch and `main` share `2ead713` and `v4.35.0-rc4`; every definition the rung reads (`weilSpace`, `IsWeilTypeSurface`, `deRhamPullback`, `deRhamBaseChangeEquiv`, `deRhamCupBilinear`, `deRhamConjSemilinear`) was checked at that commit.

9. **Base change, flatness and the copied argument.**
   - `ker_baseChange_eq` is honest (`Module.Flat.lTensor_exact` on `ker φ → M → N`), and Mathlib already has it: `Module.Flat.ker_lTensor_eq` (`Mathlib/RingTheory/Flat/Equalizer.lean:36`), `ker (AlgebraTensorModule.lTensor S M f) = range (AlgebraTensorModule.lTensor S M (ker f).subtype)`. With `S = M = A`, `LinearMap.baseChange A f` is `AlgebraTensorModule.map id f` and `Submodule.baseChange A p` is `range (p.subtype.baseChange A)`, both by definition, so scratch `Probe.lean` closes `ker_baseChange_eq` by the term `Module.Flat.ker_lTensor_eq A A φ`. The gaps row's "no kernel-of-base-change identity" is wrong (change 2).
   - `finrank_ker_baseChange` uses `Submodule.toBaseChange.toLinearEquiv` (Mathlib `RingTheory/Flat/Basic.lean:437`) and `Module.finrank_baseChange`; correct, and holds also when both sides are infinite-dimensional (both 0).
   - `finrank_span_image2_le_mul`: the span is Mathlib's `Submodule.map₂ B U U'` (`map₂_eq_span_image2`); Mathlib has no rank bound for `map₂` and no `finrank` of `⋀²`, so the local lemma stands; the gaps row may name `Submodule.map₂` (change 2).
   - `finrank_ker_eq_two_of_conj` repeats lines `memP` to `hN2` of `ker_sub_smul_le_of_isBalanced`. `python3 tools/pinwalk.py --hubs` lists no Weil module as FROZEN (the frozen hubs are `Cup.SingularCup`, `General.Ext`, `Cup.SheafExact`, `Cup.Yoneda`, `Cup.RationalExt`, `Cup.Product`); `Reduction` has two downstream modules (`Rank`, the root). Keeping the copy costs about 30 lines and no truth; factoring it is O1.

10. **Kernel time and ledger text.** Scratch `Probe.lean` re-checked a copy of `deRhamPullback_add_smul_eq` with `set_option profiler true`: type checking 23.2 s (with a second Lean job on the machine); the variant ending `rw [..., deRhamPullback]` in `Probe3.lean` costs 25.8 s, so the delta step is not the cost and the ledger's "about 20 s" stands. The whole scratch file took 64 s of wall time, in line with "module about 70 s". Ledger text: the note is accurate except "Red team: pending" and the dependency `rational-cohomology-finite-dimensional`, which no step uses (finiteness comes from `finrank = 6` through `Module.finite_of_finrank_pos`; O2). The roadmap row points to the statement red team only (change 6).

## Required changes

1. `HodgeLadder/Weil/Surface/Rank.lean`, section `Surface`, before `finrank_weilSpace_of_rank_span`: add the balance-free form (compiled in scratch with standard axioms), and add both names to the ledger `declarations`:

   ```lean
   /-- `(f^*)² = −d` on `H¹(A; ℚ)` gives `(deRhamPullback f 1)² = −d` on `H¹_dR(A)`: the proof of
   `IsWeilTypeSurface.deRhamPullback_sq` with condition 2 alone. -/
   theorem deRhamPullback_sq_of_sq {f : A ⟶ A} {d : ℕ}
       (hsq : ∀ x : H^1(A; ℚ), Cup.pullbackCoh f 1 (Cup.pullbackCoh f 1 x) = -(d : ℚ) • x)
       (x : H_dR^1(A)) :
       deRhamPullback f 1 (deRhamPullback f 1 x) = -(d : ℂ) • x := by
     have key : deRhamPullback f 1 ∘ₗ deRhamPullback f 1 = (-(d : ℂ)) • LinearMap.id := by
       refine LinearMap.ext_on (span_range_fieldToDeRhamCohomology_rat A 1) ?_
       rintro _ ⟨α, rfl⟩
       rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
         deRhamPullback_fieldToDeRhamCohomology, deRhamPullback_fieldToDeRhamCohomology, hsq α,
         fieldToDeRhamCohomology_smul]
       simp only [neg_smul, Nat.cast_smul_eq_nsmul]
     exact LinearMap.congr_fun key x

   /-- **The rank of the Weil space without balance.** With `0 < d`, `(f^*)² = −d` on
   `H¹(A; ℚ)`, `finrank ℂ H_dR^1(A) = 4`, `finrank ℂ H_dR^2(A) = 6` and the span hypothesis,
   `finrank ℚ (weilSpace A f d) = 2` and `finrank ℚ (weilSpace A f (−d)) = 4`. The signature
   condition of `IsWeilTypeSurface` is not needed: the rank of W_K is 2 in every signature. -/
   theorem finrank_weilSpace_of_sq (f : A ⟶ A) (d : ℕ) (hd : 0 < d)
       (hsq : ∀ x : H^1(A; ℚ), Cup.pullbackCoh f 1 (Cup.pullbackCoh f 1 x) = -(d : ℚ) • x)
       (hrank1 : finrank ℂ H_dR^1(A) = 4) (hrank2 : finrank ℂ H_dR^2(A) = 6)
       (hspan : Submodule.span ℂ
         (Set.image2 (fun x y : H_dR^1(A) => deRhamCup x y 2 (by norm_num)) Set.univ Set.univ) = ⊤) :
       Module.finrank ℚ (weilSpace A f d) = 2 ∧ Module.finrank ℚ (weilSpace A f (-(d : ℚ))) = 4
   ```

   with the proof of `finrank_ker_deRhamPullback_two`, `hT` from `deRhamPullback_sq_of_sq A hsq x`, `hs` from `weilRoot_ne_zero hd`, closed by `rw [← sq, weilRoot_sq] at h1 h2; rw [neg_smul, sub_neg_eq_add] at h1` and `finrank_weilSpace_eq` with `Rat.cast_natCast` (and `Rat.cast_neg` for the second). `finrank_weilSpace_of_rank_span` may then be `(finrank_weilSpace_of_sq A f d hW.1 hW.2.1 hrank1 hrank2 hspan).1`. Add to the docstring of `finrank_weilSpace_of_rank_span`: "Balance is not used; `finrank_weilSpace_of_sq` is the same count from `0 < d` and `(f^*)² = −d` alone."

2. `docs/gaps.md`, the row added by this rung, fourth column: replace "Mathlib has `Submodule.baseChange`, `Module.Flat.lTensor_exact` and `Submodule.toBaseChange_injective`, no kernel-of-base-change identity and no rank count for products of eigenvectors" by "`ker_baseChange_eq` is Mathlib's `Module.Flat.ker_lTensor_eq A A φ` (`RingTheory/Flat/Equalizer.lean`) up to the definitions of `LinearMap.baseChange` and `Submodule.baseChange`, kept as a named wrapper; the span of products is Mathlib's `Submodule.map₂` (`map₂_eq_span_image2`), with no rank bound in Mathlib; no rank count for products of eigenvectors". Replace the proof of `ker_baseChange_eq` by the term `Module.Flat.ker_lTensor_eq A A φ` and its docstring's last clause by "(Mathlib's `Module.Flat.ker_lTensor_eq` in the `baseChange` spelling)".

3. `ledger/ladder.json`, rung `weil-surface-rank`, note: replace "Red team: pending." by "Balance (the third clause of IsWeilTypeSurface) is not used: finrank_weilSpace_of_sq gives both counts from 0 < d and (f^*)² = −d on H¹(A; ℚ). Red team docs/sketches/weil-surface-rank.redteam.md: pass with changes."; add `HodgeLadder.Weil.deRhamPullback_sq_of_sq` and `HodgeLadder.Weil.finrank_weilSpace_of_sq` to `declarations`.

4. `ledger/ladder.json`: append to the note of `elliptic-square-cohomology`: "Does not supply finrank ℂ H_dR^2(ellipticSquare) = 6, the third hypothesis of weil-surface-rank (finrank_weilSpace_of_sq); the rank count on E × E needs it as well (b₂ = 6, Künneth; red team docs/sketches/weil-surface-rank.redteam.md)." Append to the note of `weil-elliptic-square-nonzero`: "The rank half follows from HodgeLadder.Weil.finrank_weilSpace_of_sq at d = 1 given finrank H_dR^1 = 4, finrank H_dR^2 = 6, the span (elliptic-square-cohomology plus the rank 6 fact) and (ellipticWeilEndo^*)² = −1 on H¹(ellipticSquare; ℚ), with no balance and so no hodge-filtration-pullback; the explicit elements remain this rung's content."

5. `docs/conventions.md`:
   - a. Row "Weil space", column "Status": append "; under rank 4, rank 6 and the span on `H_dR`, `finrank ℚ (weilSpace A f d) = 2` and `finrank ℚ (weilSpace A f (−d)) = 4` (`finrank_weilSpace_of_rank_span`, `finrank_weilSpace_neg_of_rank_span`, `finrank_weilSpace_of_sq`), so the sign separates 2 from 4 (red team 2026-11-28, `weil-surface-rank`)".
   - b. Row "de Rham cup order", column "Results whose truth depends on it": after "insensitive to a sign or nonzero scalar" append "; `weil-surface-rank` likewise (span hypothesis only in the statement, `deRhamCup_self_of_odd` in the proof, where a symmetric product would break the count)".
   - c. Row "Base change ℂ ⊗_ℚ M and the rank of an infinite-dimensional space", column "Status": append "; kernels commute with the flat base change ℚ → ℂ (`HodgeLadder.Weil.ker_baseChange_eq`, Mathlib's `Module.Flat.ker_lTensor_eq`) and `finrank ℂ (ker (φ.baseChange ℂ)) = finrank ℚ (ker φ)` (`finrank_ker_baseChange`), both sides 0 when infinite; `deRhamPullback f 2 + c = e ∘ (f^* + c)_ℂ ∘ e⁻¹` by `rfl` (red team 2026-11-28, `weil-surface-rank`)".

6. `docs/roadmap.md`, row `weil-surface-rank`: append "; balance unused (`finrank_weilSpace_of_sq`)" after "(sign check)" and replace the final `docs/sketches/weil-surface-statement.redteam.md` by "`docs/sketches/weil-surface-statement.redteam.md` (O2); `docs/sketches/weil-surface-rank.redteam.md`".

## Optional changes

- O1. Move `finrank_ker_eq_two_of_conj` into `HodgeLadder/Weil/Surface/Reduction.lean` before `ker_sub_smul_le_of_isBalanced` (not a frozen hub; only `Rank` and the root import it) and replace the lines `memP` to `hN2` there by `obtain ⟨hP2, hN2⟩ := finrank_ker_eq_two_of_conj T J hT hs hconj hJ hTJ hrank`, or move the general linear algebra of this file (`finrank_ker_sub_smul_eq_two`, `finrank_span_image2_*`, `finrank_ker_eq_two_of_conj`) to `HodgeLadder.General.EigenProducts`, dropping it from layer 50 to layer 0.
- O2. Drop `rational-cohomology-finite-dimensional` from `depends_on` of `weil-surface-rank`, or add to the note "finiteness from finrank H_dR^2 = 6; rational-cohomology-finite-dimensional is not used".
- O3. Ledger title: replace "on a smooth projective integral surface A" by "on a smooth projective integral A (no dimension hypothesis)", matching the note and the Lean.
- O4. New rung (foundation, open), `elliptic-square-h2-rank`: `Module.finrank ℂ H_dR^2(Tests.ellipticSquare) = 6`, depending on `elliptic-square-cohomology`; or fold it into the title of `elliptic-square-cohomology`.
- O5. Corollary in this file: `weilSpace A f d ≤ Hdg^1(A; ℚ) ∧ Module.finrank ℚ (weilSpace A f d) = 2` under the hypotheses of `finrank_weilSpace_of_rank_span`, from `weilSpace_le_hodge_of_rank_span` and the count, so the non-vacuous inclusion is one declaration.

## Attempts that failed

- Short proofs of `finrank ℚ (weilSpace A f d) = 2` with no hypotheses: `simp [weilSpace]` only unfolds, `omega`, `decide`, `rfl` fail (scratch `Probe2.lean`). A first probe of the reversed-convention identity by `rw [weilSpace, neg_smul, ← sub_eq_add_neg]` timed out at `whnf` in the closing `rfl`; the `ext` and `mem_weilSpace_iff` form compiled.
- Speeding up `deRhamPullback_add_smul_eq` by an explicit delta step (`rw [..., deRhamPullback]`): 25.8 s against 23.2 s, no gain.
- A contradiction among the scheme-level hypotheses: nothing at the pin forces `H¹_dR(A) = 0` or `finrank H_dR^2(A) ≠ 6`; the model shows the linear algebra is consistent.
- A use of balance anywhere in the proof: none (finding 3).
