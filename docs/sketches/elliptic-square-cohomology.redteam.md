# Red team: `elliptic-square-cohomology`

Date: 2026-11-28. Candidate: commit `7a48f47` on `track/elliptic-square-cohomology` (#380, node C8 of `docs/notes/2026-11-27-t1-plan.md`), file `HodgeLadder/Tests/EllipticSquareCohomology.lean` (module `HodgeLadder.Tests.EllipticSquareCohomology`, 21 declarations named in the ledger), root-imported; ledger entry set `checked`, `depends_on` extended by six rungs, conventions row "Cohomology of E × E in degrees one and two" and a gaps row added. Merge base `e40891a` = `main`. Pin upstream `2ead713`, Lean and Mathlib `v4.35.0-rc4`; `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` identical on branch and `main`.

Read: `python3 tools/next.py` for `elliptic-square-cohomology`, `elliptic-square-h2-rank`, `weil-elliptic-square`, `weil-elliptic-square-nonzero`; the file in full; `docs/sketches/elliptic-curve-cohomology.redteam.md`, `docs/sketches/weil-surface-rank.redteam.md`; conventions rows "Torus data on E", "Cohomology of E and the action of [i]", "Abelian surface E × E and the Weil endomorphism" and the new row; `HodgeLadder/Torus/Singular/Pullback.lean` (`homeoWinding`, `homeoCup`, `prodTorusHomeo`), `HodgeLadder/General/ComplexPointProd.lean` (`pointProdHomeomorph`), `HodgeLadder/Cup/CupSingular.lean` (`cup_singular_comparison'`), `HodgeLadder/Hodge/DeRhamCup.lean` (`fieldToDeRhamCohomology_cup`), `HodgeLadder/Weil/{Space,Surface/Statement,Surface/Reduction,Surface/Rank}.lean`, `HodgeLadder/Tests/EllipticSquareWitness.lean`; upstream `Other/AlgebraicGeometry/Cohomology/SingularComparison.lean`.

Scratch: `scratch-rt-esq/` in the worktree (`Consumers.lean`, `Hsq.lean`, `Elements.lean`, `W2.lean`), each run alone with `lake env lean` against the built `.olean` files of both branches; deleted after the pass. Claims marked "scratch" elaborated there with the three standard axioms.

**Verdict: pass with changes.** The five conjuncts of `elliptic_square_cohomology` are the ledger title, each an exact statement about the fixed classes `b = (pr₁^* x₁, pr₁^* x₂, pr₂^* x₁, pr₂^* x₂)`. The index order and the direction of the chart are theorems of the file (`rationalCohomology_ellipticSquareH1` by `fin_cases`, over `homeoWinding_ellipticSquare_castAdd`, `_natAdd`), so a swapped factor or a swapped `x₁, x₂` would fail to compile. The one sign, `Ψ(bᵢ ∪ bⱼ) = −H^*(aᵢ ⌣ aⱼ)`, is the same instance of `cup_singular_comparison'` at `p = q = 1` that gives C7's `Ψ(x₁ ∪ x₂) = −h^*(a₀ ⌣ a₁)`. The rank and span lemmas enter `weilSpace_le_hodge_of_rank_span` and `finrank_weilSpace_of_sq` verbatim at `ellipticSquare` (scratch). With `elliptic-square-h2-rank`, scratch closes the rank half of `weil-elliptic-square-nonzero` (F2) and the membership of its first element, and checks the generic lemma behind the second; F1 still needs balance. The changes correct one over-claim in the new conventions row, extend the "Abelian surface" row, and fix ledger and roadmap text. No statement changes.

## Findings

1. **Fidelity.** Literature: for connected X, Y with `H⁰ = ℚ`, Künneth gives `H¹(X × Y; ℚ) = pr₁^* H¹(X) ⊕ pr₂^* H¹(Y)` and `b₂(E × E) = 1 + 2·2 + 1 = 6` ([Hatcher2002] §3.B, locator unverified); for a complex torus `H*(T; ℤ) ≅ ∧* H¹`, so `H²` is spanned by cups of an `H¹` basis ([Mumford1970] §1, locator unverified). Field by field:

   | Field | Literature / ledger title | Lean | Match |
   |---|---|---|---|
   | variety | E × E, E : y²z = x³ − xz² | `ellipticSquare = ellipticCurve ⨯ ellipticCurve` in `Over (Spec ↧ℂ)` (rung `elliptic-square-witness`) | yes |
   | H¹ basis | pr₁^* and pr₂^* of a basis of H¹(E) | `ellipticSquareH1 = ![pullbackCoh prod.fst 1 x₁, pullbackCoh prod.fst 1 x₂, pullbackCoh prod.snd 1 x₁, pullbackCoh prod.snd 1 x₂]`, `linearIndependent_ellipticSquareH1`, `span_ellipticSquareH1` on upstream's `H^1(ellipticSquare; ℚ)` | yes |
   | H² span | cups of H¹ classes span H² | `span_ellipticSquareH2` over the six `cup bᵢ bⱼ`, `i < j` (the ladder's `Cup.cup` on upstream's sheaf cohomology) | yes |
   | rank H¹_dR | finrank 4 | `finrank_deRham_one_ellipticSquare : finrank ℂ H_dR^1(ellipticSquare) = 4` | yes |
   | H²_dR span | deRhamCup of H¹_dR classes spans H²_dR | `span_deRhamCup_ellipticSquare`, the `hspan` spelling of `weil-surface-reduction` | yes (finding 9) |

   The route avoids Künneth: `H = ellipticSquareTorusHomeo : (E × E)(ℂ) ≃ₜ T⁴` and transport of `torus-singular-cohomology` along `Ψ` and `H`. Nothing here restates an upstream statement. `ellipticSquarePsi` has the body of upstream's `rationalCohomologyLinearEquivSingularCohomology` (`SingularComparison.lean:48`, `(rationalCohomologyAddEquivSingularCohomology X n).toLinearEquiv _`), as for `ellipticPsi`.

2. **Hypotheses.** None: every declaration is a closed statement about fixed objects; the instances `IsIntegral`, `Smooth`, `IsProjective`, `T2Space` on `ellipticSquare` come from `elliptic-square-witness`, and the file adds only `local instance`s of the Prop `ParacompactSpace U` (`ellipticSquare_openParacompactSpace`, upstream's `ComplexPoint.openParacompactSpace`).

3. **Trivial truth.** Tried: (a) H¹ collapsing: excluded, four independent vectors, and the test `ellipticSquareH1_fst_ne_snd` separates the factors. (b) The two span statements on `H²` would hold for a degenerate reason if `H²(E × E; ℚ)` or `H_dR^2(ellipticSquare)` were zero (`Subsingleton` gives `⊤ = ⊥`); this file states no lower bound on `H²`, and `elliptic-square-h2-rank` (`finrank_ellipticSquareH2 = 6`, `finrank_deRham_two_ellipticSquare = 6`) excludes it. (c) `pullbackCoh` along `prod.fst` degenerate: excluded by (a). No definition unfolds to `True`, no `ℕ∞`, no empty index type.

4. **Interface axioms.** Not an interface rung; no structure, no axiom.

5. **Checker.** `python3 tools/check.py --no-build` on `track/elliptic-square-h2-rank` (which contains this commit): `ACCEPTED: all checks passed`, no sorry, no placeholder warning. All 21 ledger declarations print `[Classical.choice, Quot.sound, propext]`; each name is the declaration of that name in the file (read in full). No `sorry`, `admit`, `native_decide`, `axiom`, `set_option` or global instance in the file.

6. **Signs and normalizations.**

   | Convention | Where | Truth depends on it? | Check |
   |---|---|---|---|
   | chart direction: `pointProdHomeomorph z = (map prod.fst z, map prod.snd z)` | `ComplexPointProd.lean:251`, `rfl` | yes for the index order | `homeoWinding_ellipticSquare_castAdd` is a theorem: coordinate `castAdd 2 i` of `H` is `cohomologyMap (pointMap prod.fst)` of `homeoWinding h i` |
   | `Fin.append`, first factor at `castAdd` | `prodTorusHomeo = (h₁.prodCongr h₂).trans (Fin.appendHomeomorph m n)` | yes for the index order | same two theorems |
   | index order b₀ ↔ castAdd 2 0, b₁ ↔ castAdd 2 1, b₂ ↔ natAdd 2 0, b₃ ↔ natAdd 2 1 | `rationalCohomology_ellipticSquareH1` | for coefficient statements through Ψ | `fin_cases k` with `show` of each `![…]` entry; `castAdd 2 0 = 0`, …, `natAdd 2 1 = 3` |
   | Ψ x₁ = `homeoWinding h 0`, Ψ x₂ = `homeoWinding h 1` | C7 (`rationalCohomology_sheafWindingClass_angleOne`, `_angleTwo`) | inherited | rows "Torus data on E", "Cohomology of E and the action of [i]" |
   | Ψ naturality, sign + | `rationalCohomologyAddEquivSingularCohomology_pullbackCoh` (rung `pullback-singular-naturality`) | yes for Ψ bₖ | exact |
   | `(−1)^{pq}` of the cup comparison, `p = q = 1` | `cup_singular_comparison'` | yes for `rationalCohomology_ellipticSquareH2` only | finding 7 |
   | `ι (α ∪ β) = deRhamCup (ι α) (ι β)` | `fieldToDeRhamCohomology_cup` | no for spans; it is exact (no sign, no scalar) | read `DeRhamCup.lean:208` |
   | `finrank ℂ H_dR^n = finrank ℚ H^n` | `finrank_deRham_eq_finrank_rat` | rank only | rung `de-rham-rational-base-change` |

   The new conventions row states the chart, the index order and the sign correctly. Its "truth depends" cell over-claims for F2 (finding 8, change 1).

7. **The sign against C7.** `Ψ(bᵢ ∪ bⱼ) = (−1)^{1·1} (Ψ bᵢ ⌣ Ψ bⱼ) = −(homeoWinding H i ⌣ homeoWinding H j) = −homeoCup H ⟨(i, j), _⟩`, and `homeoCup H p = H^*(aᵢ ⌣ aⱼ)` (`cohomologyEquivOfHomeomorph_coordCup`, no sign). C7's `rationalCohomology_cup_ellipticWinding` is the same lemma at `ellipticCurve`. Cross-check: `b₀ ∪ b₁ = pr₁^*(x₁ ∪ x₂)` by `pullbackCoh_cup`, and `cohomologyMap (pointMap prod.fst)` carries `−homeoCup h ⟨(0, 1), _⟩` to `−homeoCup H ⟨(0, 1), _⟩` by the two coordinate lemmas and singular cup naturality, so both minus signs are one sign (argued from the lemma statements, not compiled). The proof ends in `simp` after rewriting `(−1 : ℤ)^(1·1)`; the statement carries the minus, and the opposite sign would be a different, false, statement (the `homeoCup H p` are nonzero, independent, and the coefficients are rational).

8. **Over-claim in the new conventions row.** Its third cell says the index order and the sign of `Ψ(bᵢ ∪ bⱼ)` are load-bearing "in particular [for] the two Weil classes of `weil-elliptic-square-nonzero` written in the bᵢ ∪ bⱼ". Those classes are sheaf classes, and membership in `weilSpace` (defined on upstream's `H^2(X; ℚ)` through `pullbackCohLinear`) passes through no `Ψ`. By hand with C7's matrix (`[i]^* x₁ = −x₂`, `[i]^* x₂ = x₁`, so `([i]³)^* x₁ = x₂`, `([i]³)^* x₂ = −x₁`) and `ellipticWeilEndo = [i] × [i]³`: `f^* b₀ = −b₁`, `f^* b₁ = b₀`, `f^* b₂ = b₃`, `f^* b₃ = −b₂`, hence `f^* w₁ = −w₁`, `f^* w₂ = −w₂` for `w₁ = b₀ ∪ b₂ + b₁ ∪ b₃`, `w₂ = b₀ ∪ b₃ − b₁ ∪ b₂`; scratch `Elements.lean` checks `w₁ ∈ weilSpace ellipticSquare ellipticWeilEndo 1`, and `W2.lean` the generic lemma for `w₂` (finding 10). What the membership does depend on: the choice `[i] × [i]³`. For `prod.map ellipticI ellipticI`, `f^* b₂ = −b₃`, `f^* b₃ = b₂`, and `w₁` lies in the `+1` eigenspace; the Weil classes are then `b₀ ∪ b₂ − b₁ ∪ b₃` and `b₀ ∪ b₃ + b₁ ∪ b₂`. Replacing rot by rot⁻¹ on both factors (C7's matrix sign) keeps both memberships. The "Abelian surface E × E" row says the choice matters for no claim of F2 (it lists only `(f^*)² = −1` and the rank); the explicit elements are such a claim (change 2).

9. **Consumers (types).** Scratch `Consumers.lean`, 12 s:

   ```lean
   example (hW : HodgeLadder.Weil.IsWeilTypeSurface ellipticSquare ellipticWeilEndo 1) :
       HodgeLadder.Weil.weilSpace ellipticSquare ellipticWeilEndo 1 ≤ Hdg^1(ellipticSquare; ℚ) :=
     HodgeLadder.Weil.weilSpace_le_hodge_of_rank_span ellipticSquare ellipticWeilEndo 1 hW
       finrank_deRham_one_ellipticSquare span_deRhamCup_ellipticSquare
   ```

   and `finrank_weilSpace_of_sq ellipticSquare ellipticWeilEndo 1 one_pos hsq finrank_deRham_one_ellipticSquare finrank_deRham_two_ellipticSquare span_deRhamCup_ellipticSquare` elaborate with only `hW`, resp. `hsq`, as hypotheses. Instance arguments resolve by search.

10. **What F1 and F2 still need.**
    - F2 (`weil-elliptic-square-nonzero`): `hsq` is closed in scratch `Hsq.lean` (80 s for the file) from C7's `pullbackCoh_ellipticI_sq`, `ellipticI_comp_self`, `ellipticWeilEndo_comp_self` (`= prod.map ellipticNeg ellipticNeg`), `pullbackCoh_comp`, `prod.map_fst`, `prod.map_snd` and `ellipticSquareH1Basis.ext`, and with it `rt_f2_rank : finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2 ∧ finrank ℚ (weilSpace … (−1)) = 4`, standard axioms (text in O1). `hsq` holds equally for `[i] × [i]`. Membership of `w₁` is closed in scratch (`rt_w1`); for `w₂` the generic lemma over free classes compiled (`W2.lean`), and its instantiation by the same four `rt_f_b` lemmas was not run (`W2.lean`; its last `rw` needs `set_option maxHeartbeats 2000000`, about 55 s of defeq in `neg_one_smul`; a prover should state F2's membership through a lemma over free classes `a₀ … a₃`, as in O1, since direct `rw` with the concrete `pullbackCoh prod.snd 1 x₁` patterns timed out at 200000 heartbeats in `isDefEq` against `pullbackCoh prod.fst` subterms). Left for F2: independence of `w₁, w₂` (disjoint index pairs of `ellipticSquareH2Basis`, rung `elliptic-square-h2-rank`).
    - F1 (`weil-elliptic-square`): `IsWeilTypeSurface ellipticSquare ellipticWeilEndo 1` is `0 < 1 ∧ hsq ∧ IsBalanced (F^1 H_dR^1(ellipticSquare)) (deRhamPullback ellipticWeilEndo 1) (weilRoot 1)`. The first two are closed (above). Balance needs `pr₁^* ω, pr₂^* ω ∈ F¹` (`hodge-filtration-pullback`, open), the eigen relation `[i]^* ω = ±i ω` (`elliptic-curve-h1-eigen`, open), `weilRoot 1 = I` (`Real.sqrt_one`), and `pr_k^* ω ≠ 0` in `H_dR^1(ellipticSquare)`. The last follows from `linearIndependent_fieldToDeRhamCohomology_ellipticSquareH1` with `deRhamPullback_fieldToDeRhamCohomology` and the `ℂ`-span of `ι x₁, ι x₂` on `E` (`span_range_fieldToDeRhamCohomology_rat` with `ellipticH1Basis`); this file does not state it.

11. **Equality first (decision 0004).** Every conclusion is an identity: `span = ⊤` (submodule equalities), `finrank = 4`, `Ψ bₖ = homeoWinding H k` (sign +), `Ψ(bᵢ ∪ bⱼ) = −homeoCup H p` (exact, sign −). No inclusion, no scalar.

11b. **Non-vacuity.** For H¹: `HodgeLadder.Tests.ellipticSquareH1_fst_ne_snd` exists. For the H² spans: `HodgeLadder.Tests.finrank_ellipticSquareH2` and `HodgeLadder.Tests.finrank_deRham_two_ellipticSquare` (rung `elliptic-square-h2-rank`, stacked on this branch) would fail if `H²` were zero.

12. **Pin drift.** None: branch and `main` share `2ead713` and `v4.35.0-rc4`.

13. **Ledger, roadmap, gaps, timing.**
    - Ledger `depends_on` (11 ids, all `checked`) covers every rung whose declarations the file calls: `winding-class-pullback` (`prodTorusHomeo`, `windingClass_comp`, `windingClass_ext`, the `_of_homeomorph` lemmas), `cup-graded-commutative` (`cup_singular_comparison'`), `de-rham-cup` (`fieldToDeRhamCohomology_cup`), `de-rham-rational-span`, `de-rham-rational-base-change`, `pullback-singular-naturality`, `complex-points-prod`. `pullback-functorial` is used by no step here (`pullbackCoh` lives in `Cup.PullbackVariety`); it is the posted edge and the consumers need it; keep.
    - The roadmap row lists 7 of the 11 (missing `winding-class-pullback`, `cup-graded-commutative`, `de-rham-cup`, `de-rham-rational-span`) and names no red-team file (change 3).
    - Ledger note: "span ℂ (image2 (deRhamCup · · 2) univ univ) = ⊤ on H_dR^1(ellipticSquare)" places the span in `H_dR^1`; it lives in `H_dR^2` (change 4).
    - Timing: `lake env lean HodgeLadder/Tests/EllipticSquareCohomology.lean` took 139.8 s wall here (one Lean job), in line with the gaps row's 145 s wall and 140 s kernel. Row accepted.
    - `winding-class-pullback` already has `homeoWinding_prodTorusHomeo_castAdd` for `ContinuousMap.fst`; the file's `homeoWinding_ellipticSquare_castAdd` is the composite with `pointProdHomeomorph` and `pointMap prod.fst`, a different map, so no duplicate.
    - Module path `HodgeLadder/Tests/EllipticSquareCohomology.lean` differs from the brief's `HodgeLadder/Elliptic/Square/Cohomology.lean`; the ledger records the real module, the handoff says why. Accepted.

## Required changes

1. `docs/conventions.md`, row "Cohomology of E × E in degrees one and two": replace its third cell with:

   `the index order and the sign of Ψ(bᵢ ∪ bⱼ) are load-bearing for every statement transported through Ψ (coefficients against H^*(aᵢ ⌣ aⱼ), pairings with torus cycles, orientations); the explicit Weil classes of weil-elliptic-square-nonzero are sheaf classes and their membership in weilSpace passes through no Ψ: it depends on ellipticWeilEndo = [i] × [i]³ (row "Abelian surface E × E and the Weil endomorphism") and on neither the sign of Ψ(bᵢ ∪ bⱼ), the index order, nor the sign of C7's matrix (rot⁻¹ on both factors keeps both memberships); the basis of H¹, the span of H², finrank ℂ H_dR^1 = 4 and the deRhamCup span depend on none of these`

   and append to its last cell: `; red team 2026-11-28 (docs/sketches/elliptic-square-cohomology.redteam.md): the two Ψ signs on E and E × E are one instance of cup_singular_comparison' at p = q = 1; w₁ = b₀ ∪ b₂ + b₁ ∪ b₃ ∈ weilSpace ellipticSquare ellipticWeilEndo 1 in scratch`

2. `docs/conventions.md`, row "Abelian surface E × E and the Weil endomorphism", third cell: after `none for (f^*)² = −1 on H¹ or for rank 2 of weil-elliptic-square-nonzero (both hold for either choice)` insert `; the explicit elements of weil-elliptic-square-nonzero hold for [i] × [i]⁻¹ only (for prod.map ellipticI ellipticI, pr₁^*x₁ ∪ pr₂^*x₁ + pr₁^*x₂ ∪ pr₂^*x₂ lies in the +1 eigenspace and the Weil classes are pr₁^*x₁ ∪ pr₂^*x₁ − pr₁^*x₂ ∪ pr₂^*x₂ and pr₁^*x₁ ∪ pr₂^*x₂ + pr₁^*x₂ ∪ pr₂^*x₁)`.

3. `docs/roadmap.md`, row `elliptic-square-cohomology`: replace the dependency cell with `` `elliptic-curve-cohomology`, `elliptic-square-witness`, `pullback-functorial`, `torus-singular-cohomology`, `winding-class-pullback`, `complex-points-prod`, `pullback-singular-naturality`, `cup-graded-commutative`, `de-rham-cup`, `de-rham-rational-base-change`, `de-rham-rational-span` `` and end the last cell with `` ; `docs/sketches/elliptic-square-cohomology.redteam.md` ``.

4. `ledger/ladder.json`, rung `elliptic-square-cohomology`, `note`: replace `span_deRhamCup_ellipticSquare : span ℂ (image2 (deRhamCup · · 2) univ univ) = ⊤ on H_dR^1(ellipticSquare)` with `span_deRhamCup_ellipticSquare : span ℂ (image2 (fun x y => deRhamCup x y 2 _) univ univ) = ⊤ in H_dR^2(ellipticSquare), x, y over H_dR^1(ellipticSquare)`, and append ` Red team 2026-11-28: docs/sketches/elliptic-square-cohomology.redteam.md, pass with changes; consumer types elaborated at ellipticSquare (F1 needs only hW, F2 only hsq, closed in scratch).`

5. `ledger/ladder.json`, rung `weil-elliptic-square-nonzero`, `note`: append ` Red team elliptic-square-cohomology (2026-11-28, findings 8 and 10): hsq for ellipticWeilEndo at d = 1, the rank half through finrank_weilSpace_of_sq, and the membership of the first element compiled in scratch with standard axioms, the second through a generic lemma over free classes (text in O1 there); state membership through a lemma over free classes a₀, …, a₃ (direct rw on the concrete pullbackCoh patterns hits the heartbeat limit). The elements depend on ellipticWeilEndo = [i] × [i]³; their independence is ellipticSquareH2Basis on disjoint index pairs.`

## Optional changes

- O1. Scratch text for F2 (elaborated against both branch builds; namespaces opened: `CategoryTheory Limits AlgebraicGeometry ComplexPoint HodgeLadder.Cup HodgeLadder.Tests HodgeLadder.Pullback`):

  ```lean
  theorem rt_neg_pullback (a : H^1(ellipticCurve; ℚ)) : pullbackCoh ellipticNeg 1 a = -a := by
    rw [← ellipticI_comp_self, pullbackCoh_comp, pullbackCoh_ellipticI_sq]

  theorem rt_fst (a : H^1(ellipticCurve; ℚ)) :
      pullbackCoh (prod.map ellipticNeg ellipticNeg : ellipticSquare ⟶ ellipticSquare) 1
        (pullbackCoh prod.fst 1 a) = -pullbackCoh prod.fst 1 a := by
    rw [← pullbackCoh_comp, prod.map_fst, pullbackCoh_comp, rt_neg_pullback,
      ← pullbackCohLinear_apply, map_neg]; rfl
  -- rt_snd: the same with prod.snd and prod.map_snd

  theorem rt_hsq (x : H^1(ellipticSquare; ℚ)) :
      pullbackCoh ellipticWeilEndo 1 (pullbackCoh ellipticWeilEndo 1 x) = -((1 : ℕ) : ℚ) • x := by
    rw [← pullbackCoh_comp, ellipticWeilEndo_comp_self, Nat.cast_one, neg_one_smul]
    have h : pullbackCohLinear (prod.map ellipticNeg ellipticNeg : ellipticSquare ⟶ ellipticSquare) 1
        = -LinearMap.id := by
      refine ellipticSquareH1Basis.ext fun k => ?_
      rw [coe_ellipticSquareH1Basis, pullbackCohLinear_apply, LinearMap.neg_apply,
        LinearMap.id_apply]
      fin_cases k
      · exact rt_fst _
      · exact rt_fst _
      · exact rt_snd _
      · exact rt_snd _
    exact congrArg (· x) h

  theorem rt_gen_w1 {Z : Over (Spec ↧ℂ)} (φ : Z ⟶ Z) (a0 a1 a2 a3 : H^1(Z; ℚ))
      (h0 : pullbackCoh φ 1 a0 = -a1) (h1 : pullbackCoh φ 1 a1 = a0)
      (h2 : pullbackCoh φ 1 a2 = a3) (h3 : pullbackCoh φ 1 a3 = -a2) :
      cup a0 a2 2 rfl + cup a1 a3 2 rfl ∈ HodgeLadder.Weil.weilSpace Z φ 1 := by
    rw [HodgeLadder.Weil.mem_weilSpace_iff, pullbackCoh_add, pullbackCoh_cup, pullbackCoh_cup,
      h0, h1, h2, h3, rt_neg_cup, rt_cup_neg, neg_one_smul, neg_add_rev]
  ```

  with `rt_neg_cup`, `rt_cup_neg` the `map_neg` of `AddMonoidHom.mk'` over `add_cup`, `cup_add`, and `rt_f_b0 … rt_f_b3` (`f^* b₀ = −b₁`, `f^* b₁ = b₀`, `f^* b₂ = b₃`, `f^* b₃ = −b₂`) by `← pullbackCoh_comp, ellipticWeilEndo_fst` (resp. `_snd`), `pullbackCoh_comp` and C7's two matrix lemmas. Then `rt_gen_w1 _ _ _ _ _ rt_f_b0 rt_f_b1 rt_f_b2 rt_f_b3` is `w₁ ∈ weilSpace ellipticSquare ellipticWeilEndo 1`.
- O2. A sign test beside `ellipticSquareH1_fst_ne_snd`: `Ψ(b₀ ∪ b₁) ≠ homeoCup H ⟨(0, 1), _⟩`, from `rationalCohomology_ellipticSquareH2` and `(linearIndependent_cupWinding_of_homeomorph H).ne_zero`; it fails under the opposite sign.
- O3. The shortcut instance of the C7 gaps row (`local instance (priority := high)` for `Module ℚ (H^n(ellipticSquare; ℚ))`) cut C7's kernel time from 181 s to 108 s in scratch; untested here.
