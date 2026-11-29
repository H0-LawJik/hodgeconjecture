# Red team: `elliptic-square-h2-rank`

Date: 2026-11-28. Candidate: commit `48a77e9` on `track/elliptic-square-h2-rank`, stacked on `7a48f47` (`elliptic-square-cohomology`, red team `docs/sketches/elliptic-square-cohomology.redteam.md`). File `HodgeLadder/Tests/EllipticSquareH2Rank.lean` (module `HodgeLadder.Tests.EllipticSquareH2Rank`, 4 declarations named in the ledger), root-imported; ledger entry set `checked` with `depends_on` extended, roadmap row rewritten, handoff added. The rung was posted `open` from optional change O4 of `docs/sketches/weil-surface-rank.redteam.md`; no issue exists yet. Pin upstream `2ead713`, Lean and Mathlib `v4.35.0-rc4`, identical on branch and `main`.

Read: `python3 tools/next.py elliptic-square-h2-rank`, `weil-elliptic-square-nonzero`; the file in full; the ledger diff of `48a77e9`; `HodgeLadder/Torus/Singular/Pullback.lean` (`homeoCup`, `linearIndependent_cupWinding_of_homeomorph`, `finrank_cohomology_two_of_homeomorph`); `HodgeLadder/Weil/Surface/Rank.lean` (`finrank_weilSpace_of_sq`).

Scratch: `scratch-rt-esq/Consumers.lean` and `Hsq.lean` (shared with the red team of `elliptic-square-cohomology`), run with `lake env lean` against the `.olean` of this branch; deleted after the pass.

**Verdict: pass with changes.** `finrank_deRham_two_ellipticSquare : Module.finrank ℂ H_dR^2(ellipticSquare) = 6` is the ledger title verbatim and is the `hrank2` argument of `finrank_weilSpace_of_sq` at `ellipticSquare` (scratch). The six cups are proved linearly independent as the `Ψ⁻¹`-image of the negated torus family, an honest independence statement, separate from the dimension count. No sign enters any conclusion. The changes are ledger and roadmap records: one missing dependency edge, the red-team pointer, the kernel time.

## Findings

1. **Fidelity.** Literature: `b₂(E × E) = b₂(E)b₀(E) + b₁(E)b₁(E) + b₀(E)b₂(E) = 1 + 4 + 1 = 6` by Künneth ([Hatcher2002] §3.B, locator unverified), equivalently `H² = ∧²H¹` of rank `4.choose 2` for a complex torus ([Mumford1970] §1, locator unverified).

   | Field | Literature / ledger title | Lean | Match |
   |---|---|---|---|
   | variety | E × E | `ellipticSquare` (rung `elliptic-square-witness`) | yes |
   | space | H²_dR, over ℂ | upstream `H_dR^2(ellipticSquare)`, `Module.finrank ℂ` | yes |
   | value | 6 | `6` (`finrank_ellipticSquareH2` closes `4.choose 2 = 6` by `rfl`) | yes |
   | rational form | b₂ = 6 | `finrank_ellipticSquareH2 : finrank ℚ H^2(ellipticSquare; ℚ) = 6` | yes |
   | basis | the six products of an H¹ basis | `ellipticSquareH2Basis`, indexed by `{p : Fin 4 × Fin 4 // p.1 < p.2}`, `Module.Basis.mk linearIndependent_ellipticSquareH2 span_ellipticSquareH2.ge` | yes |

2. **Hypotheses.** None; closed statements about fixed objects. Satisfiable trivially.

3. **Genuine independence (attack 4).** `linearIndependent_ellipticSquareH2` maps `Torus.linearIndependent_cupWinding_of_homeomorph ellipticSquareTorusHomeo` (independence of `homeoCup H p = H^*(aᵢ ⌣ aⱼ)`, itself the transport of `linearIndependent_coordCup 4`, the lower bound of `torus-singular-cohomology` by `torusEval` on coordinate tori) through the injective `(ellipticSquarePsi 2).symm`, negates (`LinearIndependent.neg`), and identifies the result with `ellipticSquareH2` through `rationalCohomology_ellipticSquareH2`. The family is the one `span_ellipticSquareH2` uses, so `ellipticSquareH2Basis` is a basis of the six named cups. `finrank_ellipticSquareH2` comes from `finrank_cohomology_two_of_homeomorph`, an equality (`finrank_cohomology_two_torus`), and does not read the independence lemma; the two agree (`Module.finrank_eq_card_basis ellipticSquareH2Basis` would give `6` as well). A dimension bound alone appears nowhere.

4. **Trivial truth.** Tried: the only computation is `Nat.choose 4 2 = 6` by `rfl`. `finrank` of an infinite-dimensional space is 0 in Mathlib; here the value 6 is positive, so the space is finite-dimensional and the trap does not apply. No definition unfolds to `True`, no `ℕ∞`, no empty index type (the subtype has six elements).

5. **Interface axioms.** Not an interface rung.

6. **Checker.** `python3 tools/check.py --no-build` on this branch: `ACCEPTED: all checks passed`, no sorry, no placeholder warning; the four ledger declarations print `[Classical.choice, Quot.sound, propext]` and are the declarations of those names in the file.

7. **Signs and normalizations.** The one sign in the proof is `Ψ(bᵢ ∪ bⱼ) = −H^*(aᵢ ⌣ aⱼ)` (row "Cohomology of E × E in degrees one and two"), used through `LinearIndependent.neg`; independence and rank are invariant under it and under any nonzero rational scalars. `finrank_deRham_eq_finrank_rat` (row "Base change ℂ ⊗_ℚ M") is a rank identity. The result's truth depends on no convention; no row needed. The conventions row of `elliptic-square-cohomology` can name this rung among the sign-insensitive facts (O1).

8. **Equality first (decision 0004).** Identity of natural numbers, exact; the basis is an equality-level statement (independence plus `span = ⊤`).

8b. **Non-vacuity.** This rung is the non-vacuity test for the two `H²` span statements of `elliptic-square-cohomology` (`span_ellipticSquareH2`, `span_deRhamCup_ellipticSquare`): both would hold for a degenerate reason if `H²` were zero. Downstream, scratch `rt_f2_rank` (red team of `elliptic-square-cohomology`, finding 10) feeds `finrank_deRham_two_ellipticSquare` to `finrank_weilSpace_of_sq` and obtains `finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2` with standard axioms.

9. **Pin drift.** None.

10. **Ledger, roadmap, timing.**
    - Direct calls: `Torus.linearIndependent_cupWinding_of_homeomorph` and `Torus.finrank_cohomology_two_of_homeomorph` are declarations of `winding-class-pullback`, absent from `depends_on`; `torus-singular-cohomology` is listed and is upstream of it. `finrank_deRham_eq_finrank_rat` is `de-rham-rational-base-change`, listed. Add `winding-class-pullback` (change 1).
    - The roadmap row drops the source pointer of the open row (`docs/sketches/weil-surface-rank.redteam.md` (O4)) and names no red team (change 2).
    - Timing: `lake env lean HodgeLadder/Tests/EllipticSquareH2Rank.lean` took 43.3 s wall here, matching the handoff's "about 45 s"; the ledger note omits it (change 1). Below the threshold of the gaps rows (100 s and up); no row needed.
    - Module path `HodgeLadder/Tests/EllipticSquareH2Rank.lean` differs from the brief's `HodgeLadder/Elliptic/Square/H2/Rank.lean`; the ledger records the real module. Accepted.
    - The file repeats the `local instance` for `ParacompactSpace` on opens of `(E × E)(ℂ)`; a Prop, so no diamond.

## Required changes

1. `ledger/ladder.json`, rung `elliptic-square-h2-rank`: keep these fields exactly, changing `depends_on` and the end of `note`:

   ```json
   "id": "elliptic-square-h2-rank",
   "title": "Module.finrank ℂ H_dR^2(Tests.ellipticSquare) = 6, the rank-6 hypothesis of weil-surface-rank (finrank_weilSpace_of_sq) on E × E",
   "status": "checked",
   "kind": "foundation",
   "module": "HodgeLadder.Tests.EllipticSquareH2Rank",
   "declarations": [
     "HodgeLadder.Tests.linearIndependent_ellipticSquareH2",
     "HodgeLadder.Tests.finrank_ellipticSquareH2",
     "HodgeLadder.Tests.ellipticSquareH2Basis",
     "HodgeLadder.Tests.finrank_deRham_two_ellipticSquare"
   ],
   "depends_on": [
     "elliptic-square-cohomology",
     "torus-singular-cohomology",
     "winding-class-pullback",
     "de-rham-rational-base-change"
   ],
   "contributors": [
     "claude-code"
   ],
   ```

   and append to `note`: ` Module about 45 s to elaborate (43 s wall, red team). Red team 2026-11-28: docs/sketches/elliptic-square-h2-rank.redteam.md, pass with changes; independence is the Ψ⁻¹-image of the torus family, separate from the rank count.`

2. `docs/roadmap.md`, row `elliptic-square-h2-rank`: dependency cell `` `elliptic-square-cohomology`, `torus-singular-cohomology`, `winding-class-pullback`, `de-rham-rational-base-change` ``; end the last cell with `` ; `docs/sketches/weil-surface-rank.redteam.md` (O4); `docs/sketches/elliptic-square-h2-rank.redteam.md` ``.

## Optional changes

- O1. `docs/conventions.md`, row "Cohomology of E × E in degrees one and two", third cell: add `finrank ℚ H²(E × E; ℚ) = 6, finrank ℂ H_dR^2 = 6 and the basis ellipticSquareH2Basis (rung elliptic-square-h2-rank)` to the list of facts that depend on none of the conventions.
- O2. The issue for this rung was to be posted from the open entry; since the rung lands `checked` in the same stack, post no issue, or post it closed with a pointer to the pull request.
