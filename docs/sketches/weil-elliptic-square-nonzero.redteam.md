# Red team: `weil-elliptic-square-nonzero`

Date: 2026-11-28. Candidate: commit `c13a1b0` on `track/weil-elliptic-square-nonzero` (issue #384, node F2 of `docs/notes/2026-11-27-t1-plan.md`, kind `test`), one commit on `main` `19bfda1`. File `HodgeLadder/Tests/WeilEllipticSquareNonzero.lean` (module `HodgeLadder.Tests.WeilEllipticSquareNonzero`, 35 declarations named in the ledger), root-imported; ledger set `checked` with four added `depends_on` edges, roadmap row, conventions row "Cohomology of E × E in degrees one and two" extended, two `docs/gaps.md` rows, handoff. Pin: upstream `2ead713`, Lean and Mathlib `v4.35.0-rc4`, identical on branch and `main` (`git diff 19bfda1 c13a1b0 -- lakefile.toml lake-manifest.json lean-toolchain` is empty).

Read: `python3 tools/next.py weil-elliptic-square-nonzero` and `weil-elliptic-square`; the file in full; the full diff of `c13a1b0`; plan nodes F1, F2 and §3 (lines 50 to 54); `HodgeLadder/Weil/Space.lean`; `ellipticWeilEndo` and its lemmas (`HodgeLadder/Tests/EllipticSquareWitness.lean`); `ellipticSquareH1`, `ellipticSquareH2` (`EllipticSquareCohomology.lean`); `linearIndependent_ellipticSquareH2`, `ellipticSquareH2Basis` (`EllipticSquareH2Rank.lean`); `pullbackCoh_ellipticI_windingOne`, `_windingTwo`, `_sq` (`EllipticCurveCohomology.lean`); `pullbackCoh_cup`, `pullbackCoh_add` (`Cup/PullbackVariety.lean`); `pullbackCoh_comp`, `pullbackCohLinear` (`Pullback/Functorial.lean`); conventions rows "Weil space", "Abelian surface E × E and the Weil endomorphism", "Cohomology of E × E in degrees one and two", "Cohomology of E and the action of [i]"; `docs/sketches/elliptic-square-cohomology.redteam.md`, `elliptic-square-h2-rank.redteam.md`; `docs/references.md` rows `vanGeemen1994`, `Weil1977`.

Scratch: `scratch-rt-wesn-9c41/Probe.lean` against this branch's `.olean` (`lake build --no-build` reports all targets up to date), 89 s wall, standard axioms; and one serial profile of the candidate file (`lake env lean -DElab.async=false -Dprofiler=true -Dprofiler.threshold=1000`). Deleted after the pass.

**Verdict: pass with changes.** `weil_elliptic_square_nonzero` states the ledger title and more: rank 2, both memberships, independence and span, with a basis. The eigenvalue computation checks by hand and in Lean, the classes are the literature's Weil classes on E × E for f = [i] × [i]⁻¹ (they are, up to sign, the Künneth (1,1)-parts of the graph classes of `[i]` and of the identity, so they are algebraic; finding 3), the independence uses the independent family behind `ellipticSquareH2Basis` correctly, and no Ψ sign enters any conclusion. The changes are records: the consumer F1 should name this rung as its W ≠ 0 guard, two missing ledger edges, a sentence on the algebraicity of w₁, w₂ for F1's divisor fallback, and a red-team pointer in the ledger note and in one conventions row.

## Findings

1. **Fidelity (attack 1).** Literature: for an abelian surface A with K = ℚ(√−d) acting with signature (1, 1), the Weil classes are W_K = ∧²_K H¹(A; ℚ), a ℚ-space of rank 2 whose complexification is ∧²V_σ ⊕ ∧²V_σ̄ ([vanGeemen1994] §5, locator unverified; [Weil1977]). Here K = ℚ(i), d = 1, the action is f^* for f = [i] × [i]³ = [i] × [i]⁻¹.

   | Field | Literature / ledger title | Lean | Match |
   |---|---|---|---|
   | surface | E × E, E : y² = x³ − x (CM by ℤ[i]) | `ellipticSquare = ellipticCurve ⨯ ellipticCurve`; `ellipticCurve` is y²z = x³ − xz² | yes |
   | K-action | i acting by (i, ī) on H^{1,0}, signature (1, 1) | `ellipticWeilEndo = prod.map ellipticI (ellipticI ≫ ellipticI ≫ ellipticI)` (row "Abelian surface E × E and the Weil endomorphism": [i]^*(dx/y) = i · dx/y, so the factors act on H^{1,0} by i and −i) | yes |
   | space | W_K ⊂ H²(A; ℚ) | `weilSpace ellipticSquare ellipticWeilEndo 1 = ker (f^* + 1)`, the −1-eigenspace of `pullbackCoh f 2` | yes, see below |
   | rank | 2 | `finrank_weilSpace_ellipticSquare : … = 2` | yes |
   | elements | the title's w₁ = pr₁^*x₁ ∪ pr₂^*x₁ + pr₁^*x₂ ∪ pr₂^*x₂, w₂ = pr₁^*x₁ ∪ pr₂^*x₂ − pr₁^*x₂ ∪ pr₂^*x₁ | `ellipticWeilClassOne`, `ellipticWeilClassTwo`, spelled with `pullbackCoh prod.fst`, `pullbackCoh prod.snd`, `ellipticWindingOne/Two`, `cup … 2 rfl` | yes, verbatim |
   | conclusion | rank 2 with these elements | `weil_elliptic_square_nonzero`: rank 2 ∧ w₁ ∈ ∧ w₂ ∈ ∧ independent ∧ span = the space; `ellipticWeilBasis` | yes, stronger than the title |

   Identification of the −1-eigenspace with W_K at this instance: on H¹ ⊗ ℂ, f^* has eigenvalues i, −i on each factor, so H¹ ⊗ ℂ = V_i ⊕ V_{−i}, each of rank 2. On ∧², the four products V_i ∧ V_{−i} have eigenvalue i · (−i) = 1 and ∧²V_i, ∧²V_{−i} have eigenvalue −1. So the −1-eigenspace is ∧²V_i ⊕ ∧²V_{−i}, the complexification of W_K, of rank 2, and the +1-eigenspace has rank 4; both ranks are checked (`finrank_weilSpace_ellipticSquare_both`). With signature (1, 1), V_i = ⟨pr₁^*ω, pr₂^*ω̄⟩ and ∧²V_i = ⟨pr₁^*ω ∧ pr₂^*ω̄⟩ has type (1, 1), so W_K consists of Hodge classes, which F1 needs.

2. **Eigenvalue computation by hand (attack 2).** From `pullbackCoh_ellipticI_windingOne` and `_windingTwo`: [i]^* x₁ = −x₂, [i]^* x₂ = x₁, so ([i]^*)² = −1 and ([i]³)^* = −[i]^*: x₁ ↦ x₂, x₂ ↦ −x₁. With `pullbackCoh_comp` ((g ≫ h)^* = g^* ∘ h^*) and `ellipticWeilEndo_fst`, `_snd` (f ≫ prᵢ = prᵢ ≫ fᵢ), f^* prᵢ^* = prᵢ^* fᵢ^*, so

   | b | f^* b |
   |---|---|
   | b₀ = pr₁^*x₁ | pr₁^*(−x₂) = −b₁ |
   | b₁ = pr₁^*x₂ | pr₁^*x₁ = b₀ |
   | b₂ = pr₂^*x₁ | pr₂^*x₂ = b₃ |
   | b₃ = pr₂^*x₂ | pr₂^*(−x₁) = −b₂ |

   matching `pullbackCoh_ellipticWeilEndo_b0` to `_b3`. The `_b2`, `_b3` proofs rewrite three `[i]^*` applications in the order innermost first, x₁ ↦ −x₂ ↦ −x₁ ↦ x₂ and x₂ ↦ x₁ ↦ −x₂ ↦ −x₁, which agrees. By multiplicativity (`pullbackCoh_cup`, no sign):

   * f^* w₁ = f^*b₀ ∪ f^*b₂ + f^*b₁ ∪ f^*b₃ = (−b₁) ∪ b₃ + b₀ ∪ (−b₂) = −w₁;
   * f^* w₂ = f^*b₀ ∪ f^*b₃ − f^*b₁ ∪ f^*b₂ = (−b₁) ∪ (−b₂) − b₀ ∪ b₃ = −w₂.

   `weilSpace X f d` is `ker (pullbackCohLinear f 2 + d • id)` (`HodgeLadder/Weil/Space.lean`), and `mem_weilSpace_iff` reads `f^* w = −d • w`; at d = 1 this is f^* w = −w (`mem_weilSpace_one_iff`). So w₁, w₂ ∈ `weilSpace ellipticSquare ellipticWeilEndo 1`, the −d convention of row "Weil space".

   Reconciliation with `docs/sketches/elliptic-square-cohomology.redteam.md`, which placed w₁ in the +1-eigenspace of [i] × [i]: for g = `prod.map ellipticI ellipticI`, g^* b₂ = −b₃ and g^* b₃ = b₂, so g^* w₁ = (−b₁) ∪ (−b₃) + b₀ ∪ b₂ = w₁. Replacing the second factor's [i] by [i]³ negates its action on H¹, and every class in H¹(E) ⊗ H¹(E) is bilinear in the two factors, so the sign of each mixed class flips. The two findings agree. Checked in scratch: `ellipticWeilClassOne ∈ weilSpace ellipticSquare (prod.map ellipticI ellipticI) (-1)` (theorem `rt_w1_plus_ii`, from the analogue of `weilClassOne_mem` over free classes). For [i] × [i], the −1-eigenspace is ⟨b₀ ∪ b₂ − b₁ ∪ b₃, b₀ ∪ b₃ + b₁ ∪ b₂⟩, as row "Abelian surface E × E and the Weil endomorphism" records; there the signature is (2, 0) and that space complexifies to H^{2,0} ⊕ H^{0,2}.

   Robustness: replacing C7's matrix by its inverse (x₁ ↦ x₂, x₂ ↦ −x₁ for [i]^*) negates both factors' actions, so H² is unchanged and both memberships survive, as the conventions row claims (checked by hand: f^* w₁ = b₁ ∪ (−b₃) + (−b₀) ∪ b₂ = −w₁, f^* w₂ = b₁ ∪ b₂ − (−b₀) ∪ (−b₃) = −w₂).

3. **The classes are algebraic: graph classes (attack 1, for F1).** Write [Γ_α] for the class of the graph of α ∈ End(E) and M(α) for its H¹ ⊗ H¹ Künneth part. Intersecting with {p} × E and E × {q} gives [Γ_α] = deg(α) [pt × E] + [E × pt] + M(α), and Γ_α = (α × 1)⁻¹(Δ), so M(α) = (α × 1)^* M(1). Two facts fix the lines without fixing signs:
   * Δ is preserved by the swap σ, and σ^* preserves the Künneth type, so M(1) is σ^*-fixed. With σ^* b₀ = b₂, σ^* b₁ = b₃ and graded commutativity in degree (1, 1), σ^* sends b₀ ∪ b₂ ↦ −b₀ ∪ b₂, b₁ ∪ b₃ ↦ −b₁ ∪ b₃, b₀ ∪ b₃ ↦ −b₁ ∪ b₂, b₁ ∪ b₂ ↦ −b₀ ∪ b₃, so its fixed mixed classes are exactly the line ⟨w₂⟩. Hence M(1) = ε w₂ with ε ∈ ℚ, and ε ≠ 0 because Δ · Δ = 0 while ([pt × E] + [E × pt])² = 2, so M(1)² = −2. The sign of ε depends on the orientation of E and the cycle-class normalization, neither pinned for E at the pin (ε = ±1 if ∫ x₁ ∪ x₂ = ±1).
   * M([i]) = ([i] × 1)^* (ε w₂) = −ε w₁, since ([i] × 1)^* w₂ = (−b₁) ∪ b₃ − b₀ ∪ b₂ = −w₁. Checked in scratch: ([i] × 1)^* w₁ = w₂ (`rt_K_concrete`), so W is the K-line ℚ(i) · w₂ with i acting by ([i] × 1)^*.

   For α ∈ {1, −1, [i], [i]³}, deg α = 1. Hence w₂ = ε⁻¹([Δ] − [pt × E] − [E × pt]) = (2ε)⁻¹([Δ] − [Γ_{[−1]}]) and w₁ = −ε⁻¹([Γ_{[i]}] − [pt × E] − [E × pt]) = −(2ε)⁻¹([Γ_{[i]}] − [Γ_{[i]³}]). Consistency: f⁻¹(Γ_{[i]}) = Γ_{[i]³} and f⁻¹(Δ) = Γ_{[−1]}, so f^* swaps each pair and the differences lie in the −1-eigenspace. Both w₁ and w₂ are ℚ-combinations of classes of curves, as plan §3 line 50 says ("spanned by classes of graphs of 1 and [i]", there unverified). This computation is literature-level (Künneth and the diagonal class, [Hatcher2002] §3.B, locator unverified), not checkable at the pin: no rung computes the cycle class of a curve on E × E in the basis b. For F1 it means the instance is decomposable, so the divisor fallback of plan §3 line 54 has explicit targets. Span statements are insensitive to ε, so F1 does not depend on the unpinned sign.

4. **Independence (attack 3).** `ellipticWeilClassOne_eq` and `ellipticWeilClassTwo_eq` identify w₁ = `ellipticSquareH2 ⟨(0, 2), _⟩ + ellipticSquareH2 ⟨(1, 3), _⟩` and w₂ = `ellipticSquareH2 ⟨(0, 3), _⟩ − ellipticSquareH2 ⟨(1, 2), _⟩` by `rfl`. `ellipticSquareH2` is the `abbrev` cup family on `ellipticSquareH1 = ![b₀, b₁, b₂, b₃]`, and `ellipticSquareH2Basis` is `Module.Basis.mk linearIndependent_ellipticSquareH2 _`, so the family used is exactly the basis family. `linearIndependent_add_sub` needs i ≠ j, k ≠ l, i ≠ k, i ≠ l, j ≠ k: reading coefficient i of s(vᵢ + vⱼ) + t(v_k − v_l) gives s and coefficient k gives t. j ≠ l is not needed (with j = l the two coefficients still read s and t), and the five `decide` goals hold for (0,2), (1,3), (0,3), (1,2). Sign: `linearIndependent_ellipticSquareH2` comes from the negated torus family through Ψ⁻¹, and independence is insensitive to that sign. Span by rank (`Submodule.eq_of_le_of_finrank_eq`, with `finrank_span_eq_card`) is sound.

5. **Trivial truth.** Tried:
   * `weilSpace = ⊤`, e.g. if `pullbackCoh f 2` were −id. This fails because rank 6 ≠ 2; in scratch, `weilSpace ellipticSquare ellipticWeilEndo 1 ≠ ⊤` by `finrank_top` and `finrank_ellipticSquareH2` (four lines).
   * `weilSpace = ⊥`, e.g. if `pullbackCoh f` were 0 (then ker (0 + id) = ⊥). Excluded by `weilSpace_ellipticSquare_ne_bot`.
   * The infinite-dimensional `finrank = 0` trap does not apply: 2 > 0, and `H²` has an explicit finite basis.
   * Membership via an unused hypothesis: the generic `weilClassOne_mem` uses all four of h0 to h3 (each is a `rw` step).

   No definition unfolds to `True`, no `ℕ∞` coercion, no empty index type. Membership with w ≠ 0 also certifies that `pullbackCoh ellipticWeilEndo 2` acts nontrivially.

6. **Interface axioms.** Not an interface rung (decision 0003).

7. **Checker and declarations (attack 5).** `python3 tools/check.py --no-build` exits 0 (build log free of placeholder warnings, no sorry, no import clash, ledger well-formed; 2611 accepted lines). All 35 ledger declarations exist in the module with axioms `[Classical.choice, Quot.sound, propext]`. Each one is the declaration the ledger note means: `weil_elliptic_square_nonzero` is the five-way conjunction; `ellipticWeilBasis` is `basisOfLinearIndependentOfCardEqFinrank` on the two subtype elements, with `coe_ellipticWeilBasis` giving `![w₁, w₂]`.

8. **Kernel time (attack 5).** Serial profile, 2026-11-28, this pass (`-DElab.async=false -Dprofiler=true -Dprofiler.threshold=1000`): 321 s of type checking in total, 6 min 16 s wall, peak resident memory 5.7 GB. The largest items are 51.3 s (the position of `pullbackCoh_ellipticWeilEndo_sq`), 20.3 s and 20.0 s (the two concrete memberships), three items of about 17 s (`ellipticWeilBasis` and `coe_ellipticWeilBasis`) and 12.6 s (`eq_zero_of_mem_weilSpace_one_neg_one`). The ledger and `docs/gaps.md` give about 306 s with 47.6 s, 18 s and 12.8 s for the same items, so 321 s against 306 s in total; the 15 s difference is within run-to-run variance on a shared machine. The records stand. The cost sits in declarations whose types mention `pullbackCohLinear` or the subtype of `weilSpace` (upstream's `Module ℚ` on `H^n(X; ℚ)`, the existing Known-weaknesses row). The module is a leaf: F1 imports the `.olean` and pays nothing. For the open shortcut decision: the heaviest single item, `pullbackCoh_ellipticWeilEndo_sq` (the `Basis.ext` proof of ([−1] × [−1])^* = −id on H¹), is a generic fact. The candidate's span-induction variant took 53 s against 47.6 s for `Basis.ext`, so changing the proof shape moved the cost by about 5 s; the cost tracks the unfolding of `pullbackCohLinear` at `ellipticSquare`. A generic lemma over a free basis would leave that unfolding in the concrete instance. No shortcut is required for this rung.

9. **General lemmas kept local (attack 4).** The `docs/gaps.md` row in "Linear algebra: eigenspaces" lists the nine general declarations at layer 53, which matches `python3 tools/pinwalk.py`, ordered after the layer-50 row. No clash: no `pullbackCoh_neg`, `pullbackCoh_sub`, `neg_cup`, `cup_neg`, `mem_weilSpace_one_iff` or `linearIndependent_add_sub` exists in `HodgeLadder/`, `port/`, upstream or Mathlib at the pin, and the primes guard against a later unprimed `HodgeLadder.Cup.neg_cup`. Two notes for the row, neither blocking:
   * `pullbackCoh_neg'` and `pullbackCoh_sub'` are `map_neg`, `map_sub` of the existing `pullbackCohLinear g n` (the proof rebuilds the same `AddMonoidHom.mk'`).
   * `eq_zero_of_mem_weilSpace_one_neg_one` is the case T = `pullbackCohLinear f 2`, s = 1 of the ladder's own `HodgeLadder.disjoint_ker_sub_smul_ker_add_smul` (`HodgeLadder/General/EigenProducts.lean`), up to rewriting `ker (T + (−1) • id)` as `ker (T − 1 • id)`.

   The general lemmas live in a `Tests` module in namespace `HodgeLadder.Tests`. If F1 or a later rung needs `mem_weilSpace_one_iff` or the cup negation lemmas, move them to a new leaf module under `HodgeLadder/Weil/` or `HodgeLadder/Cup/` (no checked hub edited). `finiteDimensional_ellipticSquareH2` is the tree's first global `FiniteDimensional` instance. It is a `Prop` instance on a ladder object, so it changes no upstream statement's elaboration.

10. **Conventions (attack 6).**

    | Convention | Used where | Register row | Truth depends on it? |
    |---|---|---|---|
    | eigenvalue −d of `weilSpace` (d = 1: f^* w = −w) | both memberships, the rank 2 against 4 | "Weil space" | yes: with +d the space is the rank-4 +1-eigenspace, which contains neither w₁ nor w₂ (`ellipticWeilClassOne_not_mem_neg`, `ellipticWeilClassTwo_not_mem_neg`) |
    | f = [i] × [i]³, not [i] × [i] | both memberships | "Abelian surface E × E and the Weil endomorphism" | yes for the explicit elements (finding 2, scratch `rt_w1_plus_ii`); no for rank 2 (both choices give (f^*)² = −1) |
    | C7's matrix [i]^* x₁ = −x₂, [i]^* x₂ = x₁ | `_b0` to `_b3` | "Cohomology of E and the action of [i]" | no: the inverse matrix keeps both memberships (finding 2) |
    | contravariance (g ≫ h)^* = g^* ∘ h^* | `_b0` to `_b3`, `pullbackCoh_ellipticWeilEndo_sq` | "Pullback of cohomology" | yes in general; here every composite is checked by `pullbackCoh_comp` |
    | multiplicativity f^*(a ∪ b) = f^*a ∪ f^*b, no sign | memberships | "Cohomology of E × E", `pullbackCoh_cup` | yes; it holds with sign + |
    | cup order, graded commutativity | not used in Lean (each cup keeps its factor order); finding 3 uses b ∪ a = −a ∪ b in degree (1, 1) | "Cohomology of E × E" (`cup-graded-commutative`) | no for the rung; for finding 3 it fixes the line of M(1) |
    | Ψ(bᵢ ∪ bⱼ) = −H^*(aᵢ ⌣ aⱼ) | only inside `linearIndependent_ellipticSquareH2` | "Cohomology of E × E" | no (independence) |
    | index order b₀ … b₃ | `ellipticWeilClassOne_eq` (`rfl`) | "Cohomology of E × E" | no: w₁, w₂ are defined by their pullback terms |
    | d : ℕ cast `((1 : ℕ) : ℚ)` in `finrank_weilSpace_of_sq` | rank | "Weil space" (cast by `rfl`) | no; `Nat.cast_one` rewrites it |
    | ε in M(1) = ε w₂ (graph classes) | not in Lean; finding 3, for F1 | none; required change 4 adds a clause | no for span statements; yes for any equality of [Δ] with a combination of the b's |

    No cited result enters with a convention mismatch: `finrank_weilSpace_of_sq` is stated against `weilSpace` at `(d : ℚ)` with hypothesis `f^*(f^* x) = −(d : ℚ) • x`, and the candidate supplies it in that spelling.

11. **Equality first (attack 7).** The rung is a test. Its conjuncts are exact: f^* wₖ = −wₖ with no scalar, finrank = 2 exactly, and the span equality. The inclusion it guards is F1 `weil-elliptic-square` (`weilSpace ellipticSquare ellipticWeilEndo 1 ≤ algebraicCycleClassSpan ellipticSquare 1`, ledger `open`), a step toward T1 `weil-surface` and, through `weilSpace_le_algebraic_iff_le_hodge`, an inclusion between two named spaces. That rung exists.

12. **Non-vacuity (attack 7b).** The smallest test that fails if F1 is vacuous for W = 0 is `HodgeLadder.Tests.weilSpace_ellipticSquare_ne_bot`, which exists here. If the definition were trivial in the other direction (W = ⊤), `finrank_weilSpace_ellipticSquare` already fails (6 ≠ 2). The sign test is `ellipticWeilClassOne_not_mem_neg`, which also exists. All three are stated on upstream's `H^2(ellipticSquare; ℚ)` with the ladder's `pullbackCoh` and `cup`. F1's ledger note names the F¹ guards and does not name this rung (required change 1).

13. **Pin drift (attack 8).** None: branch and `main` share upstream `2ead713`; every dependency was checked at this pin on 2026-11-28.

14. **Ledger edges.** Added: `elliptic-curve-cohomology`, `elliptic-square-witness`, `weil-surface-rank`, `pullback-functorial`, all used by name. Used by name and missing: `elliptic-curve-cm` (`ellipticI_comp_self`, `ellipticNeg` in `pullbackCoh_ellipticNeg`) and `cup-pullback` (`pullbackCoh_cup`, `pullbackCoh_add`, the core of every membership). `cup-product` (`add_cup`, `cup_add`) is used too, but the precedent `elliptic-square-h2-rank` omits it, so it stays optional. No rung lists `weil-elliptic-square-nonzero` in `depends_on`. That is correct for a test, and the guard belongs in F1's note.

## Required changes

1. `ledger/ladder.json`, rung `weil-elliptic-square`, `note`: after the sentence ending "the guard at the level of the reduction's conclusion." append exactly:

   ` Vacuity guard W ≠ 0: weil-elliptic-square-nonzero (checked) gives finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2 with the basis w₁ = pr₁^*x₁ ∪ pr₂^*x₁ + pr₁^*x₂ ∪ pr₂^*x₂, w₂ = pr₁^*x₁ ∪ pr₂^*x₂ − pr₁^*x₂ ∪ pr₂^*x₁ (ellipticWeilBasis); up to a nonzero rational ε not pinned at the pin, w₂ = ε⁻¹([Δ] − [pt × E] − [E × pt]) and w₁ = −ε⁻¹([Γ_[i]] − [pt × E] − [E × pt]) (red team weil-elliptic-square-nonzero, finding 3), the explicit targets of the divisor fallback.`

2. `ledger/ladder.json`, rung `weil-elliptic-square-nonzero`, `depends_on`: append `"elliptic-curve-cm"` and `"cup-pullback"`; in `docs/roadmap.md`, row `weil-elliptic-square-nonzero`, dependency cell: after the last entry `pullback-functorial`, add the two ids `elliptic-curve-cm` and `cup-pullback`, each in backticks and comma-separated like the existing entries.

3. `ledger/ladder.json`, rung `weil-elliptic-square-nonzero`, `note`: append exactly:

   ` Red team 2026-11-28 (docs/sketches/weil-elliptic-square-nonzero.redteam.md): pass with changes; eigenvalues by hand, f^* w₁ = −w₁, f^* w₂ = −w₂; w₁ ∈ weilSpace ellipticSquare (prod.map ellipticI ellipticI) (−1) and ([i] × 1)^* w₁ = w₂ in scratch; w₁, w₂ are, up to sign, the Künneth (1,1)-parts of [Γ_[i]] and [Δ].`

4. `docs/conventions.md`, row "Abelian surface E × E and the Weil endomorphism", last cell: append exactly:

   `; red team 2026-11-28, \`weil-elliptic-square-nonzero\`: \`ellipticWeilClassOne ∈ weilSpace ellipticSquare (prod.map ellipticI ellipticI) (−1)\` checked in scratch (the +1-eigenspace under [i] × [i]), and \`([i] × 1)^* w₁ = w₂\` (W is the K-line ℚ(i) · w₂); graph classes: [Γ_α] = deg(α)[pt × E] + [E × pt] + M(α) with M(α) = (α × 1)^* M(1), M(1) = ε w₂, M([i]) = −ε w₁ for a nonzero rational ε that depends on the orientation of E and the cycle-class normalization and is not pinned; span statements (F1) are insensitive to ε, an equality of [Δ] with a combination of the bᵢ ∪ bⱼ is not (literature, Künneth and the diagonal class, [Hatcher2002] §3.B, locator unverified)`

5. `docs/sketches/weil-elliptic-square-nonzero.redteam.md`: this file, committed with the rung.

## Optional

* O1. In the `docs/gaps.md` row for `linearIndependent_add_sub`, add: "`pullbackCoh_neg'`, `pullbackCoh_sub'` are `map_neg`, `map_sub` of `pullbackCohLinear`; `eq_zero_of_mem_weilSpace_one_neg_one` is a case of `HodgeLadder.disjoint_ker_sub_smul_ker_add_smul`."
* O2. Add the four-line test `weilSpace ellipticSquare ellipticWeilEndo 1 ≠ ⊤` (finding 5) beside `weilSpace_ellipticSquare_ne_bot`; it is implied by the rank and costs little.
* O3. A follow-up test rung for the K-structure: `([i] × 1)^*` preserves `weilSpace ellipticSquare ellipticWeilEndo 1` and squares to −1 there (`rt_K_concrete` is half of it). It pins the "∧²_K" in "W_K = ∧²_K H¹" at the first instance.
* O4. Add `cup-product` to `depends_on` if the ledger moves to listing every rung used by name.
