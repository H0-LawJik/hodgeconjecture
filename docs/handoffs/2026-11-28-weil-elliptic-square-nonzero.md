# Handoff 2026-11-28: `weil-elliptic-square-nonzero`

- Checked: `HodgeLadder/Tests/WeilEllipticSquareNonzero.lean` (module `HodgeLadder.Tests.WeilEllipticSquareNonzero`), imported from `HodgeLadder.lean`, 36 declarations in the ledger, standard axioms only. The brief's fallback path `HodgeLadder/Weil/Elliptic/Square/Nonzero.lean` was not used; the module sits beside `HodgeLadder.Tests.EllipticSquareH2Rank`.
- `weil_elliptic_square_nonzero`: `finrank ℚ (weilSpace ellipticSquare ellipticWeilEndo 1) = 2`, `w₁ = pr₁^*x₁ ∪ pr₂^*x₁ + pr₁^*x₂ ∪ pr₂^*x₂` and `w₂ = pr₁^*x₁ ∪ pr₂^*x₂ − pr₁^*x₂ ∪ pr₂^*x₁` lie in it, are independent and span it; `ellipticWeilBasis` is the basis.
- Signs: f^* b₀ = −b₁, f^* b₁ = b₀, f^* b₂ = b₃, f^* b₃ = −b₂ for f = [i] × [i]³, so f^* wₖ = −wₖ, the eigenvalue −d of `weilSpace` at d = 1. Both classes lie outside the +1-eigenspace (`ellipticWeilClassOne_not_mem_neg`, `ellipticWeilClassTwo_not_mem_neg`). No Ψ sign enters.
- Rank: `pullbackCoh_ellipticWeilEndo_sq` ((f^*)² = −1 on H¹) and `finrank_weilSpace_of_sq` at d = 1; rank 4 for the +1-eigenspace comes with it.
- Membership through `weilClassOne_mem`, `weilClassTwo_mem` over free classes a₀, …, a₃ (red team O1); no heartbeat option was needed.
- Independence: `linearIndependent_add_sub` on `linearIndependent_ellipticSquareH2`, disjoint pairs {(0,2),(1,3)} and {(0,3),(1,2)}.
- Kernel about 306 s, about 5.5 min wall; row in `docs/gaps.md` Known weaknesses. A span-induction form of (f^*)² = −1 was no faster (53 s against 47.6 s).
- Red team: `docs/sketches/weil-elliptic-square-nonzero.redteam.md`, pass with changes; changes 1 to 4 applied (F1 note names this rung as its W ≠ 0 guard with the graph-class formulas and the unpinned ε; `elliptic-curve-cm`, `cup-pullback` in `depends_on` and the roadmap; red-team pointer in the ledger note; conventions clause on the graph classes), with O1 (gaps notes), O2 (`weilSpace_ellipticSquare_ne_top`) and O4 (`cup-product` in `depends_on`). O3 (the K-structure test rung) not taken.
- Next: `weil-elliptic-square` (F1) consumes the rank-2 space; w₁, w₂ are, up to sign, the Künneth (1,1)-parts of [Γ_[i]] and [Δ], the targets of the divisor fallback.
