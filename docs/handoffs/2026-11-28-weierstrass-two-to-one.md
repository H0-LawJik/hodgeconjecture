# Handoff 2026-11-28: `weierstrass-two-to-one`

- Checked: `HodgeLadder/Weierstrass/TwoToOne.lean` (layer 3, over `Weierstrass.OrderSum`, `Period.Pair.Normalize`, `General.WeierstrassSurjective`), imported from `HodgeLadder.lean`, 15 declarations in the ledger, standard axioms only. Sub-rung 8 and the parent of `docs/sketches/weierstrass-two-to-one.md`, for every `PeriodPair`.
- `weierstrassP_two_to_one`: both conjuncts of the rung, `weierstrassP_eq_iff` (for z, w ∉ Λ, ℘ z = ℘ w ↔ z − w ∈ Λ ∨ z + w ∈ Λ) and the merged `weierstrassP_surjOn`.
- Route: the Appendix scaffold of `docs/sketches/weierstrass-order-sum.redteam.md`, which elaborated as written apart from naming. `divisor_add_coe` became `divisor_weierstrassP_sub_add_coe`, `sum_bound` became the merged `add_card_erase_le_of_sum_eq_two`, `eq_imp_normalized` / `eq_imp` / `eq_iff` / `half_card_one` / `half_ne` became `weierstrassP_eq_imp_of_normalized` / `weierstrassP_eq_imp` / `weierstrassP_eq_iff` / `weierstrassP_sub_order_sum_half` / `weierstrassP_half_ne`; the import moved to `HodgeLadder.Weierstrass.OrderSum`.
- Tests: `weierstrassP_half_ne` (℘(ω₁/2) ≠ ℘(ω₂/2) for every pair; false without the forward direction) and `weierstrassP_sub_order_sum_half` (one class at c = ℘(1/2) for a normalized pair).
- Signs: none in the statements; the divisor is Mathlib's (zeros positive). Junk ℘ = 0 on Λ is excluded by z, w ∉ Λ.
- Timing: the module elaborates in about 4 s wall, imports included; `tools/check.py` exits 0.
- Red team: pass with changes (docs/sketches/weierstrass-two-to-one.redteam.md): zeros of ℘′ and the (℘, ℘′) injectivity for C3, the two-class test and ℘′ ≢ 0 added.
- Next: red team of this rung, then `elliptic-curve-uniformization` (C3) consumes the forward direction for injectivity of z ↦ [℘ z : ℘′ z / 2 : 1].
