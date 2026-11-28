# Handoff 2026-11-28: `weierstrass-pole-limits`

- Rung `weierstrass-pole-limits` (sub-rung U2 of `elliptic-curve-uniformization`) checked in `HodgeLadder/Weierstrass/Pole.lean`, namespace `HodgeLadder`, for every `PeriodPair`.
- `order_derivWeierstrassP`: ℘′ has meromorphic order −3 at each l₀ ∈ Λ, by `meromorphicOrderAt_eq_int_iff` with the analytic factor (z − l₀)³ ℘′_{except l₀} z − 2 (value −2 at l₀), the companion of Mathlib's `order_weierstrassP`.
- `tendsto_weierstrassP_div_derivWeierstrassP`, `tendsto_inv_derivWeierstrassP`: ℘/℘′ (order 1) and (℘′)⁻¹ (order 3) tend to 0 along 𝓝[≠] l₀.
- `eventually_derivWeierstrassP_ne_zero`: eventually on 𝓝[≠] l₀, z ∉ Λ (`compl_lattice_sdiff_singleton_mem_nhds`) and ℘′ z ≠ 0 (`tendsto_cobounded_of_meromorphicOrderAt_neg`).
- Proofs are the red team's closed scratch, renamed into the ledger's namespace; the file imports only `Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass` and elaborates in about 5 s.
- No sign enters (the leading coefficient −2 only needs to be nonzero). General lemma kept local: row in `docs/gaps.md`, layer 0.
- Next move: `elliptic-uniformization-continuous` once `elliptic-uniformization-map` is checked; it consumes the two limits (times 2) and the eventual statement.
