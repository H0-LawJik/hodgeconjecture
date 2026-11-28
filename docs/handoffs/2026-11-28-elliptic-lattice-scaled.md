# Handoff 2026-11-28: `elliptic-lattice-scaled`

- Checked: `HodgeLadder/Weierstrass/LatticeScaled.lean` (namespace `HodgeLadder.Weierstrass`), imported from `HodgeLadder.lean`, 12 declarations in the ledger, standard axioms only. Sub-rung U3 of `docs/sketches/elliptic-curve-uniformization.md`.
- Definitions: `ellipticScale = Classical.choose exists_real_scale` (real, c > 0, c⁴ = g₂(ℤ[i])/4) and `ellipticPeriods = Period.smul c gaussianPair`, the pair (c, ic); `ellipticPeriods_ω₁`, `ellipticPeriods_ω₂` pin the basis.
- g₂ = c⁻⁴g₂(ℤ[i]) = 4 by `g₂_smul`; g₃ = c⁻⁶ · 0 = 0 by `g₃_smul`; Mathlib's `derivWeierstrassP_sq` then gives (℘′/2)² = ℘³ − ℘ off Λ (`ellipticPeriods_curve`).
- Signs: ℘(iz) = −℘(z) and ℘′(iz) = i℘′(z), by writing z = cw and applying `weierstrassP_smul`, `derivWeierstrassP_smul` with the ℤ[i] identities of `gaussianPair_lattice_i`. These are the weights −2 and −3 at i that make the CM conjunct of `elliptic-curve-uniformization` hold for `ellipticI` (the sign test there fails for `ellipticI`³).
- Proofs copied from the red team's closed scratch, renamed from `HodgeLadder.Scratch`; no general lemma, so no gaps row. Conventions row "Uniformization Φ of E" was already on main.
- Next: `elliptic-uniformization-map` (U5) is ready once this merges.
