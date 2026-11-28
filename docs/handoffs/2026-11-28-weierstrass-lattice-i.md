# Handoff 2026-11-28: `weierstrass-lattice-i`

- Checked: `HodgeLadder/Weierstrass/LatticeI.lean` (layer 4, over `Weierstrass.TwoToOne`), imported from `HodgeLadder.lean`, 12 declarations in the ledger, standard axioms only.
- `gaussianPair_lattice_i`: for the merged pair (1, i), g₃ = 0, g₂ ≠ 0, ℘(iz) = −℘(z) and ℘′(iz) = i℘′(z), the posted signs. The last two conjuncts are the merged `weierstrassP_gaussianPair_I_mul` and `derivWeierstrassP_gaussianPair_I_mul`.
- g₃ = 0: `g₃_smul` at μ = i, `G_congr` (new, G n depends only on the lattice; gaps row at layer 4) with `smul_I_gaussianPair_lattice`, and i⁻⁶ = −1.
- g₂ ≠ 0 through the exact identity `g₂_gaussianPair_eq`, g₂ = 4℘(1/2)²: ℘′(1/2) = 0 (`derivWeierstrassP_eq_zero_of_two_mul_mem`), Mathlib's `derivWeierstrassP_sq` with g₃ = 0, and ℘(1/2) ≠ 0 because ℘(i/2) = −℘(1/2) and ℘(1/2) ≠ ℘(i/2) (`weierstrassP_half_ne`). Mathlib's relation had the expected shape, hypothesis z ∉ Λ only.
- Real scale for C3: `conj_weierstrassP_gaussianPair` (conj (℘ (conj z)) = ℘ z on ℤ[i]), `weierstrassP_gaussianPair_half_im`, and `exists_real_scale` (a real c > 0 with c⁴ = g₂(ℤ[i])/4, c = √|℘(1/2)|).
- Timing: the module elaborates in about 4 s wall, imports included; `tools/check.py` exits 0.
- Red team: pass with changes (docs/sketches/weierstrass-lattice-i.redteam.md). Applied R1 (gaps layer 4), R2 (rename from `Weierstrass/Lattice/I.lean`), R3 (C3 ledger note: any root of c⁴ = g₂/4), R4 (conventions), R5 (this file), R6 (rebase), O1 (realness lemmas) and O2 (docstring). O3 (positivity of ℘(1/2)) not posted; C3 does not need it.
- Next: `elliptic-curve-uniformization` (C3) on `smul c hc gaussianPair` with c from `exists_real_scale` or any root of c⁴ = g₂/4.
