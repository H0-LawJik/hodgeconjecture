# Red team: `weierstrass-lattice-i`

**Verdict: pass with changes.** The statement is the literature's, the signs match the pinned [i](x, y) = (−x, iy), the identity g₂ = 4℘(1/2)² holds exactly, and every declaration the ledger names is accepted with the three standard axioms. The changes are a wrong layer in `docs/gaps.md`, a module rename, two text edits that fix the scale c for C3, a handoff and a rebase. None of them touches a statement.

Candidate: WIP commit 1e10f91 on `track/weierstrass-lattice-i`, file `HodgeLadder/Weierstrass/Lattice/I.lean`. Probes in a scratch file under the worktree, run with `lake env lean` against the built candidate and deleted afterwards. Red team 2026-11-28.

## Findings

1. **Statement against the literature (question 1).** `Silverman2009` ch. VI (locators unverified) defines G_{2k}(Λ) = Σ_{ω ≠ 0} ω^{−2k}, g₂ = 60G₄, g₃ = 140G₆, ℘′² = 4℘³ − g₂℘ − g₃, and the homogeneity ℘(μz; μΛ) = μ⁻²℘(z; Λ). Field by field against the pin:
   - Mathlib `PeriodPair.G n = Σ' l : L.lattice, (l ^ n)⁻¹`: the term l = 0 is 0⁻¹ = 0, so this is Σ over ω ≠ 0. Same.
   - `g₂ = 60 * G 4`, `g₃ = 140 * G 6`. Same.
   - `derivWeierstrassP_sq` (z ∉ Λ): ℘′² = 4℘³ − g₂℘ − g₃. Same, with the junk values off the table because 1/2 ∉ ℤ[i] is proved (`ω₁_div_two_notMem_lattice`).
   - `gaussianPair` = (1, i), lattice span_ℤ {1, i} = ℤ[i].
   - Conjuncts 3 and 4 are ℘(iz) = i⁻²℘(z) = −℘(z) and ℘′(iz) = i⁻³℘′(z) = i℘′(z), the weights −2 and −3 of Silverman's homogeneity at μ = i with iℤ[i] = ℤ[i].
   - g₃(ℤ[i]) = 0 is the j = 1728 case. With e₁ = ℘(1/2), e₂ = ℘((1 + i)/2), e₃ = ℘(i/2), e₁ + e₂ + e₃ = 0 and g₂ = −4(e₁e₂ + e₁e₃ + e₂e₃); for ℤ[i], e₃ = −e₁ and e₂ = 0, so g₂ = 4e₁², which is `g₂_gaussianPair_eq`.

   The value e₂ = ℘((1 + i)/2) = 0 was checked in scratch: i(1 + i)/2 = (1 + i)/2 − 1, so ℘((1 + i)/2) = −℘((1 + i)/2).

2. **Hypotheses (question 2).** None: the four conjuncts are about the concrete `gaussianPair`.

3. **Trivial truth (question 3).**
   - g₃ = 0 could be the tsum junk value if G₆ diverged. It does not: `Summable (fun l : gaussianPair.lattice => ((l : ℂ) ^ 6)⁻¹)` from Mathlib `hasSum_sumInvPow 0 (r := 6)` and `sumInvPow_zero`, checked in scratch. The proof itself reindexes along l ↦ il without any summability input, so it is a genuine cancellation G₆ = −G₆.
   - g₂ ≠ 0 rules out divergence of G₄ outright.
   - The factor 4 is load-bearing: `g₂ ≠ ℘(1/2)²` was derived in scratch from `g₂_gaussianPair_eq` and ℘(1/2) ≠ 0.
   - Conjuncts 3 and 4 are separated from their wrong signs by the period-pair-normalize tests (℘ ≢ 0 by `exists_weierstrassP_ne_zero`; ℘′ ≢ 0 by `derivWeierstrassP_quarter_ne_zero`).
   - ℘(1/2) ≠ 0 runs through `weierstrassP_half_ne`, which uses the forward direction of `weierstrassP_eq_iff` (the content of weierstrass-two-to-one).

   No ten-line proof bypasses the mathematics.

4. **Interface (question 4).** Not applicable: no structure, no axiom.

5. **Checker (question 5).** `python3 tools/check.py --no-build` on the worktree (olean newer than the source) ends `ACCEPTED: all checks passed`. The axioms are `[Classical.choice, Quot.sound, propext]` for each of the seven ledger declarations: `gaussianPair_lattice_i`, `G_congr`, `g₃_gaussianPair`, `derivWeierstrassP_gaussianPair_half`, `weierstrassP_gaussianPair_half_ne_zero`, `g₂_gaussianPair_eq` and `g₂_gaussianPair_ne_zero`, all in `HodgeLadder.Weierstrass`. The rung declaration's type is the posted title, word for word.

6. **Signs and the consumer (question 6).** The conventions used, each against `docs/conventions.md`:

   | Convention | Where | Matches | Truth depends on it |
   |---|---|---|---|
   | ℘ weight −2 (`weierstrassP_smul`) | row "Period-pair normalization" | yes | conjunct 3; weight +2 gives the same −1 at μ = i (i² = i⁻²), so conjunct 3 does not separate the two weights; `not_weierstrassP_smul_two_sq` does |
   | ℘′ weight −3 (`derivWeierstrassP_smul`) | same row | yes | conjunct 4; weight +3 gives −i, the automorphism [−i] |
   | g₃ weight −6, i⁻⁶ = −1 | same row | yes | conjunct 1 (weights ±6 agree at i) |
   | g₂ = 60G₄, factor 4 in ℘′² = 4℘³ − g₂℘ − g₃ | row "Weierstrass ℘ of a period pair" | yes | `g₂_gaussianPair_eq` (an identity); with g₂ = G₄ it would read 15G₄ = ℘(1/2)²; none for g₂ ≠ 0 |
   | x = ℘, y = ℘′/2 for y² = x³ − x | rows "Plane cubic E", "Complex multiplication on E" | yes | C3 |

   For the consumer, with Λ = cℤ[i] and g₂(Λ) = 4, g₃(Λ) = 0, I checked in scratch that (℘′/2)² = ℘³ − ℘ off Λ on the pair `smul c hc gaussianPair` (linear_combination of `derivWeierstrassP_sq` divided by 4). With y = ℘′ the curve would be y² = 4x³ − 4x, the wrong cubic.

   The two conjuncts give Φ(iz) = [−℘ z : i℘′ z/2 : 1] = [−x : iy : 1], which is `ellipticI` = (x, y) ↦ (−x, iy) of row "Complex multiplication on E". Consistent.

   **Which c.** g₂(cℤ[i]) = c⁻⁴g₂(ℤ[i]) by `g₂_smul`, so g₂ = 4 exactly when c⁴ = g₂(ℤ[i])/4 = ℘_{ℤ[i]}(1/2)².
   - The four roots c·iᵏ give one lattice. Checked in scratch: the lattice of `smul (I * c)` equals that of `smul c`. Since ℘ and ℘′ depend only on the lattice (`weierstrassP_congr`, `derivWeierstrassP_congr`), the four roots also give one Φ, and Φ(iz) = ellipticI(Φ z) holds for each of them.
   - Every (c, ic) has ω₂ = iω₁, so it is positively oriented for every c ≠ 0 and is kept by `normalize` with μ = c⁻¹. Orientation does not need c > 0.
   - The root does fix the labels of the 2-torsion points. By `weierstrassP_smul`, ℘_Λ(c/2) = c⁻²℘_{ℤ[i]}(1/2). This is 1 when c² = ℘(1/2) and −1 when c² = −℘(1/2). The value ℘_Λ((1 + i)c/2) is 0 for every root.
   - A real c > 0 exists cheaply. Conjugation maps ℤ[i] to itself, which gives conj(℘_{ℤ[i]}(conj z)) = ℘_{ℤ[i]}(z) (Mathlib `Complex.conj_tsum` and a reindexing equivalence). So ℘_{ℤ[i]}(1/2) lies in ℝ ∖ {0}, and c = √|℘(1/2)| > 0 lies in ℝ with c⁴ = g₂(ℤ[i])/4. Checked in scratch in about 25 lines (text in O1 below).
   - Positivity ℘_{ℤ[i]}(1/2) > 0, which makes c² = ℘(1/2) and Φ(c/2) = (1, 0), is not cheap. The route: ℘ takes values in ℝ and is continuous on (0, 1/2]; ℘(x) ~ 1/x² as x → 0+; ℘(x) ≠ 0 on (0, 1) by `weierstrassP_eq_iff` against the zero (1 + i)/2; then the intermediate value theorem. That is a medium rung, and C3 does not need it.
   - The natural root is the lemniscate constant c = ϖ = 2∫₀¹ dt/√(1 − t⁴) ≈ 2.622. With it, Φ^*(dx/y) = 2dz gives the real period 2ϖ = 2∫₁^∞ dx/√(x³ − x), recomputed by hand here through x = u⁻². The values ℘_{ℤ[i]}(1/2) = ϖ² ≈ 6.875 and g₂(ℤ[i]) = 4ϖ⁴ = Γ(1/4)⁸/(16π²) ≈ 189.07 are standard and unverified.

   **Recommendation for C3:** state Φ for every c ≠ 0 with c ^ 4 = gaussianPair.g₂ / 4, or fix the real positive root. Do not make c² = ℘(1/2) load-bearing.

7. **Equality first (question 7).** Conjuncts 1, 3 and 4 are exact identities, and conjunct 2 is a nonvanishing claim backed by the exact identity `g₂_gaussianPair_eq` with the scalar 4 stated. Nothing is up to a scalar.

7b. **Non-vacuity.** The smallest tests that fail if the rung were trivial already exist: `HodgeLadder.Period.exists_weierstrassP_ne_zero` (for conjunct 3), `HodgeLadder.derivWeierstrassP_quarter_ne_zero` (for conjunct 4), and `g₂_gaussianPair_ne_zero` itself, which rules out a zero G₄. Mathlib names in scratch: `PeriodPair.hasSum_sumInvPow`, `PeriodPair.sumInvPow_zero` (G₆ summable). Optional test: O1's `weierstrassP_gaussianPair_half_im`.

8. **Pin drift (question 8).** The branch's `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are identical to main at 7ab00cb, so there is no drift. Main is two commits ahead of the merge base af857ea (#321, #323), with textual overlap in `HodgeLadder.lean`, `ledger/ladder.json`, `docs/gaps.md`, `docs/conventions.md` and `docs/roadmap.md` (R6).

9. **`G_congr` (attack 3).** Mathlib at the pin has no lattice-only `G` and no congruence lemma for `G`: `grep` of `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean`, the only Mathlib file that mentions `PeriodPair`. `G_congr` copies the proof of `HodgeLadder.Period.weierstrassP_congr` (`Equiv.subtypeEquivProp`) and is general (every pair of `PeriodPair`s with equal lattice). The gaps row is correct except for its layer. `python3 tools/pinwalk.py` resolves `HodgeLadder.Weierstrass.G_congr` at layer 4, since the module imports `Weierstrass.TwoToOne` at layer 3; the row says 0. Its natural home is `Period/Pair/Normalize.lean` beside `weierstrassP_congr`, but that module is checked, and this rung's file is the right leaf.

10. **Placement (attack 4).** `tools/next.py` derives `Weierstrass/Lattice/I.lean` from the id when the ledger module is null, and the prover took that default. The sibling Weierstrass rungs left the default for flat names (`weierstrass-two-to-one` in `Weierstrass/TwoToOne.lean`, `weierstrass-order-sum` in `Weierstrass/OrderSum.lean`). A one-file directory holding a file named `I` reads poorly, and a later ℤ[ρ] rung would add a second one-letter file. The rename costs six text edits before merge and nothing after, since no module imports this one yet (R2).

11. **Ledger and conventions text.**
    - The ledger note and the roadmap row are accurate.
    - The conventions edit appends the C1 check to the "Status" cell of row "Period-pair normalization", which is accurate. The same row's "Results" cell still says "Φ on (c, ic) with c > 0 real", which finding 6 replaces (R4).
    - Pre-existing and outside this rung: row "Weierstrass ℘ of a period pair" lacks a full stop before "For `weierstrass-order-sum`".

12. **Docstrings.** The module docstring's "Main results" omits `derivWeierstrassP_gaussianPair_half` (O2). Every declaration has a docstring.

## Required changes

R1. In `docs/gaps.md`, row `HodgeLadder.Weierstrass.G_congr`, change the Layer cell from `0` to `4`.

R2. Rename `HodgeLadder/Weierstrass/Lattice/I.lean` to `HodgeLadder/Weierstrass/LatticeI.lean` and update everything that names it:
   - The import in `HodgeLadder.lean` becomes `public import HodgeLadder.Weierstrass.LatticeI`.
   - The ledger `module` becomes `"HodgeLadder.Weierstrass.LatticeI"`.
   - The gaps row Module cell becomes `` `HodgeLadder.Weierstrass.LatticeI` ``.
   - The roadmap row text becomes "module `HodgeLadder.Weierstrass.LatticeI`".
   - The conventions cell becomes `` (`HodgeLadder/Weierstrass/LatticeI.lean`) ``.
   - Rerun `python3 tools/check.py`.

R3. In `ledger/ladder.json`, rung `elliptic-curve-uniformization`, replace the sentence

   > Basis (red team period-pair-normalize, finding 7): build Φ on the PeriodPair (c, ic) with c > 0 real; normalize keeps it with μ = c⁻¹ (normalize_of_eq_I_mul). From (c, −ic), normalize swaps to (−ic, c) with μ = i c⁻¹, and ℘, ℘′ pick up −c² and i c³ (the automorphism [i]). Fix c through g₂_smul: g₂(cℤ[i]) = c⁻⁴ g₂(ℤ[i]).

   with

   > Basis and scale (red teams of period-pair-normalize, finding 7, and weierstrass-lattice-i, finding 6): build Φ on HodgeLadder.Period.smul c hc gaussianPair = (c, ic) for any c ≠ 0 with c ^ 4 = gaussianPair.g₂ / 4, which is ℘_{ℤ[i]}(1/2)² by g₂_gaussianPair_eq; then g₂ = 4 by g₂_smul and g₂_gaussianPair_ne_zero, g₃ = 0 by g₃_smul and g₃_gaussianPair, and (℘′/2)² = ℘³ − ℘ off Λ (all three checked in the red team's scratch). normalize keeps (c, ic) with μ = c⁻¹ for every c ≠ 0 (normalize_of_eq_I_mul). The four roots c·iᵏ give one lattice, one ℘ and one Φ, so the root is immaterial for Φ and for Φ (I * z) = ellipticI (Φ z); it fixes only the basis Mathlib's latticeBasis reads and the 2-torsion labels: ℘_Λ(c/2) = c⁻²℘_{ℤ[i]}(1/2) is 1 when c² = ℘(1/2) and −1 when c² = −℘(1/2), and ℘_Λ((1 + i)c/2) = 0 for every root. A real c > 0 needs only ℘_{ℤ[i]}(1/2) ∈ ℝ (conjugation symmetry of ℤ[i], about 25 lines, text in docs/sketches/weierstrass-lattice-i.redteam.md, O1); c² = ℘(1/2) (the lemniscate constant ϖ ≈ 2.622) needs ℘_{ℤ[i]}(1/2) > 0, unchecked and unneeded here. From (c, −ic), normalize swaps to (−ic, c) with μ = i c⁻¹, and ℘, ℘′ pick up −c² and i c³ (the automorphism [i]).

R4. In `docs/conventions.md`, row "Period-pair normalization and homogeneity of ℘", "Results whose truth depends on it" cell:
   - Replace `(Φ on (c, ic) with c > 0 real, μ = c⁻¹; g₂ = 4 needs Mathlib's 60G₄)` with `(Φ on (c, ic) with c⁴ = g₂(ℤ[i])/4 = ℘_{ℤ[i]}(1/2)², any of the four roots c·iᵏ, which give one lattice and one Φ, μ = c⁻¹; the root fixes only the 2-torsion labels, ℘_Λ(c/2) = ±1 for c² = ±℘(1/2); g₂ = 4 needs Mathlib's 60G₄)`.
   - Append to the C1 parenthetical `; g₂_gaussianPair_eq depends on g₂ = 60G₄ and the factor 4 in ℘′² = 4℘³ − g₂℘ − g₃ (it is g₂ = −4(e₁e₂ + e₁e₃ + e₂e₃) at e₂ = 0, e₃ = −e₁), g₂ ≠ 0 on neither`.

R5. Add `docs/handoffs/2026-11-28-weierstrass-lattice-i.md`, as the brief's "Do" line asks.

R6. Rebase on main (7ab00cb), resolve the textual conflicts listed in finding 8, and rerun `python3 tools/check.py` before merge.

## Optional

O1. Realness of ℘_{ℤ[i]}(1/2), checked in scratch at the pin. Add it to this module, or to C3 if C3 fixes the real root:

```lean
open ComplexConjugate in
theorem conj_mem_gaussianPair_lattice (z : ℂ) (hz : z ∈ gaussianPair.lattice) :
    conj z ∈ gaussianPair.lattice := by
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.1 hz
  refine PeriodPair.mem_lattice.2 ⟨m, -n, ?_⟩
  rw [← h]; simp [gaussianPair, map_add, map_mul]

def conjLatticeEquiv : gaussianPair.lattice ≃ gaussianPair.lattice where
  toFun l := ⟨conj l.1, conj_mem_gaussianPair_lattice _ l.2⟩
  invFun l := ⟨conj l.1, conj_mem_gaussianPair_lattice _ l.2⟩
  left_inv l := Subtype.ext (by simp)
  right_inv l := Subtype.ext (by simp)

theorem conj_weierstrassP_gaussianPair (z : ℂ) :
    conj (gaussianPair.weierstrassP (conj z)) = gaussianPair.weierstrassP z := by
  unfold PeriodPair.weierstrassP
  rw [Complex.conj_tsum, ← conjLatticeEquiv.tsum_eq]
  congr 1; funext l
  simp [conjLatticeEquiv, map_sub, map_pow]

theorem weierstrassP_gaussianPair_half_im : (gaussianPair.weierstrassP (1 / 2)).im = 0 := by
  have h := conj_weierstrassP_gaussianPair (1 / 2)
  have : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  rw [this] at h
  exact Complex.conj_eq_iff_im.1 h
```

With these four declarations, `∃ c : ℝ, 0 < c ∧ (gaussianPair.g₂ / 4 : ℂ) = (c : ℂ) ^ 4` follows in about ten lines, using c = √|Re ℘(1/2)|, `g₂_gaussianPair_eq` and `weierstrassP_gaussianPair_half_ne_zero`. This was checked in scratch.

O2. Add `HodgeLadder.Weierstrass.derivWeierstrassP_gaussianPair_half` (℘′(1/2) = 0) to the module docstring's "Main results".

O3. If a later rung needs Φ(c/2) = (1, 0) with c real, post a new rung `weierstrass-lattice-i-half-pos`: `0 < (gaussianPair.weierstrassP (1 / 2)).re`, by the route in finding 6 (realness on (0, 1/2], ℘(x)x² → 1 at 0+, no zero on (0, 1) by `weierstrassP_eq_iff` against (1 + i)/2, then the intermediate value theorem). Size medium. C3 as recommended does not depend on it.
