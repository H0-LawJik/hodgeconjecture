# Handoff 2026-11-28: `cup-odd-degree-test`

- Checked: `HodgeLadder/Tests/EllipticCupOddDegree.lean`, imported from `HodgeLadder.lean`, standard axioms only; 7 ledger declarations. The ledger had proposed `HodgeLadder/Cup/Odd/Degree/Test.lean`; the file went to a Tests leaf beside the affine companion `cup-odd-degree-gm2`.
- Statement: `elliptic_exists_cup_ne_zero : ∃ x y : H^1(ellipticCurve; ℚ), cup x y 2 rfl ≠ 0`, the form of `gm2_exists_cup_ne_zero`; `elliptic_cup_odd_degree` adds `IsProjective ellipticCurve.hom` and `dim = 1` in one `Prop`.
- Proofs: the red team's closure (finding 5 of `docs/sketches/elliptic-curve-torus-data.redteam.md`), one term each, from `cup_sheafWinding_ne_zero`, `cup_sheafWinding_swap_ne`, `torusEval_cup_sheafWinding` and its swap, with the C4 declarations; `elliptic_not_comparison_plus` copies the 𝔾ₘ² argument through `cup_singular_comparison_swap`.
- Sign: ⟨Ψ(x₁ ∪ x₂), T⟩ = −1 (`elliptic_torusEval_cup`), the swap gives +1, as the red team computed; conventions row "Torus data on E" status updated.
- Instance: `local instance := ellipticCurve_openParacompactSpace`, as in the torus-data file.
- `depends_on` gains `elliptic-curve-witness` (for `dim_ellipticCurve`).
- Timing: about 17 s for `lake env lean` on the file; `python3 tools/check.py` accepted.
- Next: `elliptic-curve-hodge-filtration-proper` (finding 6 of the same verdict).
