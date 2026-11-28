# Handoff 2026-11-28: `elliptic-curve-torus-data`

- Checked: `HodgeLadder/Tests/EllipticCurveTorusData.lean` (layer 48), imported from `HodgeLadder.lean`, standard axioms only; 23 ledger declarations.
- Construction: T = `ellipticTorusMap`, (s, t) ↦ Φ(ψ⁻¹(s, t)) = Φ(mk(sc + t·ic)); gₖ = `unitAngle` ∘ prₖ ∘ ψ ∘ Φ⁻¹ with θ = `AddCircle.toCircle` coerced to ℂ. Going through ψ avoided a separate well-definedness argument on ℂ ⧸ Λ.
- The six conjuncts of `elliptic_curve_torus_data` are term for term the hypotheses `hT₁ hT₂ hg₁ hg₂ h₁ h₂` of `torusEval_cup_sheafWinding`; every proof closed on the first attempt.
- Sign: exp(+2πi s), the orientation `cup-odd-degree-transfer` asks for; tests g₁(T(1/4, 0)) = g₂(T(0, 1/4)) = i (the conjugate gives −i), g₁(T(1/2, 0)) = −1, T(0, 0) = O.
- Bridge (red team O1, O2): `unitAngle_eq_fourier_one`; `ellipticTorusHomeo` = Φ.symm.trans ψ with gₖ = `Torus.coordChar k` ∘ h by rfl and Ψ(sheafWindingClass gₖ) = `homeoWinding h k`, for C7.
- E(ℂ) has no global `ParacompactSpace` instance on opens; consumers need `local instance := ellipticCurve_openParacompactSpace`.
- Timing: about 5 s to elaborate the file; `python3 tools/check.py` accepted.
- Red team: `docs/sketches/elliptic-curve-torus-data.redteam.md`, pass with changes; required changes 1 (gaps row names `fourier 1` and `Torus.coordChar`, Fourier diff path) and 2 (conventions row "Torus data on E") applied, with O1, O2 and O3 (consumer `depends_on` and note fixes).
- Next: `cup-odd-degree-test` (three lines, red team finding 5) and `elliptic-curve-hodge-filtration-proper` (ten lines, finding 6), each its own pull request.
