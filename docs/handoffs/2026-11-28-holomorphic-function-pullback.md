# Handoff 2026-11-28: `holomorphic-function-pullback`

- Checked: `HodgeLadder/Hodge/HolomorphicFunctionPullback.lean` (H1 of `holomorphic-form-pullback`, node D2 of the T1 plan) and the test `HodgeLadder/Tests/HolomorphicFunctionPullbackEllipticI.lean`, both imported from `HodgeLadder.lean`; seven declarations in the ledger, standard axioms only.
- Definition: `holomorphicFunctionPullback g V` sends `f` to `x ↦ f.1 ⟨Point.map g x.1, x.2⟩`, written as an element of `C^ω⟮𝓘(ℂ, Fin d → ℂ), g⁻¹V; ℂ⟯`; the ring and algebra laws hold by `rfl`.
- Analyticity (`contMDiff_comp_pointMap`): extend `f` by zero off `V`, read the extension as holomorphic at each point of `V` by `contMDiffAt_subtype_iff`, compose with `contMDiff_pointMap`, and restrict to `g⁻¹V` by `contMDiffAt_subtype_iff` again. This avoids a codomain restriction of `ContMDiff`, which Mathlib lacks at the pin.
- `_apply`, `_restriction` and `_id` (`holomorphicFunctionPullback (𝟙 X) V = AlgHom.id ℂ _`, no cast) all close by `rfl`.
- Test: along `ellipticI`, `[i]^* f` at the affine point `(x, y)` equals `f` at `(−x, iy)`, from `affinePoint_comp_ellipticI`. No sign enters H1.
- Timing: the module elaborates in about 17 s wall and the test in about 6 s, imports included.
- Next: `holomorphic-form-chain-rule` (H2), which uses `holomorphicFunctionPullback_apply` for the chain rule in charts.
