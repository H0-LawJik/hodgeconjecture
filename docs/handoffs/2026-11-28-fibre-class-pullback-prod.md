# Handoff 2026-11-28: `fibre-class-pullback-prod`

- Checked: `HodgeLadder/Fibre/Prod.lean` and the test leaf `HodgeLadder/Tests/FibrePullbackProdP1p1.lean`, both imported from `HodgeLadder.lean`, two declarations in the ledger, standard axioms only. ST5 of `docs/sketches/smooth-tied-charts.md`.
- `pullbackCoh_cycleComponentSheafClass_prodFst`: the posted statement unchanged; pr₁^*[Z] = [Z′] in H^{2p}((X ⨯ Y)(ℂ); ℚ) when pr₁⁻¹ closure {x} = closure {x′}, exact, sign +, no chart hypothesis. `[IsIntegral Y.left]` stays: upstream's `Smooth.exists_smoothOfRelativeDimension` on Y needs it.
- Proof: the paste text of `docs/sketches/prod-fst-tied-charts.redteam.md`, section "ST5 in scratch", unchanged. Relative dimensions d, e from upstream, then FC2 at d′ = d + e with `hZ` from `preimage_cycleComponentAnalyticClosedSupport` (ST0) and `hcharts` from `tiedChartPair_prodFst` (ST4).
- Test: `pullbackCoh_prodFst_infty_of_prod`, pr₁^*[∞] = [{∞} × ℙ¹] on ℙ¹ × ℙ¹ from `preimage_fst_closure_infty` alone; the right side is nonzero (`p1p1FibreFst_class_ne_zero`), so a sign −1 would force it to vanish.
- FC6 of `fibre-class-pullback` at g = pr₁; `fibre-class-pullback` for general smooth g stays open.
- Next: `fibre-class-pullback-prod-snd` (ST7), pr₂ through the braiding with `fibre-class-pullback-iso` and `pullback-functorial`.
