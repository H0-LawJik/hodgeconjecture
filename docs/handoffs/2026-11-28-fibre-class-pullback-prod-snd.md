# Handoff 2026-11-28: `fibre-class-pullback-prod-snd`

- Checked: `HodgeLadder/Fibre/ProdSnd.lean` and the test leaf `HodgeLadder/Tests/FibrePullbackProdSndP1p1.lean`, both imported from `HodgeLadder.lean`, two declarations in the ledger, standard axioms only. ST7 of `docs/sketches/smooth-tied-charts.md`.
- `pullbackCoh_cycleComponentSheafClass_prodSnd`: the posted statement unchanged; pr₂^*[W] = [W′] in H^{2p}((X ⨯ Y)(ℂ); ℚ) when pr₂⁻¹ closure {w} = closure {x′}, exact, sign +, no chart hypothesis, no binder `[IsIntegral (Y ⨯ X).left]` (derived by `isIntegral_of_isOpenImmersion`, red team change 4).
- Proof (about 20 lines): σ = `prod.braiding X Y`, `prod.snd = σ.hom ≫ prod.fst` by `simp`, t = σ x′ with coheight p from `coheight_inv_left σ.symm`, `hpre` for σ from `preimage_closure_singleton_of_iso`, `hpre` for pr₁ on Y ⨯ X by `Set.preimage_injective` along the surjective σ, then `Pullback.pullbackCoh_comp`, ST5 and ST6.
- Test: `pullbackCoh_prodSnd_infty_of_prodSnd`, pr₂^*[∞] = [ℙ¹ × {∞}] on ℙ¹ × ℙ¹ from `preimage_snd_closure_infty` alone, the statement of the chart-form `pullbackCoh_prodSnd_infty`; the right side is nonzero (`p1p1FibreSnd_class_ne_zero`), so a sign −1 would force it to vanish.
- Track P (ST0 to ST7) is complete; `fibre-class-pullback` for general smooth g stays open.
- Next: red team of this rung; track G (`smooth-etale-coordinates` and on) when an étale consumer is posted.
