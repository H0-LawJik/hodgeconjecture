# Handoff 2026-11-28: `prod-fst-smooth-locus`

- Checked: `HodgeLadder/Fibre/ProdSmoothLocus.lean` and the test leaf `HodgeLadder/Tests/ProdSmoothLocusP1p1.lean`, both imported from `HodgeLadder.lean`, three declarations in the ledger, standard axioms only. ST3 of `docs/sketches/smooth-tied-charts.md`.
- `map_fst_mem_smoothSupportAmbientOpen`: pr₁ maps Z′(ℂ) ∖ Z′_sing(ℂ) into X(ℂ) ∖ Z_sing(ℂ) when pr₁⁻¹ closure {x} = closure {x′}. Binders `[Smooth _.hom] [IsProjective _.hom]` on X, Y and `[IsIntegral (X ⨯ Y).left]`; the posted integrality of X and Y is dropped (unused), a stronger statement.
- Route as posted: q lifts pr₁, σ lifts z ↦ (z, pr₂ y) (`exists_lift_cycleComponentι (W := cycleComponent X.left x)`; without naming W instance search looks for `IsReduced (Over.mk _).left`), σ ≫ q = 𝟙 by `cancel_mono`, the lift l of the complex point pr₁ y pins σ a = w through `prod.hom_ext`, then `mem_smoothLocus_of_retract_of_comp_eq`. The closed point must be bound at type `(Over.mk (𝟙 (Spec ↧ℂ))).left` for `l pt` to typecheck.
- `map_fst_mem_smoothSupportAmbientOpen_of_mem` drops `hy` (off Z′, pr₁ y lies off Z by hpre).
- Tests: an in-file elaboration check at the generic points (both opens ⊤) and `HodgeLadder.Tests.map_fst_mem_smoothSupportAmbientOpen_p1p1FibreFst` at {∞} × ℙ¹ with hpre from `preimage_fst_closure_infty`. Both have Z_sing = ∅; no singular Z is checked (`docs/gaps.md` Known weaknesses).
- Timing: each module elaborates in about 10 s wall, imports included.
- Red team: `docs/sketches/prod-fst-smooth-locus.redteam.md`, pass with changes; changes 1 to 5 applied, options O1 to O3 taken, O4 (do not post the set equality) followed.
- Next: `prod-fst-tied-charts` (ST4), which feeds this theorem's conclusion to `exists_holomorphicAdaptedChart`.
