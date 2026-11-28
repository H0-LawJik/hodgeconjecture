# Handoff 2026-11-28: `smooth-locus-retract`

- Checked: `HodgeLadder/General/SmoothLocusRetract.lean` (layer 0, imports Mathlib only) and the test leaf `HodgeLadder/Tests/SmoothLocusRetract.lean`, both imported from `HodgeLadder.lean`; six declarations in the ledger, standard axioms only. ST2 of `docs/sketches/smooth-tied-charts.md`.
- Ring form `formallySmooth_of_retract`: r ∘ i = id and (i ∘ g) formally smooth give g formally smooth, by `algebraize` and the lifting argument (`of_comp_surjective`, `comp_surjective`).
- Scheme form `mem_smoothLocus_of_retract`, the ledger statement with ASCII primes (`Z'`; the typographic `Z′` does not parse). Stalk transport: the goal moves to q (σ a), the retraction is σ.stalkMap a followed by `stalkCongr`, and r ∘ i = id comes from `stalkMap_comp`, `stalkMap_congr_hom` at hσ and `stalkSpecializes_comp`. The last step needs `erw`, because `(𝟙 Z) a` and `a` are not reducibly equal; a pin walk may break it loudly.
- Equation form `mem_smoothLocus_of_retract_of_comp_eq` (red team change 1): g with hg : q ≫ f = g, for consumers whose q has no `LocallyOfFinitePresentation` instance (ST3 `prod-fst-smooth-locus`, ST6 `fibre-class-pullback-iso`).
- Test (red team O1): ℂ[X] ⧸ (X²) is not formally smooth over ℂ[X], so (ℂ[X] ⧸ (X²))[Y] is not either (retract Y ↦ 0). A scheme-level test at a singular point stays the known weakness of `prod-fst-smooth-locus`.
- Timing: each module elaborates in under 5 s wall.
- Red team: `docs/sketches/smooth-locus-retract.redteam.md`, pass with changes; changes 1 to 3 and O1 applied.
- Next: `prod-fst-smooth-locus` (ST3) after `cycle-component-lift`.
