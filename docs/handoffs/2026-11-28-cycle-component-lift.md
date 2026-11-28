# Handoff 2026-11-28: `cycle-component-lift`

- Checked: `HodgeLadder/General/CycleComponentLift.lean` (layer 0) and the test leaf `HodgeLadder/Tests/CycleComponentLiftNonreduced.lean`, both imported from `HodgeLadder.lean`, seven declarations in the ledger, standard axioms only. ST1 of `docs/sketches/smooth-tied-charts.md` in the red team's reduced-source form.
- `exists_lift_cycleComponentι`: W reduced, Set.range f ⊆ closure {t} gives l with l ≫ cycleComponentι T t = f, by `IsClosedImmersion.lift` and `ker_subschemeι`. `existsUnique_lift_cycleComponentι` adds uniqueness by `cancel_mono`; `exists_cycleComponent_lift` is the sketch's original form through `range_cycleComponentι`.
- Kernel step `vanishingIdeal_le_ker_of_range_subset` (14 tactic lines): a section vanishing on Z pulls back to a section with empty basic open, zero on a reduced W (`eq_zero_of_basicOpen_eq_bot`). No quasi-compactness of f.
- Test: `not_exists_lift_cycleComponentι_dualNumber`, on Spec ℂ[ε] the identity has range in closure {t} and no lift, so `[IsReduced W]` is needed and upstream's `cycleComponent` is reduced. Spec ℂ[ε] has one point (`mem_prime_dualNumber_iff`).
- Overlap: `HodgeLadder.Tests.ker_eq_vanishingIdeal_of_isReduced` (layer 8) is the equality form; the gaps row fixes the direction of a later merge (the Tests lemma may be re-derived from the General one; the General module stays free of Tests imports).
- Timing: each module elaborates in under 15 s wall, imports included.
- Red team: `docs/sketches/cycle-component-lift.redteam.md`, pass with changes; changes 1 to 3 applied, options O1 to O3 taken, O4 (the Mathlib `map_vanishingIdeal` route for the kernel step) skipped.
- Next: `prod-fst-smooth-locus` (ST3), which takes three lifts through these lemmas; its ledger note now carries the instance hint for the complex point lift.
