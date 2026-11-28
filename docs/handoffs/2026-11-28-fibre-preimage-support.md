# Handoff 2026-11-28: `fibre-preimage-support`

- Checked: `HodgeLadder/Fibre/Preimage.lean`, imported from `HodgeLadder.lean`, one declaration in the ledger, standard axioms only. ST0 of `docs/sketches/smooth-tied-charts.md`.
- Statement as posted: `preimage_cycleComponentAnalyticClosedSupport (g : X' ⟶ X) (x x') (hpre : ⇑g.left ⁻¹' closure {x} = closure {x'})` gives `⇑(Point.continuousMap g) ⁻¹' Z(ℂ) = Z'(ℂ)`, an equality of sets, no sign.
- Proof: four lines; upstream's `cycleComponentSupport` is `Point.underlying ⁻¹' closure {x}` and `Point.underlying_map` holds by `rfl`, so the goal is `hpre` read pointwise.
- The module imports only upstream `Cycle/Component/SmoothClosedLift`; no frozen hub edited; no gaps row (a statement about upstream's support, not a general lemma).
- Non-vacuity: an `example` at the generic points, valid for every g (codimension zero, a weak test). Positive codimension at pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹ waits on `prod-fibre-point-preimage`.
- Timing: the file elaborates in about 23 s wall, imports included.
- Next: `cycle-component-lift`, `smooth-locus-retract`, `prod-fibre-point-preimage`, then `prod-fst-smooth-locus` (ST3), which consumes this rung.
