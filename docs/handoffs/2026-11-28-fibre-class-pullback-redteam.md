# Handoff 2026-11-28: `fibre-class-pullback` red team applied

- Red team `docs/sketches/fibre-class-pullback.redteam.md`: pass with changes. Its eight required changes are applied to `docs/sketches/fibre-class-pullback.md`: holomorphy of `Point.map g` corrected to upstream's `analyticAt_localChart_symm_map`, FC5(d) added, sub-rung dependencies and sizes fixed, rung-file requirements (FC6 docstring, the two nonzero lemmas, no trailing scratch `example`, no Tests import, frozen hubs untouched, FC6 non-vacuity test at pr₁) listed.
- Posted in the ledger and roadmap: `fibre-class-pullback-charts` (ready), `fibre-class-pullback-p1p1` (after the charts rung), `holomorphic-adapted-chart` (ready), `smooth-tied-charts` (after the charts rung and `holomorphic-adapted-chart`; long pole, 600 lines or more).
- `fibre-class-pullback` keeps its id and status `open`; it now depends on `fibre-class-pullback-charts` and `smooth-tied-charts`, module `HodgeLadder.Fibre.Smooth`.
- `cup-positive-degree-test` now depends on `fibre-class-pullback-p1p1` in place of `fibre-class-pullback`.
- Not posted: `fibre-class-sign-control` (finding 9), `smooth-preimage-coheight` (finding 6, optional, later).
- Conventions row "Tied chart pair" added after "Pullback of local classes along a chart projection"; its "Fixed where" cell carries the upstream drift inputs of finding 16.
- `python3 tools/check.py --no-build`: ledger well-formed; the axioms step fails on a stale local build (`HodgeLadder.General.WeierstrassSurjective` has no `.olean`), unrelated to these edits, as the red team's finding 15 records.
- Issues for the four new rungs are left to the coordinator.
- Next: `fibre-class-pullback-charts`, then `fibre-class-pullback-p1p1`, which unblocks `cup-positive-degree-test`.
