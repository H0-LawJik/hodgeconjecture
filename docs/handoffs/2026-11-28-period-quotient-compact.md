# Handoff 2026-11-28: `period-quotient-compact`

- Checked: `HodgeLadder/Period/Quotient.lean`, imported from `HodgeLadder.lean`, two declarations in the ledger, standard axioms only. Sub-rung U1 of `docs/sketches/elliptic-curve-uniformization.md`.
- `isClosed_lattice_toAddSubgroup`: instance, `PeriodPair.isClosed_lattice` on the `toAddSubgroup` spelling, so `QuotientAddGroup.instT3Space` yields `T2Space (ℂ ⧸ L.lattice.toAddSubgroup)`.
- `compactSpace_quotient`: an instance (red team O3), from `IsZLattice.isCompact_range_of_periodic` on `QuotientAddGroup.mk` (continuous, periodic by `QuotientAddGroup.eq_iff_sub_mem`, surjective). Copied from the red team's closed scratch, renamed into `HodgeLadder.Period`.
- Tests: two in-file `example`s infer `T2Space` and `CompactSpace` for the quotient. No sign.
- Gaps row "planned" marker replaced by the real module; roadmap row set to checked.
- Timing: the module elaborates in about 13 s wall, imports included.
- Next: the rung `elliptic-curve-uniformization` and `elliptic-quotient-torus` can drop their local instances and import this module.
