# Handoff 2026-11-28: `pullback-singular-naturality`

- Checked: `HodgeLadder/Pullback/SingularNaturality.lean` (module `HodgeLadder.Pullback.SingularNaturality`), imported from `HodgeLadder.lean`, three declarations in the ledger, standard axioms only. Node C5 of `docs/notes/2026-11-27-t1-plan.md`, statement as elaborated there.
- Comparison: the C5 statement is the absolute case `HodgeLadder.Supported.singular_pullbackCoh` of rung `supported-pullback-transport`, with identical hypotheses (integral, smooth, T2, paracompact on opens on both sides; no projectivity) and the variables renamed (`X' ⟶ X` there, `X ⟶ Y` here). `rationalCohomologyAddEquivSingularCohomology_pullbackCoh` is that theorem applied in one term.
- Added for `elliptic-curve-cohomology`: the Ψ⁻¹ form `pullbackCoh_symm_rationalCohomologyAddEquivSingularCohomology` and `pullbackCoh_sheafWindingClass` (g^*[f] = [f ∘ pointMap g] on sheaf winding classes, from `windingClass_comp`).
- Sign: exact, sign +, no scalar, inherited from `singular_pullbackCoh`.
- Non-vacuity: that of `supported-pullback-transport` and `supported-pullback-transport-test`.
- Timing: the module elaborates in about 28 s wall, imports included.
- Next: `elliptic-curve-cohomology` (C7), which can now rewrite ellipticI^* on sheaf winding classes through `pullbackCoh_sheafWindingClass` and `homeoWinding_pullback_of_comm_rot`.
