# Handoff 2026-11-29: `holomorphic-form-pullback-presheaf`

- Checked: `HodgeLadder/Hodge/HolomorphicFormPullbackPresheaf.lean` (H3 of `holomorphic-form-pullback`), imported from `HodgeLadder.lean`; fifteen declarations in the ledger, standard axioms only. H1 and H2 modules unedited.
- `holomorphicFormPullback g V p` is the `liftQ` of `mkQ ∘ Algebra.DeRham.map ℂ (holomorphicFunctionPullback g V) p` along H2's `map_holomorphicFunctionPullback_mem_chartEvaluationKernel`; `_mk` by `rfl`.
- Exact squares, no sign: `_restriction`, `_differential` (`map_differential`), `_ofConstant` (`map_ofConstant`), `_wedge` (`map_formWedge`, `holomorphicWedge_mk`). Added helpers: `formRestriction_map_holomorphicFunctionPullback` (Kähler level), `_ofFunction` (zero-forms), `holomorphicDeRhamPresheafPullback_app` (`rfl`).
- `holomorphicDeRhamPresheafPullback g p` into `TopCat.Presheaf.pushforward AddCommGrpCat (Cup.pointMap g)`, naturality from `_restriction` at `leOfHom i.unop`.
- Identity law: required change 4 of `docs/sketches/holomorphic-form-chain-rule.redteam.md` pasted verbatim; it elaborated first try.
- Workaround 1, for H4: the restriction square through `Algebra.DeRham.map_comp` (`rw [formRestriction, formRestriction, ← LinearMap.comp_apply, ← Algebra.DeRham.map_comp, …]`) times out at `isDefEq`. `Algebra.DeRham.mk_induction` with `formRestriction_mk`, `map_mk` and `rfl` on generators elaborates in seconds.
- Workaround 2, for H4: on goals holding `holomorphicWedge` or the `liftQ`, `obtain ⟨θ, rfl⟩ := Submodule.mkQ_surjective _ a`, `change`, and `rw [holomorphicWedge_mk]` under `holomorphicFormPullback` each time out. `induction a using Submodule.Quotient.induction_on with | _ θ => ?_` followed by a `congrArg … |>.trans` chain elaborates.
- Not done: a form-level [i] test of x ↦ −x; the coordinate function x on an open is not defined at the pin, and `_ofFunction` with H1's elliptic test covers the zero-form case.
- Red team: statements passed in `docs/sketches/holomorphic-form-pullback.redteam.md` (H3); the identity law is the verbatim text of required change 4 of `docs/sketches/holomorphic-form-chain-rule.redteam.md`; no separate pass.
- Timing: the module elaborates in about 15 to 18 s wall, imports included.
- Next: `holomorphic-form-pullback` (H4), `sheafifyLift` of `holomorphicDeRhamPresheafPullback`.
