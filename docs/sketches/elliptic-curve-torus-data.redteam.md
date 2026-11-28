# Red team: `elliptic-curve-torus-data`

Date: 2026-11-28. Branch `track/elliptic-curve-torus-data` at `de31cbb`, one commit on `f1dff15` (`elliptic-curve-uniformization` merged). Issue #370, node C4 of `docs/notes/2026-11-27-t1-plan.md`. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are identical on `main` (`18ef3b3`) and on the branch. Scratch: one file under `scratch-rt-c4/` in the worktree, run with `lake env lean` against the branch build, deleted at the end of the pass.

**Verdict: pass with changes.** The six conjuncts of `elliptic_curve_torus_data` are, term for term, the hypotheses `hT₁ hT₂ hg₁ hg₂ h₁ h₂` of `HodgeLadder.Cup.torusEval_cup_sheafWinding`: the rung's declarations pass to `cup_sheafWinding_ne_zero` with no conversion. The orientation is exp(+2πi s), fixed by the definitions (Mathlib's `AddCircle.toCircle`) and by `ellipticAngleOne_mk` against the basis (c, ic). With these declarations both consumers close in scratch: `cup-odd-degree-test` in three lines and `elliptic-curve-hodge-filtration-proper` in ten. The changes are documentation: the gaps row for `unitAngle` omits that Mathlib's `fourier 1` and the repository's `Torus.coordChar` already give the same function, and no conventions row records the torus data on E.

## Findings

1. **Against the literature (question 1).** `Silverman2009` ch. VI (locators unverified): E(ℂ) ≅ ℂ/Λ by z ↦ [℘(z) : ℘′(z) : 1] (normalized here to the cubic y²z = x³ − xz², rung `elliptic-curve-uniformization`), and ℂ/Λ ≅ ℝ²/ℤ² by the coordinates of z in a basis (ω₁, ω₂); the two angle functions are exp(2πi s), exp(2πi t) of those coordinates. Field by field:
   - T: `ellipticTorusMap p = Φ (ψ.symm ![↑p.1, ↑p.2])`, and `ellipticTorusMap_apply` gives `Φ (mk (s * c + t * (I * c)))`, the parametrization (s, t) ↦ sω₁ + tω₂ for (ω₁, ω₂) = (c, ic). Exact.
   - Period: `ellipticTorusMap_one_left/right` from `AddCircle.coe_period`, (1 : ℝ/ℤ) = 0. Exact.
   - gₖ: `unitAngle ∘ eval k ∘ ψ ∘ Φ.symm`. `ellipticAngleOne_mk : g₁ (Φ (mk z)) = exp (2πi · Re z / c)`, `ellipticAngleTwo_mk` with Im z / c: the coordinates of z in the basis (c, ic) for real c > 0. These two lemmas tie gₖ to the lattice independently of T, so the rung has no slack in the choice of g.
   - gₖ ∘ T: `ellipticAngleOne_torusMap : g₁ (T p) = Complex.exp (twoPiI * (p.1 : ℂ))`, with `twoPiI` the port's reducible `ChernWinding.twoPiI = 2 * ↑π * I` (`#print` in scratch), the same constant the transfer theorem's `h₁` names. Exact, no scalar.

2. **Hypotheses satisfiable (question 2).** The rung is an existence statement with explicit witnesses, so its only hypotheses are the instance arguments of the consumer. At E: `IsIntegral`, `Smooth`, `T2Space` resolve by instance search (`ellipticCurve_t2Space` is `inferInstance`); `∀ U : Opens (ComplexPoint ellipticCurve), ParacompactSpace U` does not resolve globally. The first scratch run failed at every consumer call with `failed to synthesize ... ParacompactSpace ↥U`; a `local instance : ∀ U, ParacompactSpace U := openParacompactSpace ellipticCurve` (the pattern of `HodgeLadder/Tests/CupComparison.lean`) fixes it. Any consumer file needs that line (findings 4 and 5).

3. **Trivially true? (question 3).** No. The conjunction forces T nonconstant and g₁ of winding number 1 along it, which through the transfer theorem forces H²(E; ℚ) ≠ 0; on a point (Spec ℂ) the same Prop is false, since g₁ ∘ T would be constant while exp(2πi s) is not. Scratch proved `ellipticTorusMap (1/2, 0) ≠ ellipticTorusMap (0, 0)` in four lines from `ellipticAngleOne_torusMap_half` (g₁ separates them, −1 ≠ 1). No hypothesis is unused; no definition unfolds to `True`; no ℕ∞ coercion; the index `Fin 2` is the honest one.

4. **Attack (1): orientation and the quarter tests.** The hypothesis `h₁` of `torusEval_cup_sheafWinding` reads `Complex.exp (twoPiI * (p.1 : ℂ))`; the rung supplies that exact term. A conjugate character exp(−2πi s) does not satisfy `h₁` (it is a different function), and the quarter test separates them: scratch proved `Complex.exp (-(twoPiI * ((1/4 : ℝ) : ℂ))) ≠ Complex.I` (value −i). The quarter tests are corollaries of `ellipticAngleOne_torusMap`, so they restate it at one point; the independent pin is `ellipticAngleOne_mk` (finding 1), which fixes the orientation against the lattice basis. Orientation of T against the complex structure: T(s, t) = Φ(sc + t·ic) and Im(ω₂/ω₁) = 1 > 0, so the (s, t) orientation of the torus cycle is the complex orientation of ℂ/Λ, the one under which ψ ∘ (·i) = rot ∘ ψ (row "Winding-class pullback and the rotation of T²"). The transfer value ⟨Ψ(x₁ ∪ x₂), T⟩ = −1 is computed from the hypotheses, so it holds at E exactly; scratch `elliptic_torusEval_cup` elaborates it (axioms `propext, Classical.choice, Quot.sound`).

5. **Attack (2): closure of `cup-odd-degree-test`.** Elaborated in scratch (axioms `propext, Classical.choice, Quot.sound`; `#check` reads `∃ x y, Cup.cup x y 2 ⋯ ≠ 0`):

   ```lean
   local instance : ∀ U : Opens (ComplexPoint ellipticCurve), ParacompactSpace U :=
     openParacompactSpace ellipticCurve

   theorem elliptic_exists_cup_ne_zero :
       ∃ x y : H^1(ellipticCurve; ℚ), Cup.cup x y 2 rfl ≠ 0 :=
     ⟨_, _, Cup.cup_sheafWinding_ne_zero ellipticTorusMap_one_left ellipticTorusMap_one_right
       ellipticAngleOne ellipticAngleTwo ellipticAngleOne_ne_zero ellipticAngleTwo_ne_zero
       ellipticAngleOne_torusMap ellipticAngleTwo_torusMap⟩
   ```

   with `open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace ChernWinding HodgeLadder HodgeLadder.Tests HodgeLadder.Weierstrass` and imports `HodgeLadder.Tests.EllipticCurveTorusData`, `HodgeLadder.Tests.EllipticCurveWitness`, `HodgeLadder.Cup.OddDegree`. The same pattern gives `elliptic_cup_swap_ne` (from `cup_sheafWinding_swap_ne`, x₂ ∪ x₁ ≠ x₁ ∪ x₂) and `elliptic_torusEval_cup` (value −1), both elaborated. The statement matches the posted title ("a nonzero product of two classes in H¹(X; ℚ), on a curve of positive genus"), in the form of the companion `gm2_exists_cup_ne_zero`. The Lean text does not name the genus; it implies H¹(E; ℚ) ≠ 0, which for a smooth projective curve is the positive-genus condition, and E is projective by the checked `isProjective_ellipticCurve`. That rung's `depends_on` omits `cup-odd-degree-transfer`, which the proof uses (optional change O3).

6. **Attack (3): route to `elliptic-curve-hodge-filtration-proper`.** The comparison exists and is checked: `fieldToDeRhamCohomology_cup` (rung `de-rham-cup-exact`, ι(α ∪ β) = deRhamCup (ι α) (ι β), exact, no sign) and `fieldToDeRhamCohomology_rat_injective` (rung `de-rham-injective`). With `dim_ellipticCurve` (rung `elliptic-curve-witness`), the composition closes in scratch (axioms `propext, Classical.choice, Quot.sound`), same opens, imports plus `HodgeLadder.Hodge.CurveHodgeFiltrationProper`, `HodgeLadder.Hodge.DeRhamCup`, `HodgeLadder.Hodge.DeRhamInjective`, and the local instance of finding 5:

   ```lean
   theorem elliptic_hodgeFiltration_one_one_ne_top : F^1 H_dR^1(ellipticCurve) ≠ ⊤ := by
     refine hodgeFiltration_one_one_ne_top_of_cup ellipticCurve dim_ellipticCurve
       (fieldToDeRhamCohomology ℚ ellipticCurve 1
         (Cup.sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero))
       (fieldToDeRhamCohomology ℚ ellipticCurve 1
         (Cup.sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero)) ?_
     intro h
     have hc := fieldToDeRhamCohomology_cup ellipticCurve (a := 1) (b := 1) (n := 2) rfl
       (Cup.sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero)
       (Cup.sheafWindingClass ellipticCurve ellipticAngleTwo ellipticAngleTwo_ne_zero)
     exact Cup.cup_sheafWinding_ne_zero ellipticTorusMap_one_left ellipticTorusMap_one_right
       ellipticAngleOne ellipticAngleTwo ellipticAngleOne_ne_zero ellipticAngleTwo_ne_zero
       ellipticAngleOne_torusMap ellipticAngleTwo_torusMap
       (fieldToDeRhamCohomology_rat_injective ellipticCurve 2
         ((hc.trans h).trans (map_zero _).symm))
   ```

   So `elliptic-curve-hodge-filtration-proper` is a short composition now. Its ledger `depends_on` lists `curve-hodge-filtration-proper`, `elliptic-curve-torus-data`, `cup-odd-degree-transfer`, `de-rham-cup-exact`; the proof also uses `de-rham-injective` and `elliptic-curve-witness` (`dim_ellipticCurve`), which are missing (optional change O3). No sign enters: the hypothesis of `hodgeFiltration_one_one_ne_top_of_cup` is a nonvanishing one.

7. **Attack (4): the `unitAngle` gaps row.** Layer 48 is right (`python3 tools/pinwalk.py` lists the three names at layer 48 in `HodgeLadder.Tests.EllipticCurveTorusData`). The "Why local" text is incomplete. Mathlib at the pin has the exact ℂ-valued object, `fourier 1 : C(AddCircle T, ℂ)` (`Mathlib/Analysis/Fourier/AddCircle.lean`), with `fourier_one : fourier 1 x = toCircle x` and `fourier_coe_apply : fourier n x = exp (2πi n x / T)`. Scratch: `theorem unitAngle_eq_fourier_one : unitAngle = fourier 1 := by ext x; exact fourier_one.symm` elaborates; `rfl` fails (`1 • x` against `x`). The repository also has `HodgeLadder.Torus.coordChar` (`HodgeLadder/Torus/Winding/Duality.lean`), and scratch proves `ellipticAngleOne = (Torus.coordChar 0).comp (Φ.symm.trans ψ)` and the same for `ellipticAngleTwo` at index 1 by `rfl`. The row stays justified (a named form whose `_coe` lemma reads in `twoPiI`, so it matches `h₁` syntactically), but a pin bump that walks the Fourier area needs the clash named. Required change 1.

8. **Bridge to `elliptic-curve-cohomology` (C7).** C7's note reads x₁, x₂ as `homeoWinding h 0`, `homeoWinding h 1` for h = Φ.symm.trans ψ; the cup tests read `sheafWindingClass` of gₖ. Scratch closes the bridge: `Ψ (sheafWindingClass ellipticCurve ellipticAngleOne _) = Torus.homeoWinding (Φ.symm.trans ψ) 0` by `simp only [Cup.sheafWindingClass, AddEquiv.apply_symm_apply]; rfl`. So C4 and C7 name the same classes, with the same index order (g₁ ↔ index 0). Optional change O2 records it in the file.

9. **Checker (question 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`, exit 0. All 17 ledger declarations print `[Classical.choice, Quot.sound, propext]`; they are the ones the ledger means (same names, module `HodgeLadder.Tests.EllipticCurveTorusData`, imported from `HodgeLadder.lean` line 297).

10. **Interface (question 4).** Not an interface rung; no structure, no axiom.

11. **Conventions (question 6).** Used: (a) θ(x) = exp(+2πi x) on ℝ/ℤ (Mathlib `AddCircle.toCircle`, row "Circle coordinate and the two-arc cover"); (b) `twoPiI = 2πi` (port); (c) ψ(mk z) = (Re z / c, Im z / c) for (ω₁, ω₂) = (c, ic) (row "Winding-class pullback and the rotation of T²"); (d) the index order g₁ ↔ coordinate 0 ↔ ω₁; (e) the orientation of T against the complex orientation (finding 4). The rung's equalities depend on (a) to (c): the conjugate θ fails `h₁`. The consumers' nonvanishing results depend on none of them; the value −1 of `elliptic_torusEval_cup` depends on (d) (swapping g₁ and g₂ gives +1, `torusEval_cup_sheafWinding_swap`) and on the rows "Torus cycle and winding classes" and "Sheaf–singular comparison Ψ". No row records (d), (e) or the definitions of this rung. Required change 2.

12. **Equality first (question 7).** The rung is a construction with four exact identities (`ellipticTorusMap_apply`, `ellipticAngle{One,Two}_mk`, `ellipticAngle{One,Two}_torusMap`), each proved on the nose with no scalar.

13. **Non-vacuity (question 7b).** Smallest test that fails if T or g were degenerate: `HodgeLadder.Tests.ellipticAngleOne_torusMap_half` (g₁(T(1/2, 0)) = −1; with T constant it would contradict `ellipticAngleOne_torusMap` at s = 0). It exists and is checked. Downstream, `elliptic_torusEval_cup` (finding 5) is the test that would fail if the cup on H¹(E; ℚ) were zero; it belongs to `cup-odd-degree-test`.

14. **Pin drift (question 8).** None: the pins on the branch and on `main` are identical, and the rung was checked at that pin. `main` has two commits past the branch base (`d47cf25`, `18ef3b3`) that touch `ledger/ladder.json` and `docs/roadmap.md`; the merge needs a ledger merge and no Lean change.

## Required changes

1. `docs/gaps.md`, the row starting `` | `HodgeLadder.Tests.unitAngle` ``: replace its "Why local" cell with: `Mathlib at the pin has the same function as fourier 1 : C(AddCircle T, ℂ) (Analysis/Fourier/AddCircle.lean; fourier_one, fourier_coe_apply with 2πi n x / T), equal to unitAngle by ext and fourier_one (not rfl), and this repository has Torus.coordChar (unitAngle on coordinate i, rfl); the named form whose _coe lemma reads in the port's twoPiI is what cup-odd-degree-transfer's h₁, h₂ match syntactically; rung elliptic-curve-torus-data`. Add `Analysis/Fourier/AddCircle.lean` to the Topology section's "Diff at a bump" list.

2. `docs/conventions.md`: add a row after "Uniformization Φ of E":

   `| Torus data on E | this repository, HodgeLadder.Tests.unitAngle, ellipticCoord, ellipticTorusMap, ellipticAngleOne, ellipticAngleTwo (HodgeLadder/Tests/EllipticCurveTorusData.lean, rung elliptic-curve-torus-data); Mathlib AddCircle.toCircle, fourier | θ(x) = exp(+2πi x) on ℝ/ℤ with 2πi = ChernWinding.twoPiI; T(s, t) = Φ(ψ⁻¹(s, t)) = Φ(mk(sc + t·ic)), (ω₁, ω₂) = (c, ic); g₁ = θ ∘ pr₀ ∘ ψ ∘ Φ⁻¹, g₂ = θ ∘ pr₁ ∘ ψ ∘ Φ⁻¹, so g₁(Φ(mk z)) = exp(2πi Re z / c), g₂(Φ(mk z)) = exp(2πi Im z / c); index order g₁ ↔ coordinate 0 ↔ ω₁, the one of homeoWinding (Φ.symm.trans ψ) 0 (rfl); the (s, t) orientation of T is the complex orientation of ℂ/Λ (Im(ω₂/ω₁) = 1 > 0) | the identities gₖ ∘ T = exp(2πi ·) (the conjugate θ fails h₁ of torusEval_cup_sheafWinding; quarter tests give i against −i); the value ⟨Ψ(x₁ ∪ x₂), T⟩ = −1 at E depends on the index order (swap gives +1) and the rows "Torus cycle and winding classes", "Sheaf–singular comparison Ψ"; none for the nonvanishing of x₁ ∪ x₂ or F¹H¹_dR(E) ≠ ⊤ | checked at the pin (red team 2026-11-28, elliptic-curve-torus-data: conjugate quarter value −i ≠ i, closures of cup-odd-degree-test and elliptic-curve-hodge-filtration-proper and the coordChar bridge elaborated in scratch) |`

## Optional changes

- O1. In `HodgeLadder/Tests/EllipticCurveTorusData.lean`, after `unitAngle_ne_zero`, add (needs `public import Mathlib.Analysis.Fourier.AddCircle`):
  ```lean
  /-- `θ` is Mathlib's `fourier 1` on `ℝ / ℤ`. -/
  theorem unitAngle_eq_fourier_one : unitAngle = fourier 1 := by
    ext x; exact fourier_one.symm
  ```
- O2. Add the bridge of finding 8 where C7 is proved (or here, with `public import HodgeLadder.Torus.Singular.Pullback`): `ellipticAngleOne = (Torus.coordChar 0).comp (ellipticUniformization.symm.trans ellipticQuotientTorus : C(TopCat.of (ComplexPoint ellipticCurve), Torus.torus 2))` by `rfl`, the same at index 1, and `rationalCohomologyAddEquivSingularCohomology ellipticCurve 1 (Cup.sheafWindingClass ellipticCurve ellipticAngleOne ellipticAngleOne_ne_zero) = Torus.homeoWinding (ellipticUniformization.symm.trans ellipticQuotientTorus) 0` by `simp only [Cup.sheafWindingClass, AddEquiv.apply_symm_apply]; rfl`. The equivalence must be a `noncomputable` definition if named.
- O3. Ledger, for the consumers when they are proved: `cup-odd-degree-test` adds `cup-odd-degree-transfer` to `depends_on` and drops the sentence `This rung stays open: no curve of positive genus or abelian surface exists at the pin with the torus data cup-odd-degree-transfer asks for.` (stale once this rung merges); `elliptic-curve-hodge-filtration-proper` adds `de-rham-injective` and `elliptic-curve-witness` to `depends_on`. Both closures are in findings 5 and 6, each needing the local paracompactness instance of finding 2.
