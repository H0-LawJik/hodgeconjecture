# Red team: `elliptic-curve-cohomology`

Date: 2026-11-28. Branch `track/elliptic-curve-cohomology` at `bea0b7b`, one commit on `3e35821` (`pullback-singular-naturality` merged, current `main`). Issue #377, node C7 of `docs/notes/2026-11-27-t1-plan.md`. `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are identical on `main` and on the branch (upstream rev `2ead713`). Scratch: two files under `scratch-rt-ecc-7f3a/` in the worktree (a copy of the module with probes appended, and a copy with a local shortcut instance), run serially with `lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=500` against the branch build, deleted at the end of the pass. No `lake build` was run.

**Verdict: pass with changes.** The seven conjuncts of `elliptic_curve_cohomology` are the title's, and each is an exact statement about the fixed classes x₁ = `ellipticWindingOne`, x₂ = `ellipticWindingTwo`. The matrix x₁ ↦ −x₂, x₂ ↦ x₁ comes out of the kernel from `ellipticQuotientTorus_I_mul` (rot, not rot⁻¹), the CM identity `ellipticUniformization_I_mul` for the pinned `ellipticI`, `homeoWinding_pullback_of_comm_rot`, and Ψ naturality with sign +; the sign test excludes the rot⁻¹ value, and a probe excludes the other two candidates ±x₁. `ellipticPsi` has upstream's `rationalCohomologyLinearEquivSingularCohomology` body verbatim. The changes are records: a conventions row for this rung (including the sign Ψ(x₁ ∪ x₂) = −h^*(a₀ ⌣ a₁) that C8 inherits, checked in scratch), measured per-declaration kernel times in the gaps row, and one docstring sentence naming the upstream linear Ψ. No statement changes.

## Findings

1. **Against the literature (question 1).** `Silverman2009` ch. VI (locators unverified): E(ℂ) ≅ ℂ/Λ, a real 2-torus through (s, t) ↦ sω₁ + tω₂; `Hatcher2002` §3.2: H*(T²; ℚ) is the exterior algebra on two degree-1 generators dual to the two circle factors, so H¹ = ℚ², H² = ℚ·(a₀ ⌣ a₁). Multiplication by i on Λ = cℤ[i] in the basis (ω₁, ω₂) = (c, ic) is i(sc + t·ic) = −tc + s·ic, so the coordinate functions pull back as s ∘ [i] = −t, t ∘ [i] = s, and on the dual basis [i]^* x₁ = −x₂, [i]^* x₂ = x₁. Field by field:
   - x₁, x₂: `Cup.sheafWindingClass` of g₁ = θ ∘ pr₀ ∘ h, g₂ = θ ∘ pr₁ ∘ h, with Ψ xₖ = `homeoWinding h (k − 1)` (`rationalCohomology_sheafWindingClass_angleOne/Two`, rung `elliptic-curve-torus-data`), the transport of the coordinate classes a₀, a₁ along h = `ellipticTorusHomeo`. These are the literature's dual generators in the index order g₁ ↔ coordinate 0 ↔ ω₁.
   - Basis of H¹: `LinearIndependent ℚ ![x₁, x₂]` and `span = ⊤`, Mathlib's notions on upstream's `Module ℚ H^1(ellipticCurve; ℚ)` (`fieldCohomologyModule`). `finrank_ellipticH1 = 2` follows.
   - H²: `span ℚ {x₁ ∪ x₂} = ⊤` together with x₁ ∪ x₂ ≠ 0 (conjuncts 3 and 4), so H² is the line ℚ(x₁ ∪ x₂) exactly; `finrank_ellipticH2 = 1` via `finrank_cohomology_two_of_homeomorph` (2.choose 2). The cup is the ladder's sheaf cup `Cup.cup`; through Ψ it is the negative of the singular cup (finding 6, item g).
   - [i]^*: `Cup.pullbackCoh ellipticI 1`, the ladder's pullback on H¹(E; ℚ) (upstream has none); `ellipticI` is (x, y) ↦ (−x, iy), the normalized [i] of `Silverman2009` (row "Complex multiplication on E"). Both equalities and the square are exact; no scalar.
   The ledger title, the roadmap row and the Lean agree.

2. **Hypotheses satisfiable (question 2).** No hypotheses: every statement is closed, about `ellipticCurve`. The instance arguments of Ψ and of `rationalCohomologyAddEquivSingularCohomology_pullbackCoh` (`IsIntegral`, `Smooth`, `T2Space`, open paracompactness) resolve at E, the last through the file's local instance `ellipticCurve_openParacompactSpace` (rung `elliptic-curve-witness`), the pattern of the torus-data and cup-test files.

3. **Trivially true? (question 3).** No. H¹(E; ℚ) carries two linearly independent vectors, so each equality pins one vector of a 2-dimensional space. Attempts: (a) the statement holds for a trivial reason if `pullbackCoh ellipticI 1` were ±id or swapped x₁ and x₂; scratch `rtProbe_order_four` proves `[i]^* x₁ ≠ x₁ ∧ [i]^* x₁ ≠ −x₁` (from `LinearIndependent.pair_iff` and `ellipticWindingOne_ne_ellipticWindingTwo`, six lines), and the file's `pullbackCoh_ellipticI_windingOne_ne` excludes x₂. Of the four candidate values ±x₁, ±x₂ only −x₂ survives. (b) The short proofs (four to eight lines each) pass through Ψ naturality, `homeoWinding_pullback_of_comm_rot` and `rot_pullback_sq`; none reduces to a definitional unfolding, and no hypothesis is unused. No `ℕ∞`, no empty index (`Fin 2`, `Fin 1`), no definition unfolding to `True`.

4. **Interface (question 4).** Not an interface rung; no structure, no axiom.

5. **Checker (question 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`, exit 0. All 22 ledger declarations print `[Classical.choice, Quot.sound, propext]`; they are the declarations of those names in `HodgeLadder/Tests/EllipticCurveCohomology.lean`, imported from `HodgeLadder.lean`. The 23rd declaration is the anonymous local instance, rightly unlisted.

6. **Conventions (question 6).** Used, with dependence:
   - (a) basis (ω₁, ω₂) = (c, ic), Im(ω₂/ω₁) = 1 > 0, c real (row "Uniformization Φ of E"). Load-bearing for the matrix: (c, −ic) gives rot⁻¹ and x₁ ↦ x₂, x₂ ↦ −x₁. Not for the square, the bases or the dimensions.
   - (b) `rot x = ![-x 1, x 0]` (row "Winding-class pullback and the rotation of T²"). Load-bearing for the matrix, through `ellipticQuotientTorus_I_mul`.
   - (c) θ = exp(+2πi x) (row "Torus data on E"). Not load-bearing: the conjugate negates both x₁ and x₂, and every relation of the rung is homogeneous linear in them. The docstring's "No 2πi enters" is correct.
   - (d) index order g₁ ↔ coordinate 0 ↔ ω₁. Load-bearing: relabeling x₁ ↔ x₂ turns the matrix into y₁ ↦ y₂, y₂ ↦ −y₁. The file uses the order of `homeoWinding`, which is the order `prodTorusHomeo` and `homeoWinding_prodTorusHomeo_castAdd` give C8 (first factor first).
   - (e) `ellipticI` = [i], not [−i] = [i]³ (row "Complex multiplication on E"). Load-bearing for the matrix; [i]³ gives the rot⁻¹ matrix. `ellipticUniformization_I_mul` fixes it (false for [i]³, `ellipticUniformization_I_mul_ne_inv`).
   - (f) Ψ naturality with sign + (`rationalCohomologyAddEquivSingularCohomology_pullbackCoh`, rung `pullback-singular-naturality`). Load-bearing for the matrix: a sign ε in naturality would multiply it by ε. The square is ε-independent.
   - (g) Ψ on cups, Ψ(x ∪ y) = (−1)^{pq} Ψx ⌣ Ψy (`cup_singular_comparison'`). Enters the rung only through `elliptic_cup_ne_zero`, which is sign-insensitive. Scratch `rtProbe_psi_cup` checks `Ψ (x₁ ∪ x₂) = −homeoCup ellipticTorusHomeo ⟨(0, 1), _⟩`, i.e. the sheaf generator of H² corresponds to −h^*(a₀ ⌣ a₁). C8 and any orientation or degree statement on H²(E) inherit this sign; no row records it.
   - (h) contravariance: `pullbackCoh ellipticI 1` is the pullback along `ellipticI : ellipticCurve ⟶ ellipticCurve`, and `pointMap ellipticI` is `Point.continuousMap ellipticI`, the form of the CM conjunct; read from source.
   Rows 50, 87 and 88 name C7 as a consumer; no row lists the rung's own declarations or item (g). Required change 1.

7. **Equality first (question 7).** `pullbackCoh_ellipticI_windingOne`, `_windingTwo` and `_sq` are identities, proved exactly (equalities in H¹(E; ℚ), sign in the docstring and in the module's "Sign" section). The basis statements are equalities of submodules with ⊤. The rung is itself the identity the plan names; the inclusion-free form needs no further rung.

7b. **Non-vacuity.** Smallest test that fails for a degenerate statement: `HodgeLadder.Tests.pullbackCoh_ellipticI_windingOne_ne` (`pullbackCoh ellipticI 1 ellipticWindingOne ≠ ellipticWindingTwo`, false for the rot⁻¹ convention and for H¹ = 0); present and checked. The companion `ellipticWindingOne_ne_ellipticWindingTwo` fails if x₁ = x₂. Probe `rtProbe_order_four` (finding 3) is optional change O1.

8. **Pin drift (question 8).** None: the branch was checked at the current pin, and the pin files match `main`.

9. **Attack (2): `ellipticPsi` against upstream's linear Ψ.** Upstream `Other/AlgebraicGeometry/Cohomology/SingularComparison.lean:48` defines `rationalCohomologyLinearEquivSingularCohomology X n := (rationalCohomologyAddEquivSingularCohomology X n).toLinearEquiv (map_rat_smul (rationalCohomologyAddEquivSingularCohomology X n))`; `ellipticPsi n` is the same term at X = `ellipticCurve`. The instance arguments (`IsIntegral`, `Smooth`, `T2Space`, `ParacompactSpace`) are all `Prop`-valued classes, so any two instance terms agree by proof irrelevance, and the `Module ℚ` instances come from the same search on the same types. So `ellipticPsi n = rationalCohomologyLinearEquivSingularCohomology ellipticCurve n` holds by `rfl` (delta on both sides). I could not elaborate that `rfl`: `SingularComparison.olean` and its import `SingularCochainVanishing.olean` are absent from the shared package cache, and building them writes outside this pass's permissions. Scratch checked the weaker `⇑(ellipticPsi n) = ⇑(rationalCohomologyAddEquivSingularCohomology ellipticCurve n) := rfl` (5.7 s kernel). The reason given in the handoff stands, and `HodgeLadder/Hodge/RationalCohomologyFinite.lean` line 284 is precedent for the inline upgrade. A later rung that must meet upstream's linear Ψ by name (none of C8, D6, the Weil rungs does as planned) can add `ellipticPsi_eq_upstream : ellipticPsi n = rationalCohomologyLinearEquivSingularCohomology ellipticCurve n := rfl` in a file importing `Other.AlgebraicGeometry.Cohomology.SingularComparison` (two upstream files to build). The docstring should name the upstream def so a pin walk finds the shadow (required change 3).

10. **Attack (3): kernel time, the measured case.** Serial runs of a scratch copy of the module (probes excluded from the sums), `trace.profiler` kernel times per declaration, `_proof_k` auxiliaries summed into their parent, threshold 0.5 s; load average about 2 during the runs (one other process). Baseline, upstream instances only: 181.4 s kernel above threshold, 199 s wall with probes. With one line added after the paracompact instance, `local instance (priority := high) shortQ (n : ℕ) : Module ℚ (H^n(ellipticCurve; ℚ)) := AlgebraicGeometry.ComplexPoint.fieldCohomologyModule ℚ ellipticCurve n`, the file elaborates with no proof change, 107.9 s kernel (3.6 s of it the instance), 113 s wall.

    | declaration | baseline s | with `shortQ` s |
    |---|---|---|
    | `ellipticH2Basis` | 35.9 | 20.7 |
    | `ellipticPsi` | 35.2 | 25.9 |
    | `ellipticH1Basis` | 28.1 | 16.7 |
    | `coe_ellipticH2Basis` | 15.7 | 9.2 |
    | `coe_ellipticH1Basis` | 13.9 | 8.1 |
    | `elliptic_curve_cohomology` | 6.0 | 2.3 |
    | `pullbackCoh_ellipticI_windingOne_ne` | 5.4 | 2.4 |
    | `ellipticPsi_apply` | 5.4 | 2.3 |
    | `symm_homeoWinding_eq` | 4.9 | 2.5 |
    | `ellipticWindingOne_ne_ellipticWindingTwo` | 4.0 | 1.1 |
    | `span_ellipticH2` | 3.9 | 1.0 |
    | `finrank_ellipticH1` | 3.8 | 1.0 |
    | `span_ellipticH1` | 3.6 | 1.0 |
    | `linearIndependent_ellipticH1` | 3.6 | 1.1 |
    | `finrank_ellipticH2` | 3.6 | 1.0 |
    | `pullbackCoh_ellipticI_windingOne` | 2.5 | 2.3 |
    | `pullbackCoh_ellipticI_sq` | 2.3 | 2.3 |
    | `ellipticWindingOne`, `ellipticWindingTwo` | 1.3, 1.2 | 1.1, 1.1 |
    | `pullbackCoh_ellipticI_windingTwo` | 1.2 | 1.1 |
    | `shortQ` | n/a | 3.6 |
    | total above 0.5 s | 181.4 | 107.9 |

    `ellipticTorusHomeo_ellipticI` and `cohomologyMap_ellipticI_homeo` stay under 0.5 s kernel; elaboration, tactics and instance search total about 13 s (first baseline run, probes included). Reading: the five data declarations (`ellipticPsi`, the two bases, their `coe` lemmas) are 128.8 s of 181.4 s (71 %); the shortcut cuts them to 80.6 s and cuts the other 17 declarations from 52.6 s to 23.7 s; the three statements about `pullbackCoh` alone (`_windingOne`, `_windingTwo`, `_sq`, additive structure only) cost 1.1 s to 2.5 s with or without it. The residue in the data declarations sits in the `ℚ`-structure on singular `Cohomology ℚ Y n` and the additive structure of `Ext`, consistent with the gaps row's finding that the `Module` instance alone recovers part of the cost. Quotable: "a file-local shortcut `Module ℚ` instance on `H^n(ellipticCurve; ℚ)` takes the kernel time of `HodgeLadder.Tests.EllipticCurveCohomology` from 181 s to 108 s (−40 %) with no proof change; the data declarations remain the cost (81 s)". The shortcut is local to the file and leaves upstream elaboration untouched; it is a second instance on an upstream type, which the gaps row says needs a decision record first. This pass makes no recommendation beyond the numbers.

11. **Attack (4): ledger, gaps, roadmap, handoff.** The three added `depends_on` edges are used: `cup-odd-degree-test` (`elliptic_cup_ne_zero`), `elliptic-curve-uniformization` (`ellipticUniformization`, `ellipticUniformization_I_mul`), `elliptic-curve-cm` (`ellipticI`). The remaining direct uses reach the ledger transitively: `ellipticCurve_openParacompactSpace` (`elliptic-curve-witness`, via `cup-odd-degree-test` and `elliptic-curve-uniformization`), `Cup.sheafWindingClass` (`cup-odd-degree-transfer`, via `cup-odd-degree-test`), `cup_singular_comparison'` is used only in scratch. The ledger note matches the Lean. The roadmap row matches the ledger. The gaps row is in the right table (Known weaknesses) and its cause is right; its numbers ("19 of its 23 declarations at 3.8 s to 18.9 s each") reflect a run with a second build on the machine and split `_proof_k` auxiliaries from their parents; required change 2 gives the measured per-declaration figures. The handoff is accurate.

12. **Consumers.** C8 `elliptic-square-cohomology` names pr₁^*x₁, pr₁^*x₂, pr₂^*x₁, pr₂^*x₂: these are `pullbackCoh` of `ellipticWindingOne/Two`, and on the singular side `homeoWinding (prodTorusHomeo h h) (Fin.castAdd 2 i)` and `(Fin.natAdd 2 i)` through `homeoWinding_prodTorusHomeo_castAdd` and Ψ naturality, same index order. Its H² cups will carry the sign of finding 6 (g) per pair. D6 `elliptic-curve-h1-eigen` and the Weil rungs state through `pullbackCohLinear`/`deRhamPullback`; `pullbackCohLinear_apply` is `rfl`, so `pullbackCoh_ellipticI_sq` transfers at the cost of the `pullbackCohLinear` instance path (gaps row on the `Module ℚ` instance).

## Required changes

1. `docs/conventions.md`: add a row after "Torus data on E":

   `| Cohomology of E and the action of [i] | this repository, HodgeLadder.Tests.ellipticWindingOne, ellipticWindingTwo, ellipticPsi, ellipticH1Basis, ellipticH2Basis, ellipticTorusHomeo_ellipticI, pullbackCoh_ellipticI_windingOne, pullbackCoh_ellipticI_windingTwo, pullbackCoh_ellipticI_sq (HodgeLadder/Tests/EllipticCurveCohomology.lean, rung elliptic-curve-cohomology); HodgeLadder.Pullback.rationalCohomologyAddEquivSingularCohomology_pullbackCoh; HodgeLadder.Cup.cup_singular_comparison' | x₁ = sheafWindingClass of g₁, x₂ of g₂, with Ψ x₁ = homeoWinding h 0, Ψ x₂ = homeoWinding h 1 for h = ellipticTorusHomeo = Φ.symm.trans ψ; h ∘ ellipticI = rot ∘ h; ellipticI^* x₁ = −x₂, ellipticI^* x₂ = x₁, exact; H²(E; ℚ) = ℚ(x₁ ∪ x₂) with the sheaf cup, and Ψ(x₁ ∪ x₂) = −homeoCup h ⟨(0, 1), _⟩ = −h^*(a₀ ⌣ a₁) (the (−1)^{pq} of the cup comparison at p = q = 1); ellipticPsi is upstream's rationalCohomologyLinearEquivSingularCohomology term at ellipticCurve | the matrix depends on (ω₁, ω₂) = (c, ic) (row "Uniformization Φ of E"), on rot (row "Winding-class pullback and the rotation of T²"), on the index order g₁ ↔ coordinate 0 (row "Torus data on E"), on ellipticI = [i] and not [i]³ (row "Complex multiplication on E") and on the sign + of Ψ naturality; for (c, −ic), [i]³ or a relabeling it becomes x₁ ↦ x₂, x₂ ↦ −x₁; θ versus its conjugate negates x₁ and x₂ and leaves it unchanged; (ellipticI^*)² = −1, the bases and the dimensions depend on none of these; the sign of Ψ(x₁ ∪ x₂) against h^*(a₀ ⌣ a₁) is load-bearing for any orientation, degree or coefficient statement on H²(E) and for the H² cups of elliptic-square-cohomology | checked at the pin: pullbackCoh_ellipticI_windingOne_ne excludes the rot⁻¹ value, [i]^* x₁ ∉ {x₁, −x₁} and Ψ(x₁ ∪ x₂) = −homeoCup h ⟨(0, 1), _⟩ elaborated in scratch (red team 2026-11-28, elliptic-curve-cohomology) |`

2. `docs/gaps.md`, the row starting `` | `HodgeLadder.Tests.EllipticCurveCohomology` ``: replace its first cell with:

   `` `HodgeLadder.Tests.EllipticCurveCohomology` (rung `elliptic-curve-cohomology`) takes 181 s of kernel type checking (declarations above 0.5 s, `_proof_k` summed into their parent; serial `trace.profiler`, red team 2026-11-28): the data declarations `ellipticH2Basis` 35.9 s, `ellipticPsi` 35.2 s, `ellipticH1Basis` 28.1 s, `coe_ellipticH2Basis` 15.7 s, `coe_ellipticH1Basis` 13.9 s (129 s together); the linear-algebra statements 3.6 s to 6.0 s each; the three `pullbackCoh` statements 1.2 s to 2.5 s; elaboration, tactics and instance search about 13 s. Same cause as the row on upstream's `Module ℚ` instance on `H^n(X; ℚ)`: the types name `H^1(ellipticCurve; ℚ)` with its `ℚ`-structure (`LinearIndependent`, `Submodule.span`, `finrank`, `Module.Basis`, the linear `Ψ`). A file-local `local instance (priority := high) shortQ (n : ℕ) : Module ℚ (H^n(ellipticCurve; ℚ)) := AlgebraicGeometry.ComplexPoint.fieldCohomologyModule ℚ ellipticCurve n` elaborates the file with no proof change at 108 s (the instance 3.6 s, the data declarations 81 s, the statements 1.0 s to 2.5 s each), scratch only. The statements use `pullbackCoh`, not `pullbackCohLinear`. A leaf; accepted ``

3. `HodgeLadder/Tests/EllipticCurveCohomology.lean`, docstring of `ellipticPsi`: replace it with:

   `` /-- Upstream's comparison `Ψ : Hⁿ(E; ℚ) → Hⁿ(E(ℂ); ℚ)` as a `ℚ`-linear equivalence: an additive
   map between `ℚ`-vector spaces is `ℚ`-linear (`map_rat_smul`). The term is upstream's
   `rationalCohomologyLinearEquivSingularCohomology ellipticCurve n` (library `Other`,
   `SingularComparison.lean`), restated because that module is unbuilt in the package cache; the
   two agree by `rfl`. -/ ``

4. `ledger/ladder.json`, rung `elliptic-curve-cohomology`, `note`: append ` Red team 2026-11-28: docs/sketches/elliptic-curve-cohomology.redteam.md, pass with changes; Ψ(x₁ ∪ x₂) = −h^*(a₀ ⌣ a₁) for C8 (conventions row "Cohomology of E and the action of [i]").`

## Optional changes

- O1. Add the scratch probe `rtProbe_order_four` to the file as a test (5.3 s kernel baseline): `[i]^* x₁ ≠ x₁ ∧ [i]^* x₁ ≠ −x₁`, proved by `rw [pullbackCoh_ellipticI_windingOne]`, `LinearIndependent.pair_iff` at (1, 1) for the first, `neg_injective` and `ellipticWindingOne_ne_ellipticWindingTwo` for the second.
- O2. Add the scratch probe as a lemma for C8 (1.2 s kernel), text that elaborated against the branch build:

  ```lean
  theorem rationalCohomology_cup_ellipticWinding :
      rationalCohomologyAddEquivSingularCohomology ellipticCurve 2
          (cup ellipticWindingOne ellipticWindingTwo 2 rfl) =
        -Torus.homeoCup ellipticTorusHomeo ⟨(0, 1), by decide⟩ := by
    rw [cup_singular_comparison' ellipticCurve (p := 1) (q := 1) (n := 2) ellipticWindingOne
        ellipticWindingTwo rfl, rationalCohomology_sheafWindingClass_angleOne,
      rationalCohomology_sheafWindingClass_angleTwo, Torus.homeoCup]
    simp
  ```
