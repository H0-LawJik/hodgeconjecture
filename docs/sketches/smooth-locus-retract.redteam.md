# Red team: `smooth-locus-retract` (ST2 of `smooth-tied-charts`, checked-rung pass)

Verdict: **pass with changes** (three changes, listed at the end with exact text; one declaration is added next to the posted one, and no statement is weakened).

Candidate: WIP commit `d4982c4` on `track/smooth-locus-retract`, module `HodgeLadder/General/SmoothLocusRetract.lean` (62 lines, imports `Mathlib.AlgebraicGeometry.Morphisms.Smooth` only), declarations `HodgeLadder.formallySmooth_of_retract` and `HodgeLadder.mem_smoothLocus_of_retract`. Upstream pin `2ead713` (the pin in `lakefile.toml`). Short pass, 2026-11-28. Probes in a scratch directory inside the worktree, deleted at the end of the pass.

## Findings

1. **Literature statement (item 1).** The posted statement is the standard fact that smoothness at a point descends along a retraction: if σ : Z → Z′ is a section of q : Z′ → Z over B and Z′ → B is smooth at σ(a), then Z → B is smooth at a. On stalks, 𝒪_{Z,a} is a retract of 𝒪_{Z′,σ a} as 𝒪_{B,f a}-algebras, and formal smoothness passes to retracts by the lifting property [`Stacks`, formally smooth ring maps; tag unverified; the sketch's own record of this argument reads "no locator, unverified"]. Field by field:

   | Mathematics | Lean |
   |---|---|
   | morphisms f : Z → B, q : Z′ → Z, a section σ of q, q ∘ σ = id_Z | `f : Z ⟶ B`, `q : Z' ⟶ Z`, `σ : Z ⟶ Z'`, `hσ : σ ≫ q = 𝟙 Z` (diagrammatic order: σ first, then q, so q ∘ σ = id) |
   | f and q ∘ f locally of finite presentation (part of "smooth at a point") | `[LocallyOfFinitePresentation f]`, `[LocallyOfFinitePresentation (q ≫ f)]` |
   | Z′ → B smooth at σ(a) | `ha : σ a ∈ (q ≫ f).smoothLocus` |
   | Z → B smooth at a | `a ∈ f.smoothLocus` |

   Mathlib's definition at the pin (`Mathlib/AlgebraicGeometry/Morphisms/Smooth.lean:300`): `Scheme.Hom.smoothLocus f [LocallyOfFinitePresentation f] : X.Opens := ⟨{ x | (f.stalkMap x).hom.FormallySmooth }, f.isOpen_smoothLocus⟩`, with `mem_smoothLocus` by `.rfl`. `RingHom.FormallySmooth f` is `Algebra.FormallySmooth R S` for `f.toAlgebra` (`RingTheory/RingHom/Smooth.lean:31`). So "a ∈ f.smoothLocus" is exactly formal smoothness of the stalk map with local finite presentation as a standing instance, which is smoothness at a point. The two instance arguments are used only to form the two smooth loci; the proof body leaves them unused, which is correct, since `smoothLocus` needs them to elaborate and the retract argument needs nothing more. Upstream's Z_sing is `(cycleComponentSingularAnalyticClosedFiltration X x 0).compl`, which the red team of `smooth-tied-charts` (finding 1) unfolded by `rfl` to the complement of the complex points over `cycleComponentι '' (smoothLocus (cycleComponentι ≫ X.hom))ᶜ`; the rung speaks about that same `smoothLocus`.

   The ring lemma `formallySmooth_of_retract (g : R →+* A) (i : A →+* B) (r : B →+* A) (h : r.comp i = RingHom.id A) (H : (i.comp g).FormallySmooth) : g.FormallySmooth` is the retract principle in the right direction: A is an R-algebra retract of B (r is R-linear for the structure i ∘ g because r ∘ i ∘ g = g), and a square-zero lifting problem for A is solved by lifting φ ∘ r through B and composing with i. The proof follows exactly this route (`of_comp_surjective`, `comp_surjective`, `hri`). The stalk-level application takes `i = q.stalkMap (σ a)` and `r = σ.stalkMap a ≫ stalkCongr`, with `r ∘ i = id` from `stalkMap_comp`, `stalkMap_congr_hom` at `hσ`, `stalkMap_id` and `stalkSpecializes_comp`, `stalkSpecializes_refl`. Direction checked: `ha` after `stalkMap_comp` reads `(q.stalkMap (σ a) ∘ f.stalkMap (q (σ a))).FormallySmooth`, the hypothesis `H` with `g = f.stalkMap (q (σ a))`, and the goal after `rw [← e]` is `g.FormallySmooth`. Correct.

2. **Hypotheses satisfiable (item 2).** Trivially by the identity retract (`q = σ = 𝟙 Z`, `ha` from the conclusion; closed in scratch in one line). Non-identity, at the ring level: `formallySmooth_of_retract (RingHom.id ℂ) Polynomial.C (Polynomial.evalRingHom 0) (by ext; simp) H` with `H` from `RingHom.formallySmooth_algebraMap` and the polynomial instance; closed in scratch at the pin in four lines. At the scheme level the consumer ST3 supplies the hypotheses with Z′ the cycle component of X ⨯ Y and σ = z ↦ (z, pr₂ y); see finding 4 for the instance arguments there.

3. **Trivial truth (item 3).** The conclusion is membership in an `Opens` defined by formal smoothness of a stalk map; it unfolds to no `True`, and no `ℕ∞` or index type is involved. Attempted to close the scheme statement in ten lines without the ring lemma (by `smoothLocus_eq_top`, `preimage_smoothLocus_eq`, which needs an open immersion, and by `subst` on `hσ`): each attempt fails, as it should: without the section, smoothness does not descend along an arbitrary q (the normalization ℙ¹ → Z of a nodal cubic Z is smooth over ℂ at both points over the node, and Z is singular there). The ring lemma cannot be closed by `inferInstance`: Mathlib at the pin has no retract instance or lemma for `Algebra.FormallySmooth`.

4. **The posted form does not elaborate at its consumer (attack 1).** At ST3 the natural instantiation is `f := cycleComponentι X.left x ≫ X.hom`, and upstream's hypothesis is stated on `cycleComponentι (X ⨯ Y).left x' ≫ (X ⨯ Y).hom`. Probe at the pin with `X Y : Over (Spec ℂ)`, integral, smooth, projective, `x`, `x'`, `q`, `σ`, `hσ`:
   - `LocallyOfFinitePresentation (cycleComponentι X.left x ≫ X.hom)` and `LocallyOfFinitePresentation (cycleComponentι (X ⨯ Y).left x' ≫ (X ⨯ Y).hom)`: both `inferInstance`.
   - `HodgeLadder.mem_smoothLocus_of_retract _ q σ hσ a ha` with `ha : σ a ∈ (q ≫ cycleComponentι X.left x ≫ X.hom).smoothLocus`: **fails**, `failed to synthesize LocallyOfFinitePresentation (q ≫ cycleComponentι X.left x ≫ X.hom)` (q is a lift between cycle components with no instance of its own), both at the instance argument and inside the type of `ha`.
   - A form with the composite named and an equation, `(g : Z' ⟶ B) [LocallyOfFinitePresentation g] (hg : q ≫ f = g) ... (ha : σ a ∈ g.smoothLocus)`, closes by `subst hg; exact mem_smoothLocus_of_retract f q σ hσ a ha`, and at the consumer shape with `hq : q ≫ cycleComponentι X.left x = cycleComponentι (X ⨯ Y).left x' ≫ (prod.fst : X ⨯ Y ⟶ X).left` it applies after `rw [← Category.assoc, hq, Category.assoc, Over.w]` (checked in scratch). ST6 (`fibre-class-pullback-iso`, σ the inverse lift) has the same shape. The posted declaration is correct and stays; the equation form is equivalent and is what both consumers can call. Change 1.

5. **Mathlib equivalents (attack 3).** `grep` at the pin over `RingTheory/Smooth/`, `RingTheory/RingHom/`, `RingTheory/Etale/` and `AlgebraicGeometry/Morphisms/Smooth.lean`: no retract lemma for formal smoothness or for `smoothLocus`. The neighbours are `Algebra.FormallySmooth.of_split` (a section of P → A modulo the square of the kernel; a different statement), `of_comp_surjective`, `comp_surjective`, `comp`, `of_isLocalization`, `RingHom.FormallySmooth.respectsIso` (line 60) and `Scheme.Hom.preimage_smoothLocus_eq` (open immersions only). `Module.Flat.of_retract` exists (used in `RingTheory/Smooth/Flat.lean:45`) for flatness, the analogous lemma one level down. Upstream and `port/` hold no formal-smoothness retract lemma (the `port/` retract lemmas concern homology and sheaf cohomology). The gaps row lists these neighbours correctly; all names in it exist at the pin.

6. **Checker (item 5).** `python3 tools/check.py --no-build` in the worktree: `ACCEPTED: all checks passed`. In scratch, `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both declarations. The ledger's `declarations` list names exactly these two, in the module the ledger names, imported from `HodgeLadder.lean`.

7. **Conventions (item 6).** No sign or normalization convention enters: the statement is a membership implication between Mathlib-defined opens. The order convention that matters is diagrammatic composition, `σ ≫ q = 𝟙 Z` meaning q ∘ σ = id; a reversed reading (`q ≫ σ = 𝟙 Z'`) would make Z′ a retract of Z, a different statement that the consumers do not need; the posted direction is the one ST3 and ST6 use. Row "Cycle components: scheme points, coheight, complex supports, smooth locus" of `docs/conventions.md` already records that Z_sing is the complement of Mathlib's `smoothLocus` of `cycleComponentι ≫ X.hom`, and row "Tied chart pair" lists `Scheme.Hom.smoothLocus` and `Algebra.FormallySmooth.of_comp_surjective` in its drift list. No new row is needed; no cited input carries a sign.

8. **Equality first (item 7).** The rung is an implication, equivalently the inclusion σ⁻¹((q ≫ f).smoothLocus) ⊆ f.smoothLocus. It is a step toward `fibre-class-pullback-prod` (pr₁^*[Z] = [pr₁⁻¹Z], exact) through ST3 `prod-fst-smooth-locus`, and toward `fibre-class-pullback-iso` through ST6; both rungs exist in the ledger, status `open`.

9. **Non-vacuity test (item 7b, attack 4).** The smallest test that would fail if the lemma were trivially true is its contrapositive at a singular point: for Z the cuspidal cubic with a the cusp, `a ∉ (cycleComponentι ≫ X.hom).smoothLocus` would give `σ a ∉ (q ≫ f).smoothLocus` on Z × ℙ¹. No such test exists at the pin, and none is cheap (red team of `smooth-tied-charts`, finding 7: about 300 lines for the cusp alone; `docs/gaps.md` Known weaknesses already records it for ST3). The ring-level non-identity instance of finding 2 is cheap and exercises the hypotheses, and its conclusion (ℂ formally smooth over ℂ) is known independently, so it adds no evidence beyond elaboration. A cheap non-trivial test would need a ring A with A not formally smooth known at the pin; `Algebra.FormallySmooth.iff_of_surjective` (which needs a surjective structure map) reduces ℂ[X] → ℂ[X] ⧸ (X²) to idempotence of (X²) in ℂ[X], which fails and is short, so the contrapositive "ℂ[X] ⧸ (X²) is a ℂ[X]-algebra retract of B ⇒ B is not formally smooth over ℂ[X]" is a possible test of about 30 lines (instance: B = (ℂ[X] ⧸ (X²))[Y], r evaluation at 0); the lemma's content is a five-line lifting argument whose direction finding 1 checks, so I record the test as optional (O1).

10. **Pin drift (item 8).** Checked against `2ead713`, the current pin; the module depends on Mathlib only, at the Mathlib revision upstream pins. No drift. Fragility for a pin walk: the last step uses `erw` over `stalkCongr_hom` and `stalkSpecializes_comp`; a change in those simp normal forms would break the build loudly, without changing truth.

11. **Ledger and gaps (attack 5).** Ledger entry: status `checked`, module and two declarations right, `depends_on` empty (correct, Mathlib only), contributors set. The note keeps the original posted text after the landing text, so it repeats "Sketch ST2; red team finding 5" and the size estimate; harmless. The gaps row sits at layer 0, which is right for a Mathlib-only import. Roadmap row updated. Neither names this verdict file (change 3).

## What I tried that failed

- Closing `mem_smoothLocus_of_retract` without the ring lemma: `smoothLocus_eq_top` needs `Smooth f`; `preimage_smoothLocus_eq` needs an open immersion; `subst hσ` is impossible (`σ ≫ q` is no variable).
- Applying the posted declaration at the consumer shape of ST3: instance failure on `LocallyOfFinitePresentation (q ≫ cycleComponentι X.left x ≫ X.hom)` (finding 4).
- A first ring-level probe without `Mathlib.Analysis.Complex.Basic` failed on `NonAssocSemiring ℂ` (import only; with the import it closes).

## Required changes

1. In `HodgeLadder/General/SmoothLocusRetract.lean`, after `mem_smoothLocus_of_retract`, add (closed in scratch at the pin):

   ```lean
   /-- **Smoothness at a point passes to a retract, composite named.** The form of
   `mem_smoothLocus_of_retract` for a morphism `g` equal to `q ≫ f`, so that a caller whose
   `q` carries no `LocallyOfFinitePresentation` instance can supply the smooth locus of `g`. -/
   theorem mem_smoothLocus_of_retract_of_comp_eq {Z Z' B : Scheme} (f : Z ⟶ B)
       [LocallyOfFinitePresentation f] (q : Z' ⟶ Z) (g : Z' ⟶ B)
       [LocallyOfFinitePresentation g] (hg : q ≫ f = g) (σ : Z ⟶ Z') (hσ : σ ≫ q = 𝟙 Z) (a : Z)
       (ha : σ a ∈ g.smoothLocus) : a ∈ f.smoothLocus := by
     subst hg
     exact mem_smoothLocus_of_retract f q σ hσ a ha
   ```

   and add to the module docstring's `Main results` the bullet
   "* `HodgeLadder.mem_smoothLocus_of_retract_of_comp_eq`: the same with the composite `q ≫ f` named as `g`, for callers whose `q` has no finite-presentation instance."

2. In `ledger/ladder.json`, rung `smooth-locus-retract`, append `"HodgeLadder.mem_smoothLocus_of_retract_of_comp_eq"` to `declarations`, and in `docs/gaps.md` extend the row's first cell with ", `HodgeLadder.mem_smoothLocus_of_retract_of_comp_eq` (the same with g = q ≫ f named, for callers such as `prod-fst-smooth-locus` whose q has no instance)".

3. In the ledger note of `smooth-locus-retract`, after "No test instance in the module; the consumer prod-fst-smooth-locus applies it." insert: "The posted form needs LocallyOfFinitePresentation (q ≫ f) by instance, which instance search does not find at the consumer (q a lift between cycle components); prod-fst-smooth-locus and fibre-class-pullback-iso call mem_smoothLocus_of_retract_of_comp_eq with g = cycleComponentι ≫ hom. Non-vacuity: a non-identity ring instance (ℂ → ℂ[X] → ℂ, evaluation at 0) elaborates; a scheme-level test reaching a singular point is the known weakness of prod-fst-smooth-locus. Red team pass with changes (docs/sketches/smooth-locus-retract.redteam.md)."

## Optional

- O1. A contrapositive test at the ring level: ℂ[X] ⧸ (X²) is not formally smooth over ℂ[X] (`Algebra.FormallySmooth.iff_of_surjective`, base map surjective, idempotence fails at (X²)), so no B formally smooth over ℂ[X] retracts onto it as a ℂ[X]-algebra; `formallySmooth_of_retract` gives the contrapositive at once. About 30 lines; it would be the first test of the retract direction on an object that is not formally smooth.
