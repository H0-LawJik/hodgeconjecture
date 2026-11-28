# hodgeconjecture: project instructions

A public ladder of Lean 4 proofs about the Hodge conjecture, built by humans and coding agents. The conjecture and its standard variants are stated upstream in `Paul-Lez/HodgeConjecture`, which this repository imports at a pinned commit; every result here is a Lean declaration about those statements that the pinned toolchain accepts. Nothing else counts as progress. This file is the operating manual for any agent or person working in the tree.

## What this repo is

A proof repository with a thin Python harness around it. There is one library (`HodgeLadder/`), one upstream dependency holding the statements of record (`HodgeConjecture`, from `Paul-Lez/HodgeConjecture`), one checker (`tools/check.py`), one ledger (`ledger/ladder.json`) and the documents that explain them. Quality is measured by the checker exiting 0 on `main` and by the ledger telling the truth about what is checked and what is open.

## Boundaries

- **Public.** Everything in this repository is public. Do not add credentials, private paths, personal email addresses, or references to other private projects. Commit with the GitHub noreply address (set per-repo in `.git/config`).
- **Lean first.** A claim becomes a result only when it is a sorry-free Lean declaration that `tools/check.py` accepts with the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Prose, sketches and Python prove nothing here; they organize the search.
- **Statements of record are upstream.** Do not restate the conjecture or a variant that `Paul-Lez/HodgeConjecture` states; prove theorems whose types are those `Prop`s. No interface structures for missing objects (decision 0003). Do not add notation, instances or attributes that change how an upstream statement elaborates.
- **Local lemmas (decision 0011).** General lemmas the ladder needs are written and kept here; this repository does not open pull requests against Mathlib or `Paul-Lez/HodgeConjecture`. Use what Mathlib and upstream already have at the pin before writing a local copy, and list general local lemmas in `docs/gaps.md` "General lemmas kept local" so a pin bump can check them for clashes.
- **Equality first.** Aim at non-vacuous equalities (decision 0004). Inclusions are steps; identities between classes are proved exactly, with the sign in the docstring and in `docs/conventions.md`; "up to a nonzero scalar" does not discharge an identity rung.
- **Falsification.** Every checked rung gets a red-team pass covering vacuity, sign and normalization conventions (`docs/conventions.md`), and upstream definition drift between pins. Keep the October 2026 sign-error withdrawals (arXiv:2610.30976) in sight.
- **Harness-neutral corpus.** `AGENTS.md`, `CONTRIBUTING.md` and `docs/` are written for any agent or person. Claude-Code-specific detail stays in this file and in `.claude/` (per-developer settings are gitignored).
- **Scope.** The target is the statement in `docs/statement.md`. Formalizing foundations that Mathlib lacks (differential forms, de Rham cohomology, Kähler geometry) is in scope when the roadmap names it. Unrelated Mathlib contributions are not.

## Status

**2026-11-28 (E uniformized; cycle classes pull back along products; F¹H¹(E) ≠ ⊥).** Merged: the holomorphic-form chain on E, `de-rham-functions-surjective-zero` (#305), `elliptic-omega` (#306, ω = dx/y), `curve-one-form-class` (#313), `curve-hodge-filtration-section` (#319), `elliptic-curve-holomorphic-form` (#325, F¹H¹_dR(E) ≠ ⊥), `curve-hodge-filtration-proper` (#337); the Weierstrass chain, `rect-argument-principle` (#311), `lattice-fundamental-rectangle` (#310), `weierstrass-order-sum` (#317), `weierstrass-two-to-one` (#320), `weierstrass-lattice-i` (#335), then `elliptic-curve-uniformization` (#369, ℂ ⧸ cℤ[i] ≃ₜ E(ℂ) with Φ(iz) = [i]Φ(z)) from seven sub-rungs (#347 to #365) and `elliptic-quotient-torus` (#368); supported pullback, `supported-pullback-transport` (#307, R6) and its test (#318); cycle-class pullback, `fibre-class-pullback-charts` (#321), `holomorphic-adapted-chart` (#323), `fibre-class-pullback-p1p1` (#333), `cup-positive-degree-test` (#339), and track P of `smooth-tied-charts` (#338 to #371: pullback along both product projections and along isomorphisms, exact, sign +). No sign surprises; every red team passed with changes. **Next planned work:** `elliptic-curve-torus-data` (C4, in progress), then `elliptic-curve-hodge-filtration-proper` (F¹H¹_dR(E) ≠ ⊤) and `elliptic-curve-cohomology` (C7); `weil-surface-rank`; a group law on E for `weil-elliptic-square-grpobj`; track G of `smooth-tied-charts` deferred until a consumer needs a general smooth map.

**2026-11-28 (T1 reduced; the Weierstrass and holomorphic-form chains).** Merged: `weil-surface-reduction` (#293: rank 4 and the span of products give weilSpace ≤ Hdg¹ on any smooth projective integral A, hence T1 on every abelian surface from rank and span); for the uniformization of E, `period-pair-normalize` (#294, homogeneity of ℘ with weight 2, ℘′ 3, g₂ 4, g₃ 6, tests that separate each weight from its inverse), `rect-winding` (#295, 2πi counterclockwise), `weierstrass-surjective` (#297), `rect-periodic` (#298); for the holomorphic form on E, `elliptic-coordinate-functions` (#300, x, y, u, w as sections of upstream's 𝒪), `filtered-one-injective` (#302, S2b), `compact-holomorphic-locally-constant` (#303, S1); `supported-pullback-section` (#299, R4). No sign surprises. **Next planned work:** `supported-pullback-transport` (R6, red team), `rect-argument-principle` and `lattice-fundamental-rectangle` (red team), then `weierstrass-order-sum`; `de-rham-functions-surjective-zero` (S2a) and `elliptic-omega` (S5); `weil-surface-rank`; a group law on E for `weil-elliptic-square-grpobj`.

**2026-11-28 (T1 stated and reduced; the elliptic curve and E × E).** Merged: `singular-cochain-pullback` (#259), `supported-pair-named` (#268) and `supported-pullback-named` (#275), sub-rungs R1, R5, R3 of the supported-pullback transport; `elliptic-curve-smooth` (#262), `elliptic-curve-cm` (#263, [i](x, y) = (−x, iy), order four), `elliptic-curve-integral` with `elliptic-curve-witness` (#273), `elliptic-curve-points` (#282) for E : y²z = x³ − xz²; `segre-general` (#271, products of projective varieties are projective); `elliptic-square-witness` (#281, E × E with the Weil endomorphism [i] × [i]³); `circle-cylinder-homology` with `torus-homology-bound` (#264), `torus-singular-cohomology` (#266) and `winding-class-pullback` (#272): bases of H¹ and H² of the n-torus by winding classes, transported along Y ≃ₜ Tⁿ; `de-rham-pullback` (#265), `weil-space` (#269); `weil-surface-statement` (#277, T1 stated on upstream definitions, status stated). **Next planned work:** `weil-surface-reduction` (red team), `supported-pullback-section` (R4), then R6; `elliptic-curve-holomorphic-form` and the E(ℂ) uniformization chain; a group law on E for `weil-elliptic-square-grpobj`.

Keep this block to one paragraph per state change, newest first, and trim anything older than three entries into `docs/decisions/` or the git log.

## Files

| Path | Role |
|---|---|
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pins: upstream `Paul-Lez/HodgeConjecture` at an exact commit, and the Lean and Mathlib versions it pins (`v4.35.0-rc4`). Bump all of them together in one commit, after a red-team drift check. |
| `HodgeLadder.lean` | Library root. One `public import` per module. |
| `HodgeLadder/Basic.lean` | Namespace preamble and a toolchain smoke test. No content. |
| `HodgeLadder/General/{HomComplex,Homology,Ext,LocallyConstantSheaf,FreeAbelianTerminal,Codimension}.lean` | General lemmas kept local (decision 0011): Hom-complex composition, homology functors on cycles, `Ext` transport, the constant sheaf as locally constant functions, the generator of `ℤ[T]`, codimension-cycle facts. Rows in `docs/gaps.md`. |
| `HodgeLadder/Upstream/Statements.lean` | Rung `statements-consistent`: the upstream variants are instances of the upstream conjecture. |
| `HodgeLadder/CycleClass/Pins.lean` | Rung `cycle-class-pins`: `rfl` pins of each step of the upstream cycle-class and Hodge-class constructions; a change upstream breaks the build here. |
| `HodgeLadder/CycleClass/Statements.lean` | Rungs `known-half-statement`, `equality-reductions`: cycle classes are Hodge classes, the equality forms, and their equivalence with upstream inclusion plus known half. |
| `HodgeLadder/Tests/Witness.lean`, `HodgeLadder/Tests/CodimensionZero.lean` | Rung `nonvacuity-tests`: Spec ℂ satisfies the three hypotheses; the equality form holds non-vacuously in codimension zero (imports upstream's `Other` library). |
| `HodgeLadder/Lefschetz/OneOne.lean` | Rung `lefschetz-1-1`: `lefschetzOneOne_holds : LefschetzOneOne`, from the port. |
| `HodgeLadder/Hodge/{Conjugation,ZeroForms,FirstFiltration,ChernClasses}.lean` | Rung `chern-classes-are-hodge`: conjugation fixes rational classes; Ω⁰ ≅ 𝒪; F¹ = ker(H_dR → ℍ(𝒪)); rational c₁ and Cartier divisor classes are Hodge. |
| `port/LefschetzPort/`, `docs/port-lefschetz.md` | Staging library and log for the port of the upstream Lefschetz (1,1) stack to the current pin (rung `lefschetz-port`). A default target since part 9; holds the checked divisor–Chern identity (`hasDivisorClassOfCartierData`). |
| `docs/cycle-class.md` | How the cycle class is built at the pin, step by step, with the pins and upstream normalization theorems. |
| `.lake/packages/HodgeConjecture/` | Upstream source at the pin (statements of record). Read it; do not edit it. |
| `ledger/ladder.json` | Machine-readable status of every rung: `checked`, `stated`, `open`, `refuted`, `dead`. The website reads this file. |
| `tools/check.py` | The checker: `lake build`, sorry scan, `#print axioms` for every declaration a `checked`/`stated` rung names, ledger validation (statuses and kinds). Standard library only. |
| `tools/next.py` | Prints the prover brief for the next ready rung or a named one (`--all`, `--json`). The local equivalent of a "desk". |
| `.claude/agents/hodge-{orchestrator,thinker,red-team,prover,librarian}.md` | Claude Code subagent definitions, one per role in `docs/harness.md`. Convenience layer over `AGENTS.md`; the neutral file wins on conflict. |
| `.claude/skills/{prove-rung,post-rungs,red-team}/SKILL.md` | Session entry points: `/prove-rung <id>`, `/post-rungs`, `/red-team <id>`. |
| `AGENTS.md` | Instruction sheet for an outside coding agent: how to pick a rung, prove it, and submit it. |
| `CONTRIBUTING.md` | Rules for pull requests, human or agent. |
| `docs/problem.md` | The complete picture: statement, variants and their status, known cases by degree and class, reductions, obstructions, approaches, what it means for the ladder. Every claim keyed to `docs/references.md`. |
| `docs/strategy.md` | What we attack and in what order: milestones M0 to M5, fronts with kill criteria, the words we use in public. |
| `docs/harness.md` | How a session runs: roles, where prompts live, rung lifecycle, interface-first pattern, gates, budgets. |
| `docs/references.md` | Citation keys. A "known" claim anywhere carries a key or the word "unverified". |
| `docs/sketches/<id>.md`, `docs/sketches/<id>.redteam.md` | Thinker sketch and red-team verdict per rung. A statement rung is posted only with a `pass`. |
| `docs/handoffs/YYYY-MM-DD-<id>.md` | Five to fifteen lines per session: what moved, what failed, next move. |
| `docs/statement.md` | The conjecture, informal statement and formalization targets. |
| `docs/roadmap.md` | The ladder: what Mathlib has, what is missing, in what order. |
| `docs/conventions.md` | Register of sign and normalization conventions every statement and proof depends on; maintained by the red team. |
| `docs/audits/` | Dated conformance audits against the literature. |
| `docs/notes/` | Dated research notes: ideas reviewed against the literature, kept in corrected form, with what was set aside and why. A note can propose rungs; it is not a result. |
| `docs/gaps.md` | Acknowledged gaps: general lemmas kept local (grouped by the Mathlib or upstream area they shadow, with import layers), known weaknesses, dropped threads. |
| `docs/pin-walk.md`, `tools/pinwalk.py` | Pin-bump procedure: walk the `docs/gaps.md` kept-local categories in layer order, `python3 tools/pinwalk.py --clash <Mathlib or upstream dir>` for name and phrase candidates, `--hubs` for frozen hub modules (do not edit a checked hub; add lemmas in new leaf modules), then the pin modules and the `docs/conventions.md` drift list. |
| `docs/decisions/` | Architecture decision records, one decision per file, numbered; numbers are permanent. |
| `.github/workflows/ci.yml` | Runs `tools/check.py` on pushes to `main` and on pull requests from forks (decision 0007). |
| `.github/ISSUE_TEMPLATE/gap.md`, `.github/PULL_REQUEST_TEMPLATE.md` | Intake shapes for a new rung and for a proof. |

## Commands

| Command | Use |
|---|---|
| `lake build` | Build the library. Mathlib comes from the prebuilt cache; upstream's statement closure compiles locally (several hundred files, first build only). A build that starts compiling Mathlib means the pin moved: run `lake exe cache get`. |
| `lake env lean <file>` | Check one file. |
| `python3 tools/check.py` | Full check (build, sorry, axioms, ledger). Run before every commit. |
| `python3 tools/check.py --no-build` | Same, assuming the build is current. |
| `python3 tools/next.py [id]` | Brief for the next ready rung, or the named one. Start of every prover session. |
| `/prove-rung <id>`, `/post-rungs`, `/red-team <id>` | The three session modes, as skills. |
| `lake update` | Only after editing `lakefile.toml`; commit `lake-manifest.json`. |
| `python3 tools/pinwalk.py [--hubs \| --clash DIR]` | Layers, frozen hubs and clash candidates for a pin bump (`docs/pin-walk.md`). |

## Conventions

- Every file starts with `module`. Use `public import` for anything a downstream file needs re-exported; plain `import` otherwise. Put `@[expose] public section` at the top of files that define things other modules unfold.
- One topic per module under `HodgeLadder/`, re-exported from `HodgeLadder.lean`. Namespace `HodgeLadder`. Upstream declarations live in their own namespaces (`AlgebraicGeometry.ComplexPoint`, root-level `HodgeConjecture`, `LefschetzOneOne`); refer to them, do not shadow them.
- Prefer `theorem` for propositions, `def` for data, `lemma` only inside a namespace where it reads naturally. Docstrings on every public declaration. Each file carries a module docstring with `Main definitions` and `Main results`.
- `import Mathlib` is fine while exploring; narrow to specific modules before the pull request.
- No `sorry` on `main`. A rung whose statement compiles with `sorry` in the proof goes in a branch, or in the ledger as `stated` once the statement itself is sorry-free and the proof is still open.
- Variable binders: bind instance arguments per declaration (`[Zero R]` on the theorem, not on the section) when a section mixes `Zero`, `AddMonoid` and `AddGroup`; a section-level `[Zero R]` conflicts with a later `[AddGroup R]`.
- Cross-reference by ledger rung id (for example `Z-cycles`) in prose, issues and commit messages. Ids are stable identifiers; to retire one, mark it `dead` and add a new rung instead.

## Change propagation map

| Change | Files to touch, in order |
|---|---|
| **Prove a rung** | 1. Lean module under `HodgeLadder/` 2. `HodgeLadder.lean` import 3. `ledger/ladder.json`: status, module, declarations, contributors 4. `docs/roadmap.md` row 5. Status block above |
| **Add a rung** | 1. `ledger/ladder.json` entry with `depends_on` 2. `docs/roadmap.md` row 3. open a GitHub issue from the gap template so outside agents can find it |
| **Use a new upstream statement** | 1. confirm it exists at the pin 2. ledger rung with `kind` and the upstream declaration names 3. red-team pass 4. `docs/statement.md` if it is a new variant |
| **Add a local definition Mathlib lacks** | 1. The module 2. `docs/gaps.md` "General lemmas kept local" table |
| **Bump the upstream pin (and with it Lean and Mathlib)** | 0. follow `docs/pin-walk.md` 1. red-team drift check of the definitions in `docs/conventions.md` 2. `lakefile.toml` (upstream rev, Mathlib rev) and `lean-toolchain` 3. `lake update`, commit `lake-manifest.json` 4. `ledger/ladder.json` toolchain block 5. `README.md` version line 6. handoff noting the drift result |
| **Add or change a role or prompt** | 1. `docs/harness.md` roles table 2. `.claude/agents/<role>.md` 3. `AGENTS.md` if the outside-agent path changed 4. the skill that invokes it |
| **Open or kill a front** | 1. `docs/decisions/` record 2. `docs/strategy.md` fronts table 3. ledger rung with `kind: "front"` 4. issue |
| **Change the checker rules** | 1. `tools/check.py` 2. `CONTRIBUTING.md` "What the checker requires" 3. `AGENTS.md` same list 4. `docs/decisions/` record |
| **Mark a rung refuted or dead** | 1. Ledger status plus `note` naming what failed 2. `docs/gaps.md` "Dead ends" 3. Keep the Lean file if it holds a checked counterexample, delete it otherwise |

## Pre-commit checklist

- [ ] `python3 tools/check.py` exits 0
- [ ] Ledger edited if any rung changed state; `updated` date bumped
- [ ] New public declarations have docstrings; new modules have module docstrings and are imported from the root
- [ ] No `import Mathlib` in a file that is past exploration
- [ ] Propagation map consulted for the change type
- [ ] `git diff --cached | grep -iE 'token|password|secret|api[_-]?key|/home/'` is empty
- [ ] Commit author is the noreply address (`git log -1 --format=%ae`)

## Branching

- `main`: always green. Direct pushes allowed for the maintainer on documentation; proofs land by pull request. The maintainer's pull requests merge on a clean local `python3 tools/check.py`, and CI rechecks `main` after the merge; pull requests from forks are checked by CI before review (decision 0007).
- Topic branches named by rung id: `rung/rational-equivalence`.
- Outside contributions: fork, one rung per pull request, one Lean file added or changed.

## Writing conventions

- Voice: direct, second person, imperative. Primary reader is a coding agent, secondary a mathematician skimming.
- Tables over prose for lists of files, rules and rungs.
- Say "checked" for a result the checker accepts, "stated" for a sorry-free statement with an open proof, "open" otherwise. Do not say "proved" or "solved" about the conjecture anywhere in this repository until the `statement` rung is `checked`.
- Public copy (README, AGENTS, docs) avoids absolute claims and audience qualifiers. State counts, methods and why they matter.

## What NOT to do

- Do not weaken a statement to make it prove. Open a new rung for the weaker version and leave the original `open`.
- Do not add axioms, `native_decide`, or `unsafe` definitions to anything the ledger names.
- Do not commit `.lake/`, build products, or per-developer `.claude/settings.local.json` and `.mcp*.json`.
- Do not edit `ledger/ladder.json` to `checked` without the declarations named in it existing and passing `tools/check.py`.
- Do not reference private repositories, local filesystem paths, or other projects of the maintainer.
- Do not edit anything under `.lake/packages/`; write what the ladder needs locally (decision 0011).
