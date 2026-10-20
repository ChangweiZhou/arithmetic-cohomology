# Verified-work update — 2026-10-20

Stage 1, Corollary 3.12 and ABC remain unproved. Nothing below claims them.

- **Compilation fix.** `Iut/Anabelian/Genuine/Theory.lean`: `open scoped Classical in` added before `pi1EquivC_mk` and `pi1EquivC_eq_canonical` (the additive group on points needed decidable equality). No statement changed.
- **Dependencies.** The package `weil-curves` could not be fetched in this environment (no network); it is used only by `Iut/Reconstruction/Uchida/FunctionField.lean`, which therefore was NOT compiled here. Lakefile and manifest are unchanged. All other `Iut` modules, `Iut4Sec1`, `Challenge` and `Solution` built with no errors or warnings.
- **Axiom audit.** 18004 public `Iut` declarations (all modules except `FunctionField`) use only `propext`, `Classical.choice`, `Quot.sound`. `Iut.abc_of_cor312Variant` (Solution) uses the same three. The statement-only theorem in `Challenge` keeps its intended `sorryAx`.
- **Normalization chart built (the first open source input listed in the 2026-10-19 update).** In `workers/shifts-she/`: `ActualOriginalThetaDivisionChart{Field,FieldEquiv,Multiple,OpenCriterion,XFormula,Integral,Coprime,Iso}.lean`. Main result: `chartEquiv : Localization.Away (sElem E n) ≃ₐ[k] normRing E n`, which sends X, Y to the actual division coordinates (`chartEquiv_x`, `chartEquiv_y`). Supporting results: `xG = Φ_N(x(Q)) / ΨSq_N(x(Q))`, `IsCoprime Φ_N ΨSq_N`, integrality of x(Q), y(Q) and of ΨSq_N(x(Q))⁻¹ over k[xG]. All were checked with the chart check script: no sorry, standard axioms only (`...DivisionChartAudit.log`). Geometric connectedness and the native arithmetic/tempered exact sequence remain open.
- **Worker port.** Older worker drafts were mechanically ported to the current `Iut.InitialThetaData` interface. Before: 121 pass. After: 125 pass / 7 fail / 130 blocked. See `verification/source-faithful-restart/PORT_TO_CURRENT_IUT_2026-10-20.txt`. Old certificate hashes of the touched files no longer match.

The usage-stop checkpoint directly below is superseded: its chart drafts were repaired and completed as listed above.

---

# Usage-stop checkpoint — normalization chart work in progress

The newest chart files are UNVERIFIED DRAFTS, saved at the user’s request to preserve work before usage runs out. Two field-map attempts failed; the third was pending when copied. The original-model open criterion and field-equivalence drafts have not passed checking. No new chart, residue witness, Stage 1 completion or original proof is claimed. Exact snapshot hashes are in IUT_CHART_CHECKPOINT_20261019.json. Previously verified results below retain their separate scope.

---

# Verified-work update — 2026-10-19

Stage 1, Corollary 3.12 and ABC remain incomplete.

The quotient-transport implementation repair and its affected 26-target closure passed. The native constant-cover arithmetic square is now proved conditionally on genuine constant pointing. The new ordinary Galois-category path (3 declarations), affine scheme bridge (10), and actual marked-path bridge/application (34) passed their recorded Lean checks and standard-axiom audits. The required 20 Pi1 dependency modules compiled without source changes.

The actual path, constant marking and arithmetic square are constructed from the SAME original residue S, fixed arithmetic projection A, and connected geometric base. Those three source inputs remain uninstantiated: the marked multiplication-cover normalization chart, geometric connectedness and native arithmetic/tempered exact sequence are still open. No full build or completed original proof is claimed.

IUT_FINISHED_RESULTS_20261019.json records refreshed source/evidence bytes. Compiled caches and temporary failed attempts are excluded. Older certificates retain their historical scope; no project-wide freshness is claimed. The older snapshot account below is historical and superseded where the completed conditional arithmetic square is concerned.

---

# IUT critical-path verified-work update — 2026-10-18

This branch is based on lana-agents/iut commit a36b42b9a221e1baaf434bb76c85b3a0dfbf33a7, rather than arithmetic-cohomology main. Destination main is unchanged.

**Corollary 3.12 and ABC remain unproved. Stage 1 remains incomplete.**

## Newly completed scoped work

- Enlarged actual full native mu_(2ell) family: derived good-prime full-procession hull equality and weighted finite support (36 declarations).
- Same enlarged family ALL-PLACE arithmetic application: actual full-mu arch shell, one shared finite/arch procession, original common normalization and native prequotient sections, global object and every localization isomorphism (49 declarations).
- Joint all-label native source application and same correlated packet entering full Ind2/procession hulls (1+9 declarations), CONDITIONAL on the exact earlier source-marked environment.
- Ordinary original source identifications: same-field K2=K, exact constant-action/path-square criterion, and one-root/full-mu-profile reparameterization before Ind2 (8+2+5 declarations). Cumulative Worker1 prerequisite chain is334 declarations in its recorded scope.
- Actual whole-vertex/global-core endpoints (144 declarations) and literal global coric/kappa-sol quotient/restriction interfaces (71 declarations). These are source endpoints and conditional consumers, not the whole all-log diagram.
- Genuine finite constant covers/fibers/path transport and derived prequotient decomposition lift (35 declarations). The native arithmetic section square is STILL UNPROVED.

All numbers refer to distinct stated scoped certificates, not a proof percentage. Existing earlier checks remain preserved. This push does not rerun passing checks or a full build.

## Exact open boundary

The earlier EtTh/IUTII native theta content may be used CONDITIONALLY on the exact source-marked canonical witness, including the conventional cyclotome and pointed inversion. An arbitrary structural record does not select that witness. Worker2 still must apply the actual Galois comparison constant-restriction formula and the genuine relative-pointing condition; the arithmetic square is not assumed or proved by the35 helper pass.

Full original horizontal Lambda/prime-strip linking, joint original global/local Kummer localization and the actual all-integer partial-log/Ind3 diagram remain incomplete. E1 universal q-side upper bound, E2 one-sided approximation to the original q-degree, and the literal-result-to-ABC adapter remain separate unproved gates. No source mathematical contradiction has been established.

## What this push includes

New Lean code is selected from successful scoped certificate source closures and checked against recorded source hashes. Associated evidence, scripts, scope notes and reference material are included. New ongoing horizontal-link/localization/comparison drafts are excluded from this update. Earlier draft/historical files already in the branch remain historical, and are NOT relabelled as verified; some old notes refer to ongoing local files not included here.

The manifest lists exact branch snapshot bytes, identifies refreshed files, retained previous snapshot files and deliberately excluded current workspace files. Runtime reports are historical observations outside the desktop session. No worker checkout or source branch was changed. Compiled Lean/dependency caches are excluded. Reproduction uses inherited pinned toolchain/dependencies; original audit source/olean hashes document those runs.

Exact earlier genuine source statements remain explicit allowed inputs. SHE, simultaneous intertwining, final q-membership/degree comparisons or equivalent claims are not silently accepted as inputs. Earlier toy/simplified explorations are preserved only as history, not evidence against IUT.
