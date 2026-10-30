# Brief: repairing unbuilt Faltings–Riemann–Roch draft modules

Repo: /home/user/falt (Lean 4.28 + Mathlib, lake project). Draft modules live in
`rr/FaltingsRR*.lean` (module name = file basename) plus a few under `RequestProject/`.
They were written without compiling; the mathematics is mostly right, the Lean is not.
Goal: make each assigned module compile with NO `sorry`, NO new `axiom`, no weakened
statements (do not change a theorem statement except to fix elaboration, e.g. notation
expansion / instance placement; never add hypotheses that make it trivially true).

## Environment rules (important)
- Always `export PATH=$HOME/.elan/bin:$PATH` first.
- RAM is 15 GB and every Lean process takes ~6.3 GB. tl.sh, lb.sh and bisect.py wait for one
  of 2 global compile slots automatically; never call `lake env lean`/`lake build` directly.
  Run AT MOST ONE compile of yours at a time. Run `lake build` only on your own module, only as described under "Milestone context";
  never run bisect.py with more than 1 job.
- Compile a single file with: `TL_TIMEOUT=600 /home/user/rrwork/tl.sh rr/FILE.lean OUT.txt`
  (prints `EXIT code TIME s` at the end of OUT; grep OUT for `error`).
- Bisect a slow proof: `python3 /home/user/rrwork/bisect.py rr/FILE.lean "theorem name" 1`
  (cuts after each top-level tactic; inserts sorry; reports time/errors per cut). By default it
  also replaces the proofs of all EARLIER theorems in the file by sorry (defs kept), so each probe
  checks only the declaration under study and costs ~20 s instead of minutes.
- FAST DIAGNOSIS RULE: when studying one slow/failing declaration, never re-check the whole file
  each time. Make a scratch copy with `python3 /home/user/rrwork/sorry_prefix.py rr/FILE.lean
  rr/Scratch_<you>_x.lean`, keep only the declaration you study unsorried (paste its real proof
  back), and delete everything after it. Do NOT print whole terms with pp.explicit/pp.deepTerms
  (that alone can take 10 minutes); print only the specific subterm you need.
  Only the final verification compile runs on the full real file. Delete the
  generated `rr/ScratchBis*.lean` afterwards. For quick experiments create
  `rr/ScratchXX_<yourname>.lean` files and delete them when done.
- Do NOT run git commands that change state (no add/commit/push/stash/checkout). The
  coordinator commits. Only edit the files you are assigned (and your own scratch files).
- Any single theorem that takes more than ~60 s needs optimization; a whole file more than
  ~5 min is unacceptable.

- OUTPUT FILE NAMES: every tl.sh output file and scratch file you create must contain your
  module name (e.g. /tmp/claude-0/out_<Module>_N.txt, rr/Scratch_<Module>_N.lean); never use
  short shared names like sa.txt — other agents run in parallel and would overwrite them.

- REUSE BEFORE BUILDING (avoid rebuilding the wheel): before writing any new lemma, search
  not only our tree but also the parallel branches origin/codex/faltings-branch,
  origin/codex/drr-branch (Deligne RR), origin/codex/mumford-branch, origin/jorgenson/branch:
  `git -C /home/user/falt grep -n <pattern> origin/codex/drr-branch -- rr RequestProject` etc.
  If an equivalent result exists there, report it and prefer porting it (copy the file with
  `git -C /home/user/falt show <branch>:<path> > <path>` only if your task allows it) over
  re-proving. Note duplicate-declaration clashes: ported files must not redefine names that
  already exist in our tree.

## Known fixes (from earlier repairs)
- A local notation used inside a `variable` binder type silently becomes `sorry`: expand it.
- A notation followed by `.field` lexes as one identifier: write `(N).field`.
- Local instances whose value mentions a Prop hypothesis `h*` are not found by instance
  search: use `letI` inside each statement and proof (in statements put `;`/newline
  correctly), `include x y in` when the proof needs variables the statement doesn't mention.
- Private names from other modules: a local macro building `Lean.mkPrivateNameCore` (see
  existing `local macro "...%"` in files); unfold private defs with `.eq_1`.
- A notation token (e.g. `B`, `p`, `t`) blocks binder/argument names of the same spelling:
  rename binders in generic lemmas.
- `Functor.map_id` may resolve to the monad Functor: write `CategoryTheory.Functor.map_id`.
- `ModuleCat.neg_apply/add_apply` → `ModuleCat.hom_neg, LinearMap.neg_apply` etc.
  Inside `ConcreteCategory.hom` use `ConcreteCategory.comp_apply`; for `(F.map f).hom`
  compositions use `ModuleCat.hom_comp, LinearMap.comp_apply`.
- `maxHeartbeats` counts the WHOLE declaration; if each piece is fast but the total exceeds
  200000, `set_option maxHeartbeats 1000000 in` (placed BEFORE the doc comment) is fine.
- THE BIG ONE: slow `change`/`simpa`/`exact`/kernel "deterministic timeout" almost always
  comes from Lean comparing two large concrete expressions that are equal only after
  unfolding (e.g. `complexLine C σ N` vs `(Scheme.Modules.pullback t).obj N`, an iso
  defined as a composite vs its unfolded form, `Iso.app`). Fix pattern that works:
  1. State a GENERIC private lemma where every scheme/morphism/object/iso is a variable
     (and hypotheses are equations between them); prove it there (cheap).
  2. In the concrete proof, first `rw` the concrete definitions into exactly the syntactic
     shape of the generic lemma using small `have h : concreteDef ... = explicitForm := rfl`
     lemmas (these are fast in isolation), then `exact generic ...`.
  Make sure the concrete terms you pass have syntactically the same implicit objects as the
  goal; otherwise the kernel may time out even though elaboration succeeded.
- Avoid `simp` that leaves expensive defeq to the kernel; prefer `rw`/`simp only` with
  explicit lemmas; `slice_lhs` for local rewrites; pass explicit implicit args
  `(R := CommRingCat.of ℂ)`.
- `x ≫ y` element application: `(f ≫ g).app U v` reduces by `ConcreteCategory.comp_apply`
  after `Scheme.Modules.Hom.comp_app`. For isos `e.hom.app W (e.inv.app W v) = v` use
  `(appLinearEquiv e W).apply_symm_apply v` (see FaltingsRRHorizontalNormTensorSheafMaps).
- Before reproving something, grep RequestProject/ and rr/ for an existing lemma (DRR
  results in RequestProject/DRR are built and usable). Many needed facts already exist.

## Milestone context (current plan)
- The milestone is: `actualFaltingsRiemannRoch` (rr/FaltingsRRActualFinalAssembly03.lean) compiled
  with exactly ONE sorry, `actualRRAdjunctionCanonicalScalar_metric` in
  rr/FaltingsRRActualCanonicalResidueDeterminant.lean (the cut). Never add any other sorry.
- Statements were recently fixed with `include v₁ … in` lines so that proof-only hypotheses are
  part of the signature. Do NOT remove those includes and do not drop hypotheses from statements.
  If a call site passes arguments in an order different from the variable order, fix the CALL.
- Never edit files you were not assigned (other agents may be editing them concurrently).
- When your module compiles cleanly with tl.sh (no `error`, no `sorry` warning), build it into
  the library with `/home/user/rrwork/lb.sh <ModuleName>`
  (this compiles only your module if its imports are built; it is ONE Lean process — never run it
  while another compile of yours is running). The module counts as done only after
  `Build completed successfully`.

## Report
When done (or after ~3 hours of work), reply with: per module — compiles cleanly
(yes/no, compile time), what you changed, and for anything unfinished the exact remaining
error and your diagnosis. Be factual; do not claim success without a clean compile output
(grep for `error` and `sorry` in the compile output).
