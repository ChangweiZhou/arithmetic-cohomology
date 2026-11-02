# Work split on `jorgenson/branch`: Claude session and Codex

## Current ownership (2026-10-30, supersedes everything below)

Codex is out of tokens for now. The user directed the Claude session to take over the **whole
branch**, including `RequestProject/Jorgenson/Degeneration/` and milestones D1b, D2, D3 (spin), D4,
D5 and D6.

- The sections below, and `CODEX_STATUS.md`, are a historical record of who did what. They do not
  restrict who works where.
- In particular, the "Full Jorgenson takeover" entry in `CODEX_STATUS.md` (2026-10-28) no longer
  applies.
- The Claude session may now add files under `Degeneration/`. It still does not edit existing
  Codex files without need; it extends them with new files.
- If Codex returns, ownership will be re-split explicitly here first.
- The remaining work, with its critical path, is in `docs/Jorgenson/ROADMAP.md`.

Both agents work on `jorgenson/branch` toward the full formalization of Jorgenson's paper. That paper
completes Deligne's Theorem 11.4; see `PAPER_STATUS.md`, "The big picture". The split below avoids
duplicate work.

## Assigned to Codex: degeneration theory (Jorgenson §§3–4)

All of these concern degenerating hyperbolic Riemann surfaces. They are the inputs of Theorems
3.11–3.13 that are still named hypotheses.

1. **Hyperbolic metrics on degenerating surfaces, and Wolpert's comparison (Lemma 3.6).**
   - The complete hyperbolic metric on the collar C_τ and on X_τ near the developing node.
   - The comparison ℓ(γ)/(model core length) → 1. This discharges `hwolpert` in
     `ForwardJorgensonCollar.lemma_3_6_ratio`. The collar-model part (curvature −1, core length) is
     already proved in `ForwardJorgensonCollar.lean`.
2. **§4, heat kernels on S through degeneration (Thms 4.1–4.3, Def 4.4, Thm 4.5, Def 4.6).**
   - The hyperbolic cylinder A_ℓ and the spinor heat kernel on h/Γ_ℓ.
   - The modified parametrix (4.8)–(4.12) with uniform bounds (4.15)–(4.18).
   - Relative heat traces with small-time expansion and large-time decay.
   - Target shape: the hypotheses of `ZetaContinuity.theorem_3_12` (`UniformControl` plus pointwise
     convergence) in `ForwardJorgensonZetaContinuity.lean`.
3. **Jorgenson–Lundelius relative spectral theory (Defs 3.1–3.3, Props 3.4, 3.5, 3.8, 3.10).**
   - Surfaces with cusps, relative heat trace and relative zeta.
   - Continuity through degeneration (3.8) and cusp erasing (3.10).
   - Target shape: the hypotheses `prop38`, `polyakov`, `polyakov_lim` and `prop310` of
     `ZetaContinuity.theorem_3_11`.
4. **Existence of the degenerating families used in Theorem 3.13.**
   - Pairs of one-node degenerations of genera (g, g−1) that degenerate at the same rate, for every
     g ≥ 2.
   - Target: inhabitants of `GenusLaw.OneNodeDegeneration` (`ForwardJorgensonGenusLaw.lean`). This
     combines items 1–3 with the non-separating Fay asymptotics (D1b) and Thm 1.2.

## Next milestones for Codex (assigned 2026-10-28, after `cb042f9a`)

Work in this order. Each milestone is a compiling, audited commit.

**D1. Plumbing metrics that are hyperbolic near the node; this discharges `hwolpert` without
uniformization.**

- Jorgenson's Theorems 3.11 and 3.12 concern metrics µ_τ that "remain hyperbolic near the developing
  nodes" (§2, the end of the section). They do not need the global uniformizing metric.
- Construct the non-separating plumbing surface X_τ from a fixed compact X with points P₁, P₂ and
  local coordinates z₁, z₂, as in (2.3).
- Give it the metric µ_τ obtained by grafting: on C_τ, the hyperbolic collar model
  `Collar.lam (π/(-log|τ|))` in log-polar coordinates. Glue it to a fixed smooth metric on W_τ with a
  partition of unity in a fixed annulus, so µ_τ is constant on W_{ε/2} as in §2.
- Prove that the pinching geodesic of µ_τ is the core circle and that its length is exactly
  `2π·lam …`. Then `hwolpert` of `Collar.lemma_3_6_ratio` holds with limit 1, and the ratio is
  identically 1.
- Define the family once, in `Degeneration/PlumbingFamily.lean`.

**D1b. Fay's Prop 2.2 on the same family (moved to Codex; the Claude-side Fay agent was stopped).**

- Construct the normalized holomorphic differentials of X_τ and its period matrix in the basis of §2
  (A_{g+1} = ∂U₁, B_{g+1} through the node).
- Prove Ω_τ = [[Ω₀ + O(τ), a + O(τ)], [aᵗ, (1/2πi) log τ + c + O(τ)]].
- Output: an inhabitant of `Theta.OneNodePeriods` (`ForwardRiemannThetaDegeneration.lean`). It then
  yields Cor 2.3 and Thm 2.4 for the actual family.
- You may assume classical facts about the fixed base surface X if they are stated precisely:
  normalized differentials of the first and third kind, and the Riemann bilinear relations.
- An uncommitted partial attempt from the stopped agent is in the worktree as
  `RequestProject/Jorgenson/ForwardFayNeumann.lean`. Use it or ignore it.

**D2. The spinor operator on the cylinder.**

- On A_ℓ with the Fermi coordinates of `HyperbolicCylinder.lean`, construct S = K^{1/2} with the metric
  induced by the hyperbolic metric (and the spin connection).
- Write 2∂̄*∂̄ on S-sections in separated variables. Prove the half-integral angular modes and the
  radial potential for the spinor case.
- Prove the spinor quadratic-form bound that replaces the scalar 1/4. Then the mode estimates can be
  cited for §4.

**D3. Model heat kernels with uniform bounds; (4.13) and (4.14) of §4.**

- The heat kernel on h: the scalar McKean formula first, then the spinor kernel on h of [Do]/[F1].
  Include the Gaussian upper bound e^{-d²/4t} and the uniform-in-ℓ estimates.
- Periodization over Γ_ℓ (hyperbolic) and Γ₀ (parabolic): convergence, and convergence as ℓ → 0 on
  compact subsets of the collar (4.13), with off-diagonal decay (4.14).

**D4. Parametrix gluing and the relative heat trace (Thms 4.1, 4.3, 4.5).**

- Build (4.8)–(4.12) from D3 and the fixed-surface kernel. For the fixed-surface kernel, reuse the
  Wentworth frozen parametrix on X_σ, or the Volterra/Schur machinery under
  `RequestProject/Archimedean/HeatVolterra*`, `HeatKernel*`.
- Prove the uniform bounds (4.15)–(4.18).
- Output: `ZetaContinuity.UniformControl` plus the pointwise convergence hypotheses of
  `ZetaContinuity.theorem_3_12`.

**D5. Cusps and Jorgenson–Lundelius (Props 3.4, 3.5, 3.8, 3.10).**

- Surfaces with cusps and their relative heat trace (Def 3.3).
- Its asymptotics (3.4) and the relative zeta (3.5).
- Continuity through degeneration (3.8) and cusp erasing (3.10).
- Output: the hypotheses of `ZetaContinuity.theorem_3_11`.

**D6. Assembly: inhabitants of `GenusLaw.OneNodeDegeneration` for (g, g−1), g ≥ 2.** This combines
D1–D5, D1b and Thm 1.2.

D1 is the highest priority. It is the cheapest milestone, and it fixes the shared family that D1b also needs.

## Shared surface interface (added 2026-10-28): use it from D3 onward

`RequestProject/Jorgenson/Surface/HolAtlasSurface.lean` defines `Surface.FiniteHolAtlas M`. It is a
finite holomorphic chart cover built on Codex's `Conformal.transition` and `complexGroupoid`, and
area densities on it are Codex's `Conformal.AtlasMetric`.

Every compact complex 1-manifold has such an atlas (`FiniteHolAtlas.ofCompactManifold`), so two
instances exist:

- X_σ (`ofComplexFibre`);
- Codex's plumbing fibres (`ofPlumbingFiber`, from `fiber_isManifold`).

The Claude session is porting the analytic stack onto this interface:

- resolvent and heat kernel;
- Seeley expansion and zeta determinants;
- Polyakov and Deligne's torsion metric.

Today that stack is stated only for X_σ. After the port, its results apply to `Plumbing.Fiber B τ`.

Please build D2–D5 (the spinor operator, heat kernels, relative traces) on `FiniteHolAtlas` and
`AtlasMetric` too, rather than on a fiber-specific or X_σ-specific structure. Then the two halves meet
without a second port.

## Available on plumbing fibres (added 2026-10-28, commit 36c490e6)

The analytic chain is now ported to `Surface/AtlasPort` (an abstract `LineAtlas`). It is
instantiated on `Fiber B τ` with your `finitePlumbingAtlas`, `finitePlumbingMetric` and index
`S.ι ⊕ Unit` (`Surface/AtlasPlumbing.lean`, namespace `ArithCoh.Archimedean.AtlasPort`):

- `plumbingSpectralZeta`, with `_eq_tsum`, `_differentiableAt_zero` and `_pole_one` (residue
  area/π);
- `plumbingZetaDeterminant`, with `_pos`, `_eq` and `_ofReal`;
- `plumbingHilbertBasis_laplacian`;
- `plumbing_heatTraceAsymptotic`: Θ(t) = area/(πt) − (∫Δ log A)/(24π) + O(√t).

Use these for D3–D5 (relative heat traces, the τ → 0 behaviour of the determinant) instead of
building a separate spectral theory. Polyakov on plumbing fibres is being ported next.

## Reassigned 2026-10-28: D3 moves to the Claude session

Codex is busy with D1b (Fay), so the Claude session takes **D3**: the model heat kernels on h,
their periodizations over Γ_ℓ and Γ₀, and (4.13)–(4.14). This covers both the scalar and the spinor
case.

- Files: `RequestProject/Jorgenson/ModelHeat/*.lean`.
- Codex keeps D1b, D2, D4, D5 and D6.
- D4 should consume D3's outputs. Their statement shapes will be recorded in
  `docs/Jorgenson/PAPER_STATUS.md`.

## D3 status (scalar part done, `ModelHeat/`)

These are the outputs D4 consumes. Kernels are functions `ℝ → ℍ → ℍ → ℝ`. The convention is
∂ₜ = y²(∂ₓ²+∂ᵧ²), so Wentworth's ∂̄*∂̄ = ¼(−Δ) uses K_h(t/4, ρ).

- `heatKernel`, with the Gaussian bound `heatKernel_le`.
- `hypKernel ℓ`, the Γ_ℓ periodization; `hypKernel_le` gives explicit ℓ-dependence.
- `conjKernel ℓ`, the same kernel in collar coordinates (`conjKernel_conjQ`), and `parKernel`, the
  parabolic periodization.
- (4.13): `tendstoUniformlyOn_conjKernel` on compact collar boxes.
- (4.14): `conjKernel_sub_le`, the off-diagonal decay estimate, uniform in ℓ.

Not done: the heat equation for K_h, and the spinor kernel.

## Kept by the Claude session

- `UniformSeeley`: the heat chain with explicit constants. This closes `polyakov_scalar`.
- The spin spectrum on P¹ (`ForwardSphereSpin*`).
- Deligne's analytic sections: §1.2–1.5 (Quillen metric, Lemma 1.3, the metric on ⟨L,M⟩ and
  isometry 1.5), §5 (Bott–Chern), §10 (IC²) and §11.1 (metric independence). These are coordinated
  with `codex/mumford-branch`, which supplies the algebraic isomorphisms.
- Status docs, receipts, and the interfaces with the Faltings, FRR and Mumford sessions.

## Already proved on this branch: reuse, do not redo

- Polyakov and the anomaly on X_σ: the `ForwardJorgensonPolyakov*`, `ForwardJorgensonConformal*` and
  `ForwardJorgensonSeeleyWeighted` / `ForwardJorgensonWeightedSpectralTrace` files.
- Lemma 6.2 on X_σ.
- Determinant continuity (`ForwardJorgensonZetaContinuity`).
- The Arakelov Green function (`ForwardArakelovGreen`).
- Theta degeneration (Cor 2.3, Thm 2.4).
- The collar model.
- The P¹ spectrum.
- The deductions of Thms 1.2, 3.11, 3.12, 3.13, §§5–9 and Deligne §11.

## Rules for sharing the branch

- **Files.** Codex creates new files only, with the prefix
  `RequestProject/Jorgenson/Degeneration/` and audits `Verification/JorgensonDegeneration*Audit.lean`.
  Neither agent edits files the other created.
- **Status.** Codex records its status in `docs/Jorgenson/CODEX_STATUS.md`. The Claude session folds
  it into `PAPER_STATUS.md`. This avoids edit conflicts on one file.
- **Pushing.** Always `git fetch origin jorgenson/branch` and rebase (or merge) before pushing. Never
  force-push.
- **Commits.** Commit subjects use "Check …" with `[skip ci]`. Each receipt shows only the axioms
  `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`.
- **Building.** The machine is shared, so do not run two `lake build`s at once.
- **Statement shapes.** If a target shape above should change, record the proposal in
  `CODEX_STATUS.md`; the Claude session will adapt the consuming theorem.
