# Work split: Jorgenson session (Claude) and Codex

The goal is to avoid duplicate work. Both routes determine Deligne's constant a(g): Jorgenson's
route (non-separating degeneration, hyperbolic metrics) and Wentworth's route (separating
degeneration, BFK gluing). The user has asked the Claude session to stay on Jorgenson's route.

## Assigned to Codex (on `codex/wentworth-branch`, Wentworth's route)

These items are on Wentworth's critical path (see `docs/DRR/WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md`
and the gap register on that branch). The Jorgenson session will not work on them.

1. **W1/W2, the analytic sewn family (separating node).**
   - The analytic node stalk C{z,w}/(zw) and its normalization.
   - Relative flatness and the proper holomorphic morphism.
   - Comparison of the fixed-t fibres.
2. **W3/W4, the relative Rayleigh quotient on the two-cap carrier.**
   - Physical H¹ and Dirichlet-to-Neumann theory on X_t: smoothing metric, H¹ trace domain, outward
     normals, sewing normalization.
   - The relative Rayleigh quotient on the two-cap mean-zero carrier.
3. **W5:** primed zeta equals the Fredholm determinant, and the geometric limit det′N/length → 1/2
   (Cor 3.6).
4. **W6:** BFK gluing plus the shrinking-disk zero-mode/length normalization (Prop 2.5).
5. **W7, separating-case Fay.**
   - The normalized differentials of the separating plumbing family, Ω_t → diag(Ω₊, Ω₋).
   - The prime form, Lemmas 4.9 and 4.18.
6. **W7:** asymptotics of the canonical Arakelov metric (Prop 4.6).
7. **W9/W10:** degeneration of Faltings' δ (Thm 1.7; coordinate with the Faltings branch), the
   genus-one anchor, and final assembly into `separating_recurrence_from_primary_gates` /
   `coefficient_from_splitting`.

## Owned by the Jorgenson session (on `jorgenson/branch`); Codex should not redo these

Already proved on `jorgenson/branch`. Please import these rather than re-prove them:

- **Polyakov / anomaly for non-constant conformal changes** (Wentworth's Lemma 5.2 inputs):
  - `ForwardJorgensonPolyakov.lean`;
  - `ForwardJorgensonPolyakovSurface*.lean`;
  - `ForwardJorgensonConformalDuhamel.lean`;
  - `ForwardJorgensonConformalHeatVariation.lean`;
  - `ForwardJorgensonSeeleyWeighted.lean`;
  - `ForwardJorgensonWeightedSpectralTrace.lean`.

  The main theorem is `ComplexFibreSmoothWeight.polyakov_scalar`. It is conditional only on
  `UniformSeeley`, which the Jorgenson session is proving now.
- **Lemma 6.2 (constant rescaling) on X_σ:** `ForwardJorgensonLemma62Surface.lean`.
- **Arakelov Green function** (Lang normalization, existence and uniqueness):
  `ForwardArakelovGreen.lean`.
- **Genus-g Riemann theta and its one-node degeneration** (Cor 2.3, Thm 2.4):
  `ForwardRiemannThetaDegeneration.lean`.
- **Determinant continuity under uniform heat-trace control:** `ForwardJorgensonZetaContinuity.lean`.
- **The P¹ spectrum:** `ForwardSphereSpectrum*.lean`, `ForwardSphereStereographic.lean`,
  `ForwardSphereSpinSpectrum.lean`.
- **Constants:** a(0), a(1) = 0, Deligne §11 with Jorgenson's constant (`ForwardDeligneTheorem11.lean`).

In progress, or next, on the Jorgenson session:

- `UniformSeeley`: the heat chain with explicit constants.
- Fay Prop 2.2 for the **non-separating** plumbing (Jorgenson's case). Codex does the separating case.
- The spin spectrum on P¹.
- Deligne's analytic sections, §1.2–1.5, §5, §10 and §11.1. These cover the Quillen metric, the metric
  on ⟨L,M⟩, Bott–Chern, IC² and metric independence. They are coordinated with `codex/mumford-branch`
  (the algebraic side).
- Wolpert's comparison of the hyperbolic metric with the collar model, and hyperbolic metrics on
  degenerating surfaces.
- Jorgenson §4 (heat kernels through degeneration) and the Jorgenson–Lundelius relative spectral
  theory (Props 3.4, 3.5, 3.8, 3.10).
- Existence of non-separating degenerating families, as needed for Thm 3.13.

## Rules

- Neither side edits the other's branch.
- Shared statements are agreed as Lean statement shapes and recorded in this file and in the
  Wentworth gap register.
- If Codex needs a Jorgenson-side result in a different shape, it records the request here (through
  the user) rather than re-proving it.
