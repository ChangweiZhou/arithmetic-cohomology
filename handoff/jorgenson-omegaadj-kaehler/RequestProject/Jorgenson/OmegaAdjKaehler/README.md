# OmegaAdjKaehler: `DerivativeFrameAtlas` for `omegaAdj` (work in progress, hand-off)

**Final status (hand-off): neither target (1) nor target (2) is reached.** The 10 modules
listed below build (receipt: `verification/jorgenson-deligne-omegaadj-kaehler-2026-10-28/RECEIPT.txt`;
`lake build` exit 0; audit exit 0; all 30 axiom reports ⊆ [propext, Classical.choice,
Quot.sound]; no sorry/axiom in built files). The remaining work is listed under
"Exact remaining steps". This directory holds the
modules of a route to target (2) (the `DerivativeFrameAtlas C₀ σ hSmooth (omegaAdj C)`).
The status of each module is listed below and is updated after each build.

## Route (no flatness or regular-sequence base change needed)

For a point `c` of `X_σ`, choose a regular-immersion chart `j` and a standard chart `a`
with `ι c ∈ U_j ∩ D₊(x_a)`, and an affine ambient open `V ⊆ U_j ∩ D₊(x_a)` around it.

1. `ambientJacobian C j a V r = vol_a (d r ∧ d f^{(j)}_0 ∧ ⋯ ∧ d f^{(j)}_{c-1})` is an
   `𝓞 K`-derivation of `Γ(P, V)` (`JacobianDerivation`, `ArithmeticJacobian`).
   It preserves `ker(Γ(P,V) → Γ(X, X∩V))`, changes by `det` of the atlas equation matrix
   under `j → k` and by the `PNTwist (-N-1)` cocycle under `a → b`. These are exactly the
   two factors of the `omegaAdj` frame transition (`serreTargetNormalCoordinates_transition`,
   `serreTargetAmbientFrame_transition`, `atlasConormalFrameTransition_eq_matrix`).
2. It descends to `Γ(X, X∩V)`, base changes along the pushout
   `Γ(X_σ, ι⁻¹(X∩V)) = ℂ ⊗[𝓞 K] Γ(X, X∩V)` (`AffineTensor`, `AffineSections`) and extends to
   basic opens (`Derivations`): this gives a ℂ-derivation `δ_c` near `c`.
3. Put `u_c = δ_c(φ_c)` (`φ_c` the chosen chart coordinate). The frame of
   `complexLine (omegaAdj C)` at `c` is the pulled-back `omegaAdj` frame `E_{j,a}` with its
   coordinate divided by `u_c`. Since `δ_c = g^E_{cc'} δ_{c'}` and
   `dφ_{c'} = k dφ_c` with `k(p) = deriv(φ_{c'} ∘ φ_c⁻¹)(φ_c p)`
   (`complexFibreGlobalTransition_exists_cotangentSheafFrames`), the transitions are `k`.
4. Nondegeneracy `u_c(c) ≠ 0`: if it failed, every `ev_c(Θ(y_b)) = ± det[e_b ; ∂f(c)]`
   would vanish. Point derivations at `c` and the rank-one Kähler module near `c` show the
   annihilator of the rows `∂f_k(c)` injects into `ℂ` (`Nondegeneracy`), so some
   determinant is nonzero.

## Euler-sequence sign (for the Serre-pairing normalization)

`vol_a = projectiveSignedExteriorCoordinate a`: the chart-`a` generator of
`omegaPN = O(-N-1)` on `D₊(x_a)` corresponds to `(-1)^a · d y₀ ∧ ⋯ ∧ d y_{N-1}` with
`y_b = x_{a.succAbove b}/x_a` (the convention of the existing
`projectiveTopDifferentialsIsoTwist`, `projectiveCanonicalSheafIso_coordinate_generator`).
Unsigned wedges change by `(-1)^{a+b}(x_a/x_b)^{N+1}`; the factor `(-1)^a` makes the
change exactly the `PNTwist (-N-1)` cocycle. The local adjunction is normalized by
`ψ ↦ vol_a(ψ̃ ∧ df_0 ∧ ⋯ ∧ df_{c-1})` (the differential *first*), which differs from the
convention `df ∧ ψ̃` by the global constant `(-1)^c`.

## Module status

(all of the following build with `lake build`; see receipt)

- `Derivations.lean`: compiles (`lake env lean`, no errors): `pushoutDerivation(_algebraMap)`, `localizationDerivation(_algebraMap)`, `quotientDerivation(_algebraMap)`, `derivation_ext_of_pushout/_isLocalization/_surjective`
- `JacobianDerivation.lean`: compiles: `jacobianDerivation`, `_equation`, `_mem_span`, `_matrix` (det law mod the ideal)
- `Nondegeneracy.lean`: compiles: `exists_consRowMatrix_det_ne_zero`
- `AffineTensor.lean`: builds: `complexFibreAffineTensorIso` (`ι⁻¹U ≅ Spec (ℂ ⊗ Γ(U))`, any affine `U`), `complexFibreAffine_isAffineOpen`
- `AffineSections.lean`: compiles: `complexFibreAffineSectionRingEquiv(_includeLeft/_includeRight)`, `complexFibreAffine_isPushout`
- `ArithmeticJacobian.lean`: builds; axioms of `ambientJacobian_equations`, `ambientJacobian_chart` = [propext, Classical.choice, Quot.sound]. Exports `ambientVol`, `ambientJacobian`, `_mem_ker`, `_chart`, `_equations`. (restriction compatibility is `ambientJacobian_restrict` in `AdjunctionComparison`)
- `ComplexAdjunction.lean`: builds: `curveOpen`, `fibreOpen`, `ambientToFibre(_restrict/_ambient)`, `embedding_app_algebraMap`
- `FibreDerivations.lean`: compiles (axioms of `derivation_ext_fibre`, `exists_isAdjunctionDerivation` = standard three): `curveJacobian(_apply)`, `fibreJacobian(_apply)`, `IsAdjunctionDerivation`, `exists_isAdjunctionDerivation`, `derivation_ext_fibre`
- `AdjunctionComparison.lean`: compiles: `ambientJacobian_restrict`, `isAdjunctionDerivation_compare`, `isAdjunctionDerivation_restrict`
- `OmegaAdjFrames.lean`: compiles: `scaleFrame`, `lineTransition_scaleFrame`, `omegaAdjFrame`, `omegaCoefficientTransition_eq`, `omegaAdjFrame_transition`
- `wip/Atlas.lean.wip` (NOT a module, does not build, extension chosen so the lakefile
  glob ignores it): `AdjunctionChart c` (the data at `c` together with the nondegeneracy
  `c ∈ D(δ φ_c)`), `u`, `dom`, `mem_dom`, `frame` (the scaled pulled-back `omegaAdjFrame`),
  `u_restrict`, `appLE_eq_resO`, `fibre_omegaAdjFrame_transition` (these compile), and
  `AdjunctionChart.frame_transition`, which is a skeleton ending in `sorry`.

## Exact remaining steps

1. **Atlas from charts** (`wip/Atlas.lean.wip`). Finish `frame_transition`. All its inputs are
   in place: `u_restrict` (twice), `isAdjunctionDerivation_compare`, `fibre_omegaAdjFrame_transition`,
   `lineTransition_scaleFrame`, and the module-level relation `dφ_{c'} = k • dφ_c` with
   `ev_r k = deriv` from `complexFibreGlobalTransition_exists_coordinateCotangentFrames`,
   mapped to `Z` by `KaehlerDifferential.map` and applied through `δ₂.liftKaehlerDifferential`.
   The closing algebra is `res t · (k·v) · ρχ = k · (res t · (ρχ·v)) = k`.
   *Elaboration issue found*: stating `complexLineTransitionAt … D.frame D'.frame p h h' = …`
   as a theorem *type*, or as the `transition` field of `DerivativeFrameAtlas`, times out
   (`whnf`/`isDefEq`). The same term works inside a tactic `have`. Next thing to try:
   make `dom`/`frame` irreducible defs with an `@[simp]` unfolding lemma, or state the
   transition through a wrapper def.
2. **Nondegeneracy** (`∀ c, Nonempty (AdjunctionChart C σ hSmooth c)`, a new module). Choose
   `j, a` at `c`, `V` a basic open of `D₊(x_a)` inside `U_j`, and `g` with `D(g) ∋ c` inside
   the chosen chart and inside the Kähler-basis neighbourhood of `dφ_c`. Take `δ` from
   `exists_isAdjunctionDerivation`. Prove `ev_c(δ φ_c) ≠ 0` by the point-derivation argument:
   - `ev_c ∘ (dφ_c-coefficient)` is nonzero on some `ρ(y_{b₀})` (via `coordinateSection_adjoin_top`,
     localization, and `derivation_ext_fibre`);
   - each `ℓ` annihilating the rows `F_k = ev(∂ f_k)` gives a point derivation, built with
     `quotientDerivation`, `pushoutDerivation` and `localizationDerivation` into `ℂ`;
   - so `H` of `exists_consRowMatrix_det_ne_zero` holds;
   - `ev(Θ(y_b)) = ± det(consRowMatrix (e_b) F)` (`vol_a` is `(-1)^a · Basis.det` of
     `projectiveCoordinateSheafBasis`).
3. Top file `ForwardDeligneOmegaAdjKaehler.lean`, exporting `omegaAdj_derivativeFrameAtlas`
   (target (2)). Target (1), the sheaf isomorphism, additionally needs gluing of sheaf morphisms
   and is not attempted.

Import/lakefile: the lakefile glob `RequestProject.+` already covers this directory, so no
lakefile edit is needed. All files here are non-`module` files, so they can import the
non-module `ForwardDeligneDualLineKaehler`.
