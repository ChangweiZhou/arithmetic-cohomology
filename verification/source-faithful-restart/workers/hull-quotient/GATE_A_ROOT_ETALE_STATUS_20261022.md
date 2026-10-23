# Gate A3 — root cover off the cusp divisor: étale / μ_N-torsor (2026-10-22)

New modules (both Lean-checked in this session, no `sorry`/`admit`/custom axioms;
`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`):

## `GateACuspRootEtale.lean` (imports `GateACuspRootSymmetry` + Mathlib only)
For `R = A[t]/(t^N - θ)` (`RootAlg θ N`, defined with no unit assumption on `θ`):
- `baseChangeEquiv : A' ⊗[A] RootAlg θ N ≃ₐ[A'] RootAlg (algebraMap A A' θ) N` (`1 ⊗ t ↦ t`),
  for any `A`-algebra `A'`. Build the root algebra first, restrict afterwards (e.g. to a generic-fibre
  domain where the parameter is invertible).
- `rootAlg_etale`: `θ` a unit and `N` a unit ⇒ `Algebra.Etale A (RootAlg θ N)`
  (via the standard étale pair `(X^N - θ, 1)`, `rootAlgEquivPair`).
- `splitEquiv`: monic `p`, `natDegree p ≤ n`, roots `r : Fin n → A` with pairwise unit differences ⇒
  `AdjoinRoot p ≃ₐ[A] (Fin n → A)`, `X ↦ r` (CRT).
- `torsorEquiv`, `torsorEquiv_tmul`: `θ` a unit, `ζ^N = 1`, `ζ^i - ζ^j` units for `i ≠ j` in `Fin N` ⇒
  `R ⊗[A] R ≃ₐ[R] (Fin N → R)`, `x ⊗ y ↦ (x · σ_{ζ^k} y)_k`, with `σ = rootActionHom` the existing μ_N action.
  (The unit-difference hypothesis is explicit; it does not follow from `IsPrimitiveRoot` + `N` unit over
  arbitrary rings.)

## `GateACuspRootCoverEtale.lean` (imports `GateACuspRootCover`, `GateACuspRootEtale`)
- `structureMap_eq_localIso`: on `W ≤ V k`, `Γ(W) → rootCover W` equals the local inclusion
  `Γ(W ∩ V_k) → Γ(W ∩ V_k)[t]/(t^N - θ_k)` transported by the existing `localIso`.
- `structureMap_etale`: `W ≤ V k`, `0 < N`, `N` a unit on `W`, `θ_k|_{W ∩ V_k}` a unit ⇒
  `(S.structureMap W).Etale`. The glued root cover is étale off the cusp divisor.

## `GateACuspRootSpec.lean` (imports `GateACuspRootEtale` + Mathlib)
- `rootCoverSpecMap θ N : Spec A[t]/(t^N - θ) ⟶ Spec A` (one affine chart, `θ` arbitrary).
- `rootCoverSpecMap_isFinite`: finite morphism for `0 < N`.
- `rootCoverSpecMap_etale`: étale morphism when `θ` and `N` are units.
This is the affine-local geometric root cover; the charts are not yet glued into a relative Spec
over the actual root chain.

The existing `GateACuspRootAlgebra`, `GateACuspRootSymmetry`, `GateACuspRootCover`,
`GateACuspRootCoverSheaf`, `GateACuspRootCoverGraded` were also re-checked here and pass unchanged.

## Not achieved (Gate A stays OPEN)
These results are level (a) (a sheaf of algebras and its local structure). They are not (b) or (c):
- (b) a represented relative Spec/Spf of the glued algebra: Mathlib at the pinned revision has no relative
  Spec of a quasi-coherent algebra, and the project has no such construction yet;
- (c) identification with EtTh's canonical `R_N` on `Y_N`, the second theta/Kummer action, all-`N`
  coherence, `H`-monodromy / tempered comparison, and the single canonical `JointNativeAt`.
B3/B4 and the C/D application to genuine A/B witnesses also remain open. E1/E2 and the
literal → stronger Cor 3.12 variant transfer are untouched and unproved.
