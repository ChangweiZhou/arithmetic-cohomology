import GateACuspRootEtale
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Gate A3: the affine-local geometric root cover `Spec A[t]/(t^N - θ) → Spec A` (abstract)

On one affine chart `Spec A` with cusp coefficient `θ ∈ A` (no unit assumption), the local root
cover is the morphism of schemes `rootCoverSpecMap θ N : Spec A[t]/(t^N - θ) ⟶ Spec A`.

* `rootCoverSpecMap_isFinite`: it is a finite morphism for `0 < N` (free of rank `N`, by the
  existing `rootPowerBasis`);
* `rootCoverSpecMap_etale`: it is étale when `θ` and `N` are units, i.e. over a chart missing the
  cusp divisor (from `GateACuspRootEtale.rootAlg_etale`).

SCOPE: one affine chart only. This does NOT glue the charts into a relative Spec over the actual
root chain, and no identification with EtTh's canonical `R_N` on `Y_N` is claimed.
-/

noncomputable section

universe u

open AlgebraicGeometry Polynomial

namespace Iut.SourceFaithful.GateACuspRootEtale

open GateACuspRootAlgebra

variable {A : Type u} [CommRing A]

/-- The affine-local root cover `Spec A[t]/(t^N - θ) ⟶ Spec A`. -/
def rootCoverSpecMap (θ : A) (N : ℕ) :
    Spec (CommRingCat.of (RootAlg θ N)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (RootAlg θ N)))

/-- The affine-local root cover is a finite morphism. -/
theorem rootCoverSpecMap_isFinite (θ : A) (N : ℕ) (hN : 0 < N) :
    IsFinite (rootCoverSpecMap θ N) := by
  rw [rootCoverSpecMap, IsFinite.SpecMap_iff]
  have : Module.Finite A (RootAlg θ N) :=
    (GateACuspRootSymmetry.rootPowerBasis θ N hN).finite
  exact RingHom.finite_algebraMap.mpr this

/-- **Off the cusp divisor the affine-local root cover is étale.** -/
theorem rootCoverSpecMap_etale (θ : Aˣ) (N : ℕ) (hN : 0 < N) (hNu : IsUnit (N : A)) :
    Etale (rootCoverSpecMap (θ : A) N) := by
  rw [rootCoverSpecMap, HasRingHomProperty.Spec_iff (P := @Etale)]
  have := rootAlg_etale θ N hN hNu
  exact RingHom.etale_algebraMap.mpr this

end Iut.SourceFaithful.GateACuspRootEtale

#print axioms Iut.SourceFaithful.GateACuspRootEtale.rootCoverSpecMap_isFinite
#print axioms Iut.SourceFaithful.GateACuspRootEtale.rootCoverSpecMap_etale
