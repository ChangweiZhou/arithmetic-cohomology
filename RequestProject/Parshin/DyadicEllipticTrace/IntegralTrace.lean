import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.DyadicEllipticTrace

/-- Construct the integral trace as the adjoint of cohomology pullback under
specified perfect integral pairings. It requires no division by the degree.
Producing these pairings and the cohomology map for actual models is separate. -/
def adjointTrace {R H E C D : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup E] [Module R E]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (curvePairing : H ≃ₗ[R] Module.Dual R C)
    (targetPairing : E ≃ₗ[R] Module.Dual R D) (cohomologyPullback : D →ₗ[R] C) : H →ₗ[R] E :=
  targetPairing.symm.toLinearMap.comp (cohomologyPullback.dualMap.comp curvePairing.toLinearMap)

theorem adjointTrace_pairing {R H E C D : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup E] [Module R E]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (cp : H ≃ₗ[R] Module.Dual R C) (ep : E ≃ₗ[R] Module.Dual R D)
    (f : D →ₗ[R] C) (x : H) (c : D) :
    ep (adjointTrace cp ep f x) c = cp x (f c) := by
  simp [adjointTrace, LinearMap.dualMap_apply]

/-- A proved sum-of-compositions identity forces the lattice sandwich:
every scalar multiple of an integral vector lies in the sum of pullback ranges.
This uses actual module maps, but does not construct geometric model maps. -/
theorem trace_range_sandwich {R H E : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup E] [Module R E]
    (P : Fin 3 → E →ₗ[R] H) (T : Fin 3 → H →ₗ[R] E) (m : R)
    (h : ∀ x, ∑ i, P i (T i x) = m • x) (x : H) :
    m • x ∈ ⨆ i, LinearMap.range (P i) := by
  rw [← h x]
  exact Submodule.sum_mem_iSup fun i => ⟨T i x, rfl⟩

/-- The trace identity gives an actual module-length comparison, by the
surjection from H/mH onto the pullback cokernel. -/
theorem trace_cokernel_length_le {R H E : Type*} [CommRing R]
    [AddCommGroup H] [Module R H] [AddCommGroup E] [Module R E]
    (P : Fin 3 → E →ₗ[R] H) (T : Fin 3 → H →ₗ[R] E) (m : R)
    (h : ∀ x, ∑ i, P i (T i x) = m • x) :
    Module.length R (H ⧸ (⨆ i, LinearMap.range (P i))) ≤
      Module.length R (H ⧸ LinearMap.range (m • (LinearMap.id : H →ₗ[R] H))) := by
  have hin : LinearMap.range (m • (LinearMap.id : H →ₗ[R] H)) ≤
      ⨆ i, LinearMap.range (P i) := by
    rintro x ⟨y, rfl⟩
    exact trace_range_sandwich P T m h y
  apply Module.length_le_of_surjective (Submodule.factor hin)
  intro q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (⨆ i, LinearMap.range (P i)) q
  exact ⟨Submodule.mkQ _ x, rfl⟩

end ArithCoh.Parshin.DyadicEllipticTrace
