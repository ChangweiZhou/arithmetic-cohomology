import RequestProject.DRR.Noether.TorsionIntegralDeterminantLine
import RequestProject.Mumford.SemistableBookkeeping
import RequestProject.Lattice.Determinant

/-!
# The actual cotangent-defect determinant of xy = t^e

For the original node model A = R[x,y]/(xy - t^e), the original
canonical differential-to-dualizing map has actual cokernel R/(t^e).
The original nodeDefectEquiv/nodeResidueEquiv give this R-module
equivalence; the original integral inverse-ideal determinant supplies
its canonical generic section.

The finite order is e times the original order for t at every prime.
The finite arithmetic degree has the same scaling.
No Mumford isomorphism or metric anomaly is presumed.
For e>1 the total space need not be regular.
-/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal
open ArithCoh.Mumford ArithCoh.Parshin
open scoped nonZeroDivisors BigOperators

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

local instance thickNodeRingSelfMulAction (π : 𝓞 K) :
    MulAction (NodeRing (𝓞 K) π) (NodeRing (𝓞 K) π) :=
  Monoid.toMulAction (NodeRing (𝓞 K) π)
local instance thickNodeRingSelfModule (π : 𝓞 K) :
    Module (NodeRing (𝓞 K) π) (NodeRing (𝓞 K) π) := Semiring.toModule

private theorem nonzerodivisor_power (t : 𝓞 K)
    (ht : ∀ r : 𝓞 K, t * r = 0 → r = 0) (e : ℕ) :
    ∀ r : 𝓞 K, t ^ e * r = 0 → r = 0 :=
  pow_mul_cancel_of_nzd ht e

/-- Original cokernel of Ω_(A/R) → ω_(A/R) for xy=t^e equals
R/(t^e), including e=0. -/
noncomputable def thickNodeCokernelEquiv (t : 𝓞 K) (e : ℕ)
    (ht : ∀ r : 𝓞 K, t * r = 0 → r = 0) :
    (NodeOmega (𝓞 K) (t ^ e) ⧸
      LinearMap.range (nodeCanonicalMap (𝓞 K) (t ^ e))) ≃ₗ[𝓞 K]
        (𝓞 K ⧸ Ideal.span {t ^ e}) :=
  cotangentNodeCokernelEquiv (K := K) (t ^ e) (nonzerodivisor_power t ht e)

/-- The actual cokernel determinant class. Its module finite instance
is derived from the actual equivalence, not requested as an input. -/
noncomputable def thickNodeCokernelDetClass (t : 𝓞 K) (e : ℕ)
    (ht : ∀ r : 𝓞 K, t * r = 0 → r = 0) :
    CommRing.Pic (𝓞 K) := by
  let eqv := thickNodeCokernelEquiv (K := K) t e ht
  letI : Module.Finite (𝓞 K)
      (NodeOmega (𝓞 K) (t ^ e) ⧸
        LinearMap.range (nodeCanonicalMap (𝓞 K) (t ^ e))) :=
    Module.Finite.of_surjective eqv.symm.toLinearMap eqv.symm.surjective
  exact ArithCoh.DRR.modDet K
    (NodeOmega (𝓞 K) (t ^ e) ⧸
      LinearMap.range (nodeCanonicalMap (𝓞 K) (t ^ e)))

/-- Class from the original module and its projective presentation. -/
theorem thickNodeCokernelDetClass_eq (t : 𝓞 K) (e : ℕ)
    (ht : ∀ r : 𝓞 K, t * r = 0 → r = 0) :
    thickNodeCokernelDetClass (K := K) t e ht =
      ArithCoh.DRR.stClass (𝓞 K) K (𝓞 K) *
        (ArithCoh.DRR.stClass (𝓞 K) K (Ideal.span {t ^ e}))⁻¹ := by
  unfold thickNodeCokernelDetClass
  exact modDet_cotangentNodeCokernel (K := K) (t ^ e)
    (nonzerodivisor_power t ht e)

/-- The actual integral determinant's canonical rational section has
local order e times the order for t at every finite prime. -/
theorem thickNodeCokernelSectionOrd (t : 𝓞 K) (e : ℕ)
    (ht : ∀ r : 𝓞 K, t * r = 0 → r = 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    sectionOrd K v
       (torsionQuotientDetLattice (K := K) (Ideal.span {t ^ e})) (1 : K) =
       (e : ℤ) * sectionOrd K v
          (torsionQuotientDetLattice (K := K) (Ideal.span {t})) (1 : K) := by
  rw [nodeCokernelDetSectionOrd (K := K) (t ^ e)
        (nonzerodivisor_power t ht e) v,
      nodeCokernelDetSectionOrd (K := K) t ht v]
  rw [← Ideal.span_singleton_pow, FractionalIdeal.coeIdeal_pow,
      FractionalIdeal.count_pow]

/-- The finite arithmetic degree uses the actual quotient determinant
norm and the proved torsion-det calibration, not the Noether target. -/
theorem thickNodeCokernelFiniteDegree (t : 𝓞 K) (e : ℕ)
    (ht : ∀ r : 𝓞 K, t * r = 0 → r = 0) :
    (torsionQuotientFiniteLine (K := K) (Ideal.span {t ^ e})
       (by
          have h : t ^ e ≠ 0 := by
            have ht0 : t ≠ 0 := by
              intro h0
              have h1 : (1 : 𝓞 K) = 0 := ht 1 (by simp [h0])
              exact one_ne_zero h1
            exact pow_ne_zero _ ht0
          intro hbot
          apply h
          have hmem : t ^ e ∈ (⊥ : Ideal (𝓞 K)) := by
            rw [← hbot]
            exact Ideal.subset_span (Set.mem_singleton _)
          simpa using hmem)).degree =
       (e : ℝ) * Real.log (Nat.card (𝓞 K ⧸ Ideal.span {t})) := by
  rw [torsionQuotientFiniteLine_degree]
  rw [← Ideal.span_singleton_pow]
  exact (ArithCoh.torsion_det_calibration (K := K) (Ideal.span {t}) e).1

end ArithCoh.DRR.Noether
