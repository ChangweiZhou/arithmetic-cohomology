module

public import RequestProject.Archimedean.AffineSchemePoint

/-! The actual section-evaluation kernel is the original point prime. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))
  {U : X.Opens} (hU : IsAffineOpen U) (p : AffineSchemePoint f U)

/-- Full faithfulness of Spec identifies the literal evaluation kernel with
the prime of the original geometric point, with no replacement point. -/
theorem affinePointSectionHom_ker_eq_prime :
    RingHom.ker (affinePointSectionHom hU p.val).hom =
      (hU.primeIdealOf (p.val default)).asIdeal := by
  have hzero : (default : PrimeSpectrum ℂ).asIdeal = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right
      (default : PrimeSpectrum ℂ).isPrime.ne_top
  have h := congrArg
    (fun g : Spec (CommRingCat.of ℂ) ⟶ Spec Γ(X, U) => (g default).asIdeal)
    (spec_affinePointSectionHom hU p.val)
  change Ideal.comap (affinePointSectionHom hU p.val).hom
    (default : PrimeSpectrum ℂ).asIdeal =
      (hU.primeIdealOf (p.val default)).asIdeal at h
  rw [hzero, ← RingHom.ker_eq_comap_bot] at h
  exact h

/-- The analytic affine point uses this same actual geometric point ideal. -/
theorem toAffineComplexPoint_ker_eq_prime :
    letI := affineSectionAlgebra f U
    RingHom.ker (AffineSchemePoint.toAffineComplexPoint f hU p).toAlgHom.toRingHom =
      (hU.primeIdealOf (p.val default)).asIdeal :=
  affinePointSectionHom_ker_eq_prime f hU p

end ArithCoh.Archimedean
