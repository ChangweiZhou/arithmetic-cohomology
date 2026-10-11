import RequestProject.Vasiu.IdentityChartAugmentation
import Mathlib.AlgebraicGeometry.Properties

/-! # The actual point prime of a field-valued section chart

The kernel ideal of the actual section is the affine prime of its original
image point. This compares the original sheaf ideal and point, rather than
replacing the point by an unspecified prime.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.IdentityChart

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (e : Spec (CommRingCat.of K) ⟶ X) [QuasiCompact e]
  (U : X.affineOpens) (V : (Spec (CommRingCat.of K)).affineOpens)
  (hpre : e ⁻¹ᵁ U.1 = V.1) (s : Spec (CommRingCat.of K)) (hs : s ∈ V.1)

/-- The actual section ideal is the actual affine prime of the image point. -/
theorem sectionIdeal_eq_primeIdealOf :
    e.ker.ideal U =
      (U.2.primeIdealOf ⟨e s, show e s ∈ U.1 from by
        change s ∈ e ⁻¹ᵁ U.1
        rw [hpre]
        exact hs⟩).asIdeal := by
  have hVtop : V.1 = ⊤ := by
    apply top_unique
    intro x hx
    simpa only [Subsingleton.elim x s] using hs
  have hfield : IsField Γ(Spec (CommRingCat.of K), V.1) := by
    rw [hVtop]
    exact isField_of_isIntegral_of_subsingleton (Spec (CommRingCat.of K))
  letI := hfield.toField
  have hzero : (V.2.primeIdealOf ⟨s, hs⟩).asIdeal = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (V.2.primeIdealOf ⟨s, hs⟩).isPrime.ne_top
  have hVU : V.1 ≤ e ⁻¹ᵁ U.1 := le_of_eq hpre.symm
  have hpoint := congrArg PrimeSpectrum.asIdeal
    (IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 V.1 V.2 hVU hs)
  change Ideal.comap (e.appLE U.1 V.1 hVU).hom
      (V.2.primeIdealOf ⟨s, hs⟩).asIdeal = _ at hpoint
  rw [hzero, ← RingHom.ker_eq_comap_bot] at hpoint
  rw [← augmentationRingHom_ker e U V hpre]
  exact hpoint

end VasiuICM.IdentityChart

#print axioms VasiuICM.IdentityChart.sectionIdeal_eq_primeIdealOf
