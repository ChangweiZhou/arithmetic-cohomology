import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymG3Iteration

/-- Finite torsion-free modules over a Dedekind domain are projective,
proved by finite presentation and the actual maximal localizations. -/
theorem finite_torsionfree_projective {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M] :
    Module.Projective R M := by
  classical
  by_cases hfield : IsField R
  · letI := hfield.toField
    infer_instance
  · letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
    apply Module.projective_of_localization_maximal
    intro I hI
    letI : I.IsMaximal := hI
    letI : IsDiscreteValuationRing (Localization.AtPrime I) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R
        (Ring.ne_bot_of_isMaximal_of_not_isField hI hfield) _
    letI : Module.Free (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
      Module.free_of_finite_type_torsion_free'
    infer_instance

/-- The actual kernel and unsaturated image are finite projective. Neither
is assumed to be globally free. -/
theorem kernel_image_projective {R E F : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup E] [Module R E] [Module.Finite R E] [Module.IsTorsionFree R E]
    [AddCommGroup F] [Module R F] [Module.IsTorsionFree R F] (M : E →ₗ[R] F) :
    Module.Projective R (LinearMap.ker M) ∧ Module.Projective R (LinearMap.range M) := by
  constructor <;> apply finite_torsionfree_projective

/-- Projectivity of the actual image yields an actual splitting of the
surjection onto it, not a chosen splitting hypothesis. -/
theorem image_surjection_splits {R E F : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup E] [Module R E] [Module.Finite R E] [Module.IsTorsionFree R E]
    [AddCommGroup F] [Module R F] [Module.IsTorsionFree R F] (M : E →ₗ[R] F) :
    ∃ s : LinearMap.range M →ₗ[R] E, M.rangeRestrict.comp s = LinearMap.id := by
  letI := (kernel_image_projective M).2
  exact Module.projective_lifting_property M.rangeRestrict LinearMap.id M.surjective_rangeRestrict

end ArithCoh.Parshin.PrymG3Iteration
