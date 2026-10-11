import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dimension.Free

/-! A finite projective module has an actual finite basis after localization
at one element outside any prescribed prime ideal. -/

noncomputable section
namespace ArithCoh.Archimedean
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

 theorem finiteProjective_exists_principal_basis [Module.Finite R M]
    [Module.Projective R M] (p : Ideal R) [p.IsPrime] :
    ∃ (r : R), r ∉ p ∧ ∃ n : ℕ,
      Nonempty (Module.Basis (Fin n) (Localization (Submonoid.powers r))
        (LocalizedModule (Submonoid.powers r) M)) := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  letI : Nontrivial (Localization.AtPrime p) :=
    IsLocalization.AtPrime.nontrivial (Localization.AtPrime p) p
  letI : Module.Projective (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.projective_of_isLocalizedModule p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl M)
  letI : Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis (Localization.AtPrime p) (LocalizedModule p.primeCompl M)
  obtain ⟨r, hr, b', _⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
    (Localization.AtPrime p) b
  exact ⟨r, hr, _, ⟨b'⟩⟩

end ArithCoh.Archimedean
