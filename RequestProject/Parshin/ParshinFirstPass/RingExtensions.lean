import RequestProject.Parshin.ParshinFirstPass.Local
import Mathlib.NumberTheory.RamificationInertia.Basic

/-! The complement uses actual prime ideals, ramification indices and inertia
degrees of a finite Dedekind extension. Different exponents are supplied;
identification with the different ideal and its lower bound remain separate. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArithCoh.Parshin.ParshinFirstPass
variable {R S K L : Type*} [CommRing R] [CommRing S]
  [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S]
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
  [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R L]
  [IsScalarTower R S L] [IsScalarTower R K L] [Module.Finite R S]

theorem dedekind_complement (p : Ideal R) [p.IsMaximal] (hp : p≠⊥)
    (hdegree : Module.finrank K L≠0) (m : ℕ) (a : Ideal S → ℕ) :
    reducedCoeff m (Module.finrank K L) (primesOverFinset p S)
        (fun P : Ideal S => Ideal.inertiaDeg p P)+
      m*differentCoeff (Module.finrank K L) (primesOverFinset p S)
        (fun P : Ideal S => Ideal.inertiaDeg p P) a=
    m+m*wildCoeff (Module.finrank K L) (primesOverFinset p S)
      (Ideal.ramificationIdx (algebraMap R S) p) (fun P : Ideal S => Ideal.inertiaDeg p P) a := by
  exact complement m _ _ _ _ a hdegree (Ideal.sum_ramification_inertia S K L hp)
end ArithCoh.Parshin.ParshinFirstPass
