import LocalAllLogCompletionIntegers
import Iut.Concrete.ThetaLocalConstruct.Ordp

/-!
# The actual completion inertia degree equals the original global inertia degree

The exact canonical residue equivalence identifies the cardinalities. The
LOCAL LCF residue has p^f elements, while the original global quotient has
p^(inertDeg F w) elements. Injectivity of powers of the actual rational prime
then proves equality of the two actual dimensions; no substitute scalar map
or hypothetical residue-invariance premise is required. The Qp action remains
`padicAlgebra hw`. This reduces the degree formula to ramification alone.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalAllLogCompletionInertia
open NumberField Iut.LocalConstruct LocalAllLogCompletionNorm
open LocalAllLogCompletionIntegers

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]
variable (w : FinitePlace F) (hw : residueChar w = p)
local notation "Kw" => Iut.completionAt F w
/-- Cardinality equality from the exact dense integer/residue maps. -/
theorem completion_residue_card :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    PadicField.q p Kw = Ideal.absNorm w.maximalIdeal.asIdeal := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  calc
    PadicField.q p Kw = Nat.card (𝓞 F ⧸ w.maximalIdeal.asIdeal) :=
      (Nat.card_congr (globalSpectralResidueEquiv w hw).toEquiv).symm
    _ = Ideal.absNorm w.maximalIdeal.asIdeal := by
      rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]

/-- Exact original completion inertia formula, not another source input. -/
theorem completion_inertia_eq :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    PadicField.f p ℚ_[p] Kw = Iut.inertDeg F w := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  apply Nat.pow_right_injective hp.out.two_le
  calc
    p ^ PadicField.f p ℚ_[p] Kw = PadicField.q p Kw := (q_eq_p_pow_f p Kw).symm
    _ = Ideal.absNorm w.maximalIdeal.asIdeal := completion_residue_card w hw
    _ = residueChar w ^ Iut.inertDeg F w := Iut.absNorm_eq_pow_residueChar w
    _ = p ^ Iut.inertDeg F w := by rw [hw]

/-- The finite-completion degree now depends only on the remaining LOCAL-to-
GLOBAL ramification identification; its inertia factor is fully derived. -/
theorem completion_degree_eq_local_e_mul_global_f :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    Module.finrank ℚ_[p] Kw = PadicField.e p ℚ_[p] Kw * Iut.inertDeg F w := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  rw [← PadicField.e_mul_f (p := p) (K := ℚ_[p]) (L := Kw),
    completion_inertia_eq w hw]

end Iut.SourceFaithful.LocalAllLogCompletionInertia

#print axioms Iut.SourceFaithful.LocalAllLogCompletionInertia.completion_residue_card
#print axioms Iut.SourceFaithful.LocalAllLogCompletionInertia.completion_inertia_eq
#print axioms Iut.SourceFaithful.LocalAllLogCompletionInertia.completion_degree_eq_local_e_mul_global_f
