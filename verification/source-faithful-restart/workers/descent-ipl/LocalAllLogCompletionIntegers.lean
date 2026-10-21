import LocalAllLogCompletionResidue
import LocalAllLogCompletionNorm

/-!
# Canonical integer-ring bridge for the exact completion scalar action

The Qp action is the ORIGINAL `padicAlgebra hw`. Lana's equality of unit balls
for that continuous embedding identifies the LCF spectral-norm integers with
the actual adic-completion integers by the identity on underlying field values.
Combining this with the original density residue map supplies the actual global
to spectral-residue field equivalence, not merely a residue-cardinality claim.
This is ordinary completion infrastructure, not the whole degree formula.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalAllLogCompletionIntegers
open NumberField IsDedekindDomain IsLocalRing
open Iut.LocalConstruct LocalAllLogCompletionNorm
open LocalAllLogCompletionResidue

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable (w : FinitePlace F) (hw : residueChar w = p)
local notation "Kw" => Iut.completionAt F w
local notation "Ow" => w.maximalIdeal.adicCompletionIntegers F

/-- Identity on actual field values, with equality of the two true unit balls. -/
def integerEquiv :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    PadicField.Integers p Kw ≃+* Ow := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  exact
    { toFun := fun x => ⟨(x : Kw),by
        change Valued.v (x : Kw) ≤ 1
        apply Valued.toNormedField.norm_le_one_iff.mp
        exact (hball_completionAt hw x).mpr (PadicField.Integers.nrm_coe_le_one x)⟩
      invFun := fun y => PadicField.Integers.mk (y : Kw)
        ((hball_completionAt hw y).mp (Valued.toNormedField.norm_le_one_iff.mpr y.property))
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext rfl
      map_mul' := fun x y => Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl }

@[simp] theorem integerEquiv_value :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    ∀ x : PadicField.Integers p Kw, ((integerEquiv w hw x : Ow) : Kw) = (x : Kw) := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  intro x
  rfl

@[simp] theorem integerEquiv_symm_value (y : Ow) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    (((integerEquiv w hw).symm y : PadicField.Integers p Kw) : Kw) = (y : Kw) := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  rfl

/-- The residue equivalence induced by that ORIGINAL integer-ring identity. -/
def spectralResidueEquiv :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    PadicField.Residue p Kw ≃+* ResidueField Ow := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  exact ResidueField.mapEquiv (integerEquiv w hw)

/-- The original global residue field is identified with the actual LCF residue,
using only the original integer embedding/reduction and the identity above. -/
def globalSpectralResidueEquiv :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    (𝓞 F ⧸ w.maximalIdeal.asIdeal) ≃+* PadicField.Residue p Kw := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  exact (residueEquiv w.maximalIdeal).trans (spectralResidueEquiv w hw).symm

/-- Exact mapping square, retaining the original global integer representative. -/
theorem globalSpectralResidueEquiv_mk (r : 𝓞 F) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    spectralResidueEquiv w hw
      (globalSpectralResidueEquiv w hw (Ideal.Quotient.mk w.maximalIdeal.asIdeal r)) =
    residue Ow (algebraMap (𝓞 F) Ow r) := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  change spectralResidueEquiv w hw ((spectralResidueEquiv w hw).symm
    (residueEquiv w.maximalIdeal (Ideal.Quotient.mk w.maximalIdeal.asIdeal r))) = _
  rw [(spectralResidueEquiv w hw).apply_symm_apply]
  rfl

end Iut.SourceFaithful.LocalAllLogCompletionIntegers

#print axioms Iut.SourceFaithful.LocalAllLogCompletionIntegers.integerEquiv
#print axioms Iut.SourceFaithful.LocalAllLogCompletionIntegers.integerEquiv_value
#print axioms Iut.SourceFaithful.LocalAllLogCompletionIntegers.spectralResidueEquiv
#print axioms Iut.SourceFaithful.LocalAllLogCompletionIntegers.globalSpectralResidueEquiv
#print axioms Iut.SourceFaithful.LocalAllLogCompletionIntegers.globalSpectralResidueEquiv_mk
