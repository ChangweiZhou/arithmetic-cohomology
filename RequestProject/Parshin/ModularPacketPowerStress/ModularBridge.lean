import RequestProject.Parshin.ModularPacketPowerStress.ModularIdentity
import RequestProject.Parshin.ModularPacketPowerStress.ProjectiveLevel
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Bridge
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def theta (b q : L) : L := (b*q-2)/(q+b)

theorem inverse_coordinate (b q : L) (hdet : b*b+2 ≠ 0) (hden : q+b ≠ 0) :
    theta b q-b ≠ 0 ∧ q=(-2-b*theta b q)/(theta b q-b) := by
  have hlin : (theta b q-b)*(q+b)= -(b*b+2) := by
    unfold theta
    field_simp
    ring
  have ht : theta b q-b ≠ 0 := by
    intro h
    rw [h,zero_mul] at hlin
    exact hdet (neg_eq_zero.mp hlin.symm)
  refine ⟨ht,?_⟩
  apply (eq_div_iff ht).mpr
  unfold theta
  field_simp
  ring

/-- After the stated constant extension, the actual Mobius coordinate
generates exactly the coefficient field. No constant extension is treated as
free in any absolute discriminant estimate. -/
theorem coefficient_field_eq (b : K) (q : L)
    (hdet : (algebraMap K L b)^2+2 ≠ 0)
    (hden : q+algebraMap K L b ≠ 0) :
    IntermediateField.adjoin K {q}=
      IntermediateField.adjoin K {theta (algebraMap K L b) q} := by
  have hb : ∀ F : IntermediateField K L, algebraMap K L b ∈ F := fun F => F.algebraMap_mem b
  have hinv := inverse_coordinate (algebraMap K L b) q (by simpa [pow_two] using hdet) hden
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    apply (show (q ∈ IntermediateField.adjoin K {theta (algebraMap K L b) q}) =
        ((-2-algebraMap K L b*theta (algebraMap K L b) q)/(theta (algebraMap K L b) q-algebraMap K L b) ∈ IntermediateField.adjoin K {theta (algebraMap K L b) q})
      from congrArg (fun x : L => x ∈ IntermediateField.adjoin K {theta (algebraMap K L b) q}) hinv.2).mpr
    exact IntermediateField.div_mem _
      (IntermediateField.sub_mem _ (IntermediateField.neg_mem _ (IntermediateField.natCast_mem _ 2))
        (IntermediateField.mul_mem _ (hb _) (IntermediateField.mem_adjoin_simple_self K _)))
      (IntermediateField.sub_mem _ (IntermediateField.mem_adjoin_simple_self K _) (hb _))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    unfold theta
    exact IntermediateField.div_mem _
      (IntermediateField.sub_mem _ (IntermediateField.mul_mem _ (hb _) (IntermediateField.mem_adjoin_simple_self K _))
        (IntermediateField.natCast_mem _ 2))
      (IntermediateField.add_mem _ (IntermediateField.mem_adjoin_simple_self K _) (hb _))

/-- The Hesse level-three theorem supplies the remaining equality with
the projective torsion field; the rational coordinate change is proved above.
This interface does not claim a constructed elliptic Galois representation. -/
theorem projective_torsion_field (b : K) (q : L) (torsion : IntermediateField K L)
    (hdet : (algebraMap K L b)^2+2 ≠ 0) (hden : q+algebraMap K L b ≠ 0)
    (hesse_level_three : IntermediateField.adjoin K {theta (algebraMap K L b) q}=torsion) :
    IntermediateField.adjoin K {q}=torsion :=
  (coefficient_field_eq b q hdet hden).trans hesse_level_three
end ArithCoh.Parshin.ModularPacketPowerStress.Bridge
