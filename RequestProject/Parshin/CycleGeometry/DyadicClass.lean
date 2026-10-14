import RequestProject.Parshin.SourceChannelSeventeen.ShadowGroupBridge
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.ClassGroup
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.CycleGeometry.Dyadic
open SourceChannelSeventeen
abbrev Pic := Additive (ClassGroup Bridge.E.toAffine.CoordinateRing)
def pointClass : Bridge.E.toAffine.Point →+ Pic := WeierstrassCurve.Affine.Point.toClass
def shadowClass : Pic := pointClass ((4:ℕ) • Bridge.S)
def powersTwo : Submonoid ℤ := Submonoid.powers 2
abbrev DyadicPic := LocalizedModule powersTwo Pic
def toDyadic : Pic →+ DyadicPic := (LocalizedModule.mkLinearMap powersTwo Pic).toAddMonoidHom

theorem class_survives_two_powers (n : ℕ) : (2^n) • shadowClass ≠ 0 := by
  intro h
  apply Bridge.odd_shadow_survives_all_two_powers n
  apply WeierstrassCurve.Affine.Point.toClass_injective
  simpa [shadowClass,pointClass,map_nsmul] using h

/-- Concrete nonvanishing in the actual class group with powers of two
inverted, not an assumed two-primary-kernel interface. -/
theorem dyadic_shadow_nonzero : toDyadic shadowClass ≠ 0 := by
  intro h
  have h0 : (LocalizedModule.mk shadowClass (1:powersTwo) : DyadicPic)=LocalizedModule.mk 0 1 := by
    simpa [toDyadic,LocalizedModule.mkLinearMap_apply,LocalizedModule.zero_mk] using h
  obtain ⟨s,hs⟩ := LocalizedModule.mk_eq.mp h0
  simp only [one_smul,smul_zero] at hs
  obtain ⟨n,hn⟩ := s.property
  have hsInt : (s:ℤ) • shadowClass=0 := by simpa only [Submonoid.smul_def] using hs
  have htwo : (2^n:ℤ) • shadowClass=0 := by simpa only [← hn] using hsInt
  apply class_survives_two_powers n
  exact_mod_cast htwo

/-- Finite-field torsion DOES disappear after rationalization. Keeping this
separate prevents using a nonzero finite class as a rationalized shadow. -/
theorem rationalized_shadow_zero :
    (LocalizedModule.mk shadowClass (1:nonZeroDivisors ℤ) : LocalizedModule (nonZeroDivisors ℤ) Pic)=0 := by
  rw [← LocalizedModule.zero_mk (1:nonZeroDivisors ℤ),LocalizedModule.mk_eq]
  refine ⟨⟨11,by simp [mem_nonZeroDivisors_iff_ne_zero]⟩,?_⟩
  simp only [one_smul,smul_zero]
  have h : (11:ℕ) • shadowClass=0 := by
    have h0 : (11:ℕ) • ((4:ℕ) • Bridge.S)=0 := by
      rw [← addOrderOf_dvd_iff_nsmul_eq_zero,Bridge.actual_four_shadow_order11]
    simpa [shadowClass,map_nsmul] using congrArg pointClass h0
  exact_mod_cast h
end ArithCoh.Parshin.CycleGeometry.Dyadic
