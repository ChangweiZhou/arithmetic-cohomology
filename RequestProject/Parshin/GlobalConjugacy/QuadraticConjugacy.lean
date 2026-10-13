import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! Actual universal quadratic algebras, not merely equality of square classes.
Irreducibility and realization as the published number fields remain external.
The coefficient automorphism is an explicit parameter. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.GlobalConjugacy.QuadraticConjugacy
variable {K : Type*} [Field K]
def quad (a : K) : K[X] := X^2-C a

theorem root_square (a : K) : (AdjoinRoot.root (quad a))^2=AdjoinRoot.of (quad a) a := by
  have h := AdjoinRoot.eval₂_root (quad a)
  simp only [quad, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.mp h

def forward (tau : K ≃+* K) (a b W : K) (h : tau a=b*W^2) :
    AdjoinRoot (quad a) →+* AdjoinRoot (quad b) :=
  AdjoinRoot.lift ((AdjoinRoot.of (quad b)).comp tau.toRingHom)
    (AdjoinRoot.of (quad b) W*AdjoinRoot.root (quad b)) (by
      change eval₂ ((AdjoinRoot.of (quad b)).comp tau.toRingHom)
        (AdjoinRoot.of (quad b) W*AdjoinRoot.root (quad b)) (X^2-C a)=0
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, RingHom.comp_apply]
      change (AdjoinRoot.of (quad b) W*AdjoinRoot.root (quad b))^2-AdjoinRoot.of (quad b) (tau a)=0
      rw [mul_pow, root_square, h, map_mul, map_pow]
      ring)

theorem forward_on_root (tau : K ≃+* K) (a b W : K) (h : tau a=b*W^2) :
    forward tau a b W h (AdjoinRoot.root (quad a))=
      AdjoinRoot.of (quad b) W*AdjoinRoot.root (quad b) := by
  exact AdjoinRoot.lift_root _

theorem forward_on_base (tau : K ≃+* K) (a b W : K) (h : tau a=b*W^2) (x : K) :
    forward tau a b W h (AdjoinRoot.of (quad a) x)=AdjoinRoot.of (quad b) (tau x) := by
  exact AdjoinRoot.lift_of _

theorem reverse_relation (tau : K ≃+* K) (a b W : K) (hW : W ≠ 0)
    (h : tau a=b*W^2) : tau.symm b=a*(tau.symm W)⁻¹^2 := by
  have hh := congrArg tau.symm h
  simp only [RingEquiv.symm_apply_apply, map_mul, map_pow] at hh
  have hn : tau.symm W ≠ 0 := by simpa using hW
  field_simp
  linear_combination -hh

/-- Extends the coefficient automorphism with sqrt(a) -> W sqrt(b). -/
def conjugacy (tau : K ≃+* K) (a b W : K) (hW : W ≠ 0) (h : tau a=b*W^2) :
    AdjoinRoot (quad a) ≃+* AdjoinRoot (quad b) := by
  let f := forward tau a b W h
  let g := forward tau.symm b a ((tau.symm W)⁻¹) (reverse_relation tau a b W hW h)
  have hn : tau.symm W ≠ 0 := by simpa using hW
  apply RingEquiv.ofHomInv f g
  · apply AdjoinRoot.ringHom_ext
    · ext x
      simp [f,g,RingHom.comp_apply, forward_on_base]
    · simp only [RingHom.comp_apply, f,g, forward_on_root, map_mul, forward_on_base,
        map_inv₀, RingEquiv.apply_symm_apply, RingHom.id_apply]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hW, map_one, one_mul]
  · apply AdjoinRoot.ringHom_ext
    · ext x
      simp [f,g,RingHom.comp_apply, forward_on_base]
    · simp only [RingHom.comp_apply, f,g, forward_on_root, map_mul, forward_on_base,
        RingHom.id_apply]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]

section NumberFields
variable (a b : K) [Fact (Irreducible (quad a))] [Fact (Irreducible (quad b))]
  [NumberField (AdjoinRoot (quad a))] [NumberField (AdjoinRoot (quad b))]

theorem conjugate_discriminants (tau : K ≃+* K) (W : K) (hW : W ≠ 0)
    (h : tau a=b*W^2) :
    NumberField.discr (AdjoinRoot (quad a))=NumberField.discr (AdjoinRoot (quad b)) :=
  NumberField.discr_eq_discr_of_ringEquiv _ (conjugacy tau a b W hW h)

theorem conjugate_normalized_cost (tau : K ≃+* K) (W : K) (hW : W ≠ 0)
    (h : tau a=b*W^2) (degree : ℝ) :
    Real.log |(NumberField.discr (AdjoinRoot (quad a)) : ℝ)|/degree=
      Real.log |(NumberField.discr (AdjoinRoot (quad b)) : ℝ)|/degree := by
  rw [conjugate_discriminants a b tau W hW h]
end NumberFields

end ArithCoh.Parshin.GlobalConjugacy.QuadraticConjugacy
