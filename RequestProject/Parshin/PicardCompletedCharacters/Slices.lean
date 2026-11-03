import RequestProject.Parshin.PicardInvariantNormalization2.BaseInjection
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedCharacters
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]
def weight (d : Fin 2 →₀ ℕ) : ZMod 3 := (d 0 : ZMod 3) - (d 1 : ZMod 3)
def slice (k : ZMod 3) : BivariateSeries R →+ BivariateSeries R where
  toFun p := fun d => if weight d = k then coeff d p else 0
  map_zero' := by
    ext d
    change (if weight d = k then (0 : R) else 0) = 0
    split_ifs <;> rfl
  map_add' p q := by
    ext d
    change (if weight d = k then coeff d (p+q) else 0) =
      (if weight d = k then coeff d p else 0) + (if weight d = k then coeff d q else 0)
    by_cases h : weight d = k <;> simp [h]
lemma slice_coeff (k : ZMod 3) (p : BivariateSeries R) (d : Fin 2 →₀ ℕ) :
    coeff d (slice k p) = if weight d = k then coeff d p else 0 := rfl
lemma weight_sub_diagonal (d : Fin 2 →₀ ℕ)
    (h : residueExponent (PicardInvariantNormalization2.diagonal 1) ≤ d) :
    weight (d - residueExponent (PicardInvariantNormalization2.diagonal 1)) = weight d := by
  have h0 := h 0
  have h1 := h 1
  simp [residueExponent,PicardInvariantNormalization2.diagonal] at h0 h1
  simp only [weight,Finsupp.tsub_apply,residueExponent,
    Finsupp.equivFunOnFinite_symm_apply_apply,PicardInvariantNormalization2.diagonal]
  change ((d 0 - 1 : ℕ) : ZMod 3) - ((d 1 - 1 : ℕ) : ZMod 3) = _
  rw [Nat.cast_sub h0,Nat.cast_sub h1]
  ring
lemma slice_uv (k : ZMod 3) (p : BivariateSeries R) :
    slice k (X 0 * X 1 * p) = X 0 * X 1 * slice k p := by
  ext d
  rw [slice_coeff,PicardInvariantNormalization2.uv_monomial,coeff_monomial_mul,
    coeff_monomial_mul]
  by_cases h : residueExponent (PicardInvariantNormalization2.diagonal 1) ≤ d
  · rw [if_pos h,if_pos h,one_mul,one_mul,slice_coeff,weight_sub_diagonal d h]
  · rw [if_neg h,if_neg h]
    split_ifs <;> rfl
lemma slice_C_mul (k : ZMod 3) (p : BivariateSeries R) (s : R) :
    slice k (C s * p) = C s * slice k p := by
  ext d
  rw [slice_coeff,coeff_C_mul,coeff_C_mul,slice_coeff]
  split_ifs <;> simp
lemma slice_node_multiple (k : ZMod 3) (s : R) (p : BivariateSeries R) :
    slice k (seriesNodeEquation s * p) = seriesNodeEquation s * slice k p := by
  simp only [seriesNodeEquation,sub_mul,map_sub,slice_uv,slice_C_mul]
end ArithCoh.Parshin.PicardCompletedCharacters
