import RequestProject.Parshin.PicardToricIntegration.CompletedChart
import Mathlib.RingTheory.MvPowerSeries.Substitution
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeQuadraticCoordinates
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]
def plusVariables : Fin 2 → BivariateSeries R := ![X 0 + X 1,X 1]
def minusVariables : Fin 2 → BivariateSeries R := ![X 0 - X 1,X 1]
lemma plus_hasSubst : HasSubst (plusVariables (R := R)) :=
  hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [plusVariables])
lemma minus_hasSubst : HasSubst (minusVariables (R := R)) :=
  hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [minusVariables])
def plusMap : BivariateSeries R →ₐ[R] BivariateSeries R := substAlgHom plus_hasSubst
def minusMap : BivariateSeries R →ₐ[R] BivariateSeries R := substAlgHom minus_hasSubst
lemma plusMap_X (i : Fin 2) : plusMap (X i : BivariateSeries R) = plusVariables i :=
  substAlgHom_X _ _
lemma minusMap_X (i : Fin 2) : minusMap (X i : BivariateSeries R) = minusVariables i :=
  substAlgHom_X _ _
lemma minus_plus (p : BivariateSeries R) : minusMap (plusMap p) = p := by
  simp only [plusMap,minusMap,coe_substAlgHom]
  rw [subst_comp_subst_apply (plus_hasSubst (R := R)) (minus_hasSubst (R := R))]
  have hm : (fun i : Fin 2 => minusMap (plusVariables (R := R) i)) =
      (X : Fin 2 → BivariateSeries R) := by
    funext i
    fin_cases i
    · change minusMap ((X 0 : BivariateSeries R)+X 1) = X 0
      rw [map_add,minusMap_X,minusMap_X]
      simp [minusVariables]
    · exact minusMap_X 1
  have h : (fun i : Fin 2 => subst (R := R) (minusVariables (R := R))
      (plusVariables (R := R) i)) = (X : Fin 2 → BivariateSeries R) := by
    simpa only [minusMap,coe_substAlgHom] using hm
  rw [h,subst_self]
  rfl
lemma plus_minus (p : BivariateSeries R) : plusMap (minusMap p) = p := by
  simp only [plusMap,minusMap,coe_substAlgHom]
  rw [subst_comp_subst_apply (minus_hasSubst (R := R)) (plus_hasSubst (R := R))]
  have hm : (fun i : Fin 2 => plusMap (minusVariables (R := R) i)) =
      (X : Fin 2 → BivariateSeries R) := by
    funext i
    fin_cases i
    · change plusMap ((X 0 : BivariateSeries R)-X 1) = X 0
      rw [map_sub,plusMap_X,plusMap_X]
      simp [plusVariables]
    · exact plusMap_X 1
  have h : (fun i : Fin 2 => subst (R := R) (plusVariables (R := R))
      (minusVariables (R := R) i)) = (X : Fin 2 → BivariateSeries R) := by
    simpa only [plusMap,coe_substAlgHom] using hm
  rw [h,subst_self]
  rfl
/-- A genuine change of formal coordinates, not just a polynomial identity. -/
def linearChange : BivariateSeries R ≃ₐ[R] BivariateSeries R where
  toFun := plusMap
  invFun := minusMap
  left_inv := minus_plus
  right_inv := plus_minus
  map_mul' := plusMap.map_mul
  map_add' := plusMap.map_add
  commutes' := plusMap.commutes

/-- Under T=U+V, UV-s becomes the negative monic quadratic in V. -/
lemma quadratic_equation (s : R) :
    minusMap (seriesNodeEquation s) = -((X 1 : BivariateSeries R)^2-X 0*X 1+C s) := by
  simp only [seriesNodeEquation,map_sub,map_mul,minusMap_X,minusVariables,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  have hc : minusMap (C s : BivariateSeries R) = C s := minusMap.commutes s
  rw [hc]
  ring
end ArithCoh.Parshin.PicardNodeQuadraticCoordinates
