import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section
namespace ArithCoh.Parshin.ThicknessErratum
open ArithCoh.Parshin.FermatTameNormalization
variable {R : Type*} [CommRing R] [Nontrivial R]

abbrev Quadratic (c : R) := KummerAlgebra R 2 c
def quadRoot (c : R) : Quadratic c := kummerRoot R 2 c
def quadBasis (c : R) : Module.Basis (Fin 2) R (Quadratic c) := kummerBasis R 2 c (by decide)
lemma quadBasis_apply (c : R) (i : Fin 2) : quadBasis c i=quadRoot c^i.val := by
  exact kummerBasis_apply R 2 c (by decide) i
lemma quadRoot_sq (c : R) : quadRoot c^2=c • (1:Quadratic c) := by
  rw [quadRoot,kummerRoot_pow]; simp [Algebra.smul_def]

lemma quadRoot_mul (c : R) : quadRoot c*quadRoot c=c • (1:Quadratic c) := by
  simpa [pow_two] using quadRoot_sq c

def quadResidue (c : R) : Quadratic c →ₗ[R] R := (quadBasis c).coord 1
lemma quadResidue_basis (c : R) (i : Fin 2) :
    quadResidue c (quadBasis c i)=if i=1 then 1 else 0 := by
  simp [quadResidue,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
lemma quadResidue_one (c : R) : quadResidue c 1=0 := by
  have h := quadResidue_basis c 0
  simpa [quadBasis_apply] using h
lemma quadResidue_root (c : R) : quadResidue c (quadRoot c)=1 := by
  have h := quadResidue_basis c 1
  simpa [quadBasis_apply] using h
lemma quadResidue_sq (c : R) : quadResidue c (quadRoot c^2)=0 := by
  rw [quadRoot_sq,map_smul,quadResidue_one]; simp

def quadCompanion (c : R) : Matrix (Fin 2) (Fin 2) R := !![0,c;1,0]
lemma quadCompanion_actual (c : R) :
    Algebra.leftMulMatrix (quadBasis c) (quadRoot c)=quadCompanion c := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,quadBasis_apply]
  fin_cases j
  · have hp : quadRoot c*quadRoot c^0=quadBasis c 1 := by rw [quadBasis_apply]; simp
    rw [hp]; fin_cases i <;> simp [quadCompanion]
  · have hp : quadRoot c*quadRoot c^1=c • quadBasis c 0 := by
      rw [quadBasis_apply]; simpa [pow_two] using quadRoot_sq c
    rw [hp]; fin_cases i <;> simp [quadCompanion]

lemma quadTrace_power (c : R) (n : ℕ) :
    Algebra.trace R (Quadratic c) (quadRoot c^n)=Matrix.trace (quadCompanion c^n) := by
  rw [Algebra.trace_eq_matrix_trace (quadBasis c),map_pow,quadCompanion_actual]

def quadDifferent (c : R) : Quadratic c := (2:R) • quadRoot c

theorem quadTrace_residue (c : R) (g : Quadratic c) :
    Algebra.trace R (Quadratic c) g=quadResidue c (quadDifferent c*g) := by
  have he : Algebra.trace R (Quadratic c)=
      (quadResidue c).comp (LinearMap.mulLeft R (quadDifferent c)) := by
    apply (quadBasis c).ext
    intro i
    rw [LinearMap.comp_apply,LinearMap.mulLeft_apply,quadBasis_apply,quadTrace_power]
    fin_cases i
    · simp [quadDifferent,quadResidue_root,quadCompanion,Matrix.trace,Fin.sum_univ_two]
    · simp [quadDifferent,←pow_two,quadResidue_sq,quadCompanion,Matrix.trace,Fin.sum_univ_two]
  exact LinearMap.congr_fun he g

/-- Actual coefficient-pairing matrix, including ramified or nonreduced fibres. -/
theorem quadratic_residue_gram (c : R) :
    (fun i j : Fin 2 => quadResidue c (quadBasis c i*quadBasis c j))=!![0,1;1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadBasis_apply,pow_two,quadResidue_one,quadResidue_root,←pow_two,quadResidue_sq]

theorem quadratic_trace_gram (c : R) :
    Algebra.traceMatrix R (quadBasis c)=!![2,0;0,2*c] := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,quadTrace_residue]
  fin_cases i <;> fin_cases j <;>
    simp [quadBasis_apply,quadDifferent,
      Algebra.smul_mul_assoc,Algebra.mul_smul_comm,quadRoot_mul,quadResidue_one,quadResidue_root] <;> ring

theorem quadratic_gram_determinants (c : R) :
    (Algebra.traceMatrix R (quadBasis c)).det=4*c ∧
    Matrix.det (fun i j : Fin 2 => quadResidue c (quadBasis c i*quadBasis c j)) = -1 := by
  rw [quadratic_trace_gram,quadratic_residue_gram]
  simp [Matrix.det_fin_two]; ring

theorem quadDifferent_derivative (c : R) :
    (Polynomial.aeval (quadRoot c)) (kummerPolynomial R 2 c).derivative=quadDifferent c := by
  simp [kummerPolynomial,quadDifferent,Polynomial.derivative_pow,Algebra.smul_def]

section Fraction
variable {F : Type*} [Field F]
def quadCodifferent (c : F) : Quadratic c := (1/(2*c)) • quadRoot c

theorem quadratic_different_inverse (c : F) (hc : c ≠ 0) (h2 : (2:F) ≠ 0) :
    quadDifferent c*quadCodifferent c=1 := by
  unfold quadDifferent quadCodifferent
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,←pow_two,quadRoot_sq,smul_smul,smul_smul]
  have h : (2:F)*(1/(2*c))*c=1 := by field_simp
  rw [h,one_smul]

theorem quadratic_trace_residue_fraction (c : F) (hc : c ≠ 0) (h2 : (2:F) ≠ 0)
    (g : Quadratic c) : quadResidue c g=Algebra.trace F (Quadratic c) (quadCodifferent c*g) := by
  rw [quadTrace_residue,←mul_assoc,quadratic_different_inverse c hc h2,one_mul]

end Fraction
end ArithCoh.Parshin.ThicknessErratum
