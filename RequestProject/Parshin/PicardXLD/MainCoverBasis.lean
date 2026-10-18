import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLD
open ArithCoh.Parshin.FermatTameNormalization
variable {k : Type*} [Field k]

/-- Actual monic cubic cover algebra, with the main-component coefficients. -/
abbrev MainCover (z H : k) := KummerAlgebra k 3 (z*H^2)

instance mainCoverNontrivial (z H : k) : Nontrivial (MainCover z H) :=
  kummer_nontrivial k 3 (z*H^2) (by decide)

lemma main_root_isUnit (z H : kˣ) :
    IsUnit (kummerRoot k 3 ((z:k)*(H:k)^2)) := by
  apply (isUnit_pow_iff (n:=3) (by decide)).mp
  rw [kummerRoot_pow]
  exact ((z*(H^2)).isUnit.map (algebraMap k (MainCover (z:k) (H:k))))

def mainRootUnit (z H : kˣ) : (MainCover (z:k) (H:k))ˣ := (main_root_isUnit z H).unit

lemma mainRootUnit_spec (z H : kˣ) :
    (mainRootUnit z H : MainCover (z:k) (H:k))=kummerRoot k 3 ((z:k)*(H:k)^2) :=
  (main_root_isUnit z H).unit_spec

/-- Power-basis coordinates certify that 1 and the actual cubic root have
no nontrivial affine linear relation over the coefficient field. -/
theorem main_root_affine_relation (z H a b : k)
    (h : a • kummerRoot k 3 (z*H^2)+b • (1:MainCover z H)=0) : a=0 ∧ b=0 := by
  let B := kummerBasis k 3 (z*H^2) (by decide)
  have h0 : B 0=1 := by simp [B,kummerBasis_apply]
  have h1 : B 1=kummerRoot k 3 (z*H^2) := by simp [B,kummerBasis_apply]
  rw [←h0,←h1] at h
  have ha := congrArg (fun w : MainCover z H=>B.repr w 1) h
  have hb := congrArg (fun w : MainCover z H=>B.repr w 0) h
  constructor
  · simpa using ha
  · simpa using hb

/-- Coefficients of dz/u and H dz/u² in the actual cubic cover algebra.
This definition does not assert that dz is a geometric dualizing generator. -/
def mainCoefficients (z H : kˣ) : Fin 2→MainCover (z:k) (H:k) :=
  ![(↑((mainRootUnit z H)⁻¹):MainCover (z:k) (H:k)),
    algebraMap k _ (H:k)*(↑((mainRootUnit z H)⁻¹):MainCover (z:k) (H:k))^2]

/-- Independence of the two coefficient functions is produced from the
actual cubic power basis, without assuming a geometric differential basis. -/
theorem main_coefficient_relation (z H : kˣ) (a b : k)
    (h : a • mainCoefficients z H 0+b • mainCoefficients z H 1=0) : a=0 ∧ b=0 := by
  let U := mainRootUnit z H
  have hi : (↑(U⁻¹):MainCover (z:k) (H:k))*(U:MainCover (z:k) (H:k))=1 := U.inv_val
  have hh : algebraMap k (MainCover (z:k) (H:k)) a*(U:MainCover (z:k) (H:k))+
      algebraMap k (MainCover (z:k) (H:k)) (b*(H:k))=0 := by
    rw [map_mul]
    simp only [mainCoefficients,Matrix.cons_val_zero,Matrix.cons_val_one,Algebra.smul_def] at h
    change algebraMap k _ a*(↑(U⁻¹):MainCover (z:k) (H:k))+
      algebraMap k _ b*(algebraMap k _ (H:k)*(↑(U⁻¹):MainCover (z:k) (H:k))^2)=0 at h
    linear_combination (U:MainCover (z:k) (H:k))^2*h-
      (algebraMap k _ a*(U:MainCover (z:k) (H:k))+
       algebraMap k _ b*algebraMap k _ (H:k)*
        ((↑(U⁻¹):MainCover (z:k) (H:k))*(U:MainCover (z:k) (H:k))+1))*hi
  have hn : a • kummerRoot k 3 ((z:k)*(H:k)^2)+
      (b*(H:k)) • (1:MainCover (z:k) (H:k))=0 := by
    simpa [Algebra.smul_def,U,mainRootUnit_spec] using hh
  obtain ⟨ha,hb⟩ := main_root_affine_relation (z:k) (H:k) a (b*(H:k)) hn
  exact ⟨ha,(mul_eq_zero.mp hb).resolve_right (Units.ne_zero H)⟩

theorem main_coefficients_linearIndependent (z H : kˣ) :
    LinearIndependent k (mainCoefficients z H) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hh : g 0 • mainCoefficients z H 0+g 1 • mainCoefficients z H 1=0 := by
    simpa [Fin.sum_univ_succ] using hg
  obtain ⟨h0,h1⟩ := main_coefficient_relation z H (g 0) (g 1) hh
  fin_cases i
  · exact h0
  · exact h1

end ArithCoh.Parshin.PicardXLD
