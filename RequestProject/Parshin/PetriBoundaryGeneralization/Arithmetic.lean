import RequestProject.Parshin.PicardGeneralMechanism.Defect
set_option autoImplicit false
namespace ArithCoh.Parshin.PetriBoundaryGeneralization
/-- The coefficient calculation from two degrees of the same supplied
metrized Petri line. No Noether or geometric degree identity is produced. -/
theorem petri_self_intersection (W h P H D₀ D₁ delta logj c : ℝ)
    (hN : 12*h=W+(D₀+D₁)+delta-c)
    (hP : P=W-3*h) (hj : P=H+2*D₁-logj) :
    W=4/3*H+D₀/3+3*D₁+delta/3-4/3*logj-c/3 := by linarith
/-- Equality of two independently supplied self-intersection formulas forces
this norm comparison, with its convention constants retained. -/
theorem norm_comparison_of_degree_formulas (W H D₀ D₁ delta logj logchi cP cChi : ℝ)
    (hP : W=4/3*H+D₀/3+3*D₁+delta/3-4/3*logj+cP)
    (hChi : W=4/3*H+D₀/3+3*D₁-delta-2/3*logchi+cChi) :
    logj=logchi/2+delta+3/4*(cP-cChi) := by linarith
/-- Distinguishes total-boundary excess from separating-boundary residual. -/
theorem finite_excess_consistency (I H D D₀ D₁ : ℝ)
    (hI : I=H+2*D₁) (hD : D=D₀+D₁) : I-2*D=H-2*D₀ := by rw [hI,hD]; ring
/-- The direct-section and Petri-excess ledgers are equivalent, including
an arbitrary fixed metric convention constant. -/
theorem direct_degree_iff (W I H D D₀ D₁ logPsi c : ℝ)
    (hI : I=H+2*D₁) (hD : D=D₀+D₁) :
    (3*W=4*I+D-logPsi+c) ↔ (3*W=4*H+D₀+9*D₁-logPsi+c) := by
  rw [hI,hD]
  constructor <;> intro hh <;> linarith
end ArithCoh.Parshin.PetriBoundaryGeneralization
