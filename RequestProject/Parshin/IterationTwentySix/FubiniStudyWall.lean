import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-! Actual primitive integral coordinate pair (N,1) and its Euclidean
Fubini–Study coordinate norms. This proves the local/global countermodel;
no projective arithmetic scheme or Hodge-bundle identification is claimed. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentySix

def homogeneousPoint (N : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![N,1]
def fsSectionNorm (N : ℝ) (i : Fin 2) : ℝ := ‖homogeneousPoint N i‖ / ‖homogeneousPoint N‖
def fsHeight (N : ℝ) : ℝ := Real.log ‖homogeneousPoint N‖

theorem homogeneousPoint_norm (N : ℝ) : ‖homogeneousPoint N‖=Real.sqrt (N^2+1) := by
  simp [EuclideanSpace.norm_eq,homogeneousPoint,Fin.sum_univ_two,Real.norm_eq_abs]

theorem fsNorm_coordinates (N : ℝ) :
    fsSectionNorm N 0=|N|/Real.sqrt (N^2+1) ∧
    fsSectionNorm N 1=1/Real.sqrt (N^2+1) := by
  simp only [fsSectionNorm,homogeneousPoint_norm]
  simp [homogeneousPoint,Real.norm_eq_abs]

theorem primitive_coordinate_ideal (N : ℤ) : Ideal.span ({N,1} : Set ℤ)=⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span (by simp)

theorem no_common_prime_zero (N p : ℤ) (hp : p ≠ 1) (hpm : p ≠ -1) :
    ¬ (p ∣ N ∧ p ∣ 1) := by
  intro h
  have hu := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr h.2)
  exact hu.elim hp hpm

theorem fsHeight_formula (N : ℝ) : fsHeight N=(1/2)*Real.log (N^2+1) := by
  have hp : 0<N^2+1 := by positivity
  rw [fsHeight,homogeneousPoint_norm,Real.log_sqrt hp.le]
  ring

/-- The section with no finite zero has precisely the entire negative log
metric cost. Taking a large section at infinity loses this same choice. -/
theorem fsHeight_small_section (N : ℝ) : fsHeight N= -Real.log (fsSectionNorm N 1) := by
  rw [(fsNorm_coordinates N).2,one_div,Real.log_inv,neg_neg]
  rw [fsHeight,homogeneousPoint_norm]

theorem fs_large_section_uniform {N : ℝ} (hN : 1≤N) :
    1/Real.sqrt 2 ≤ fsSectionNorm N 0 := by
  have hp : 0<N := by linarith
  have hsq : 0<N^2+1 := by positivity
  have hden : 0<Real.sqrt (N^2+1) := Real.sqrt_pos.mpr hsq
  have htwo : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm := Real.sq_sqrt hsq.le
  have ht := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hn : 1≤N^2 := by nlinarith
  have hprod : 0≤N*Real.sqrt 2 := by positivity
  have hprod2 : (N*Real.sqrt 2)^2=2*N^2 := by nlinarith [ht]
  have hcompare : Real.sqrt (N^2+1) ≤ N*Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg (N^2+1)]
  rw [(fsNorm_coordinates N).1,abs_of_pos hp]
  exact (div_le_div_iff₀ htwo hden).mpr (by simpa [mul_comm] using hcompare)

theorem fsHeight_ge_log {N : ℝ} (hN : 1≤N) : Real.log N ≤ fsHeight N := by
  have hp : 0<N := by linarith
  have hsq : 0<N^2+1 := by positivity
  have hcompare : N ≤ Real.sqrt (N^2+1) := by
    nlinarith [Real.sq_sqrt hsq.le,Real.sqrt_nonneg (N^2+1)]
  rw [fsHeight,homogeneousPoint_norm]
  exact Real.log_le_log hp hcompare

/-- Integral primitive points have unbounded height despite a uniformly large
archimedean section and a globally unit coordinate ideal. -/
theorem fsHeight_unbounded : ∀ H : ℝ, ∃ N : ℕ,
    Ideal.span ({(N:ℤ),1} : Set ℤ)=⊤ ∧
    1/Real.sqrt 2 ≤ fsSectionNorm (N:ℝ) 0 ∧ H < fsHeight (N:ℝ) := by
  intro H
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (Real.exp H))
  have h1 : 1<(N:ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have he : Real.exp H < (N:ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hl := Real.log_lt_log (Real.exp_pos H) he
  rw [Real.log_exp] at hl
  exact ⟨N,primitive_coordinate_ideal _,fs_large_section_uniform h1.le,
    lt_of_lt_of_le hl (fsHeight_ge_log h1.le)⟩

/-- The finite contribution of the large coordinate is an actual prime
factorization sum. Its equality with log N is the product formula over Q. -/
def finiteCoordinateCost (N : ℕ) : ℝ :=
  N.factorization.sum (fun p t => (t:ℝ)*Real.log (p:ℝ))

theorem finiteCoordinateCost_eq_log (N : ℕ) : finiteCoordinateCost N=Real.log (N:ℝ) :=
  (Real.log_nat_eq_sum_factorization N).symm

theorem large_section_height_identity {N : ℕ} (hN : 0<N) :
    fsHeight (N:ℝ)=finiteCoordinateCost N-Real.log (fsSectionNorm (N:ℝ) 0) := by
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  have hs : 0<Real.sqrt ((N:ℝ)^2+1) := Real.sqrt_pos.mpr (by positivity)
  rw [finiteCoordinateCost_eq_log,(fsNorm_coordinates _).1,abs_of_pos hp,
    Real.log_div hp.ne' hs.ne',fsHeight,homogeneousPoint_norm]
  ring

/-- The two different sections give the same global height only after their
own finite and archimedean contributions are kept correlated. -/
theorem two_section_global_costs_agree {N : ℕ} (hN : 0<N) :
    finiteCoordinateCost N-Real.log (fsSectionNorm (N:ℝ) 0)=
      -Real.log (fsSectionNorm (N:ℝ) 1) := by
  rw [← large_section_height_identity hN,← fsHeight_small_section]

end ArithCoh.Parshin.IterationTwentySix
