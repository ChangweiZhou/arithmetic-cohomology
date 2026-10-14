import RequestProject.Parshin.MWDivisionFrobenius.FiniteDivision
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ArithCoh.Parshin.MWDivisionFrobenius.Approximation

theorem finite_constants {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ∃ C : ℝ, ∀ i ∈ s, c i ≤ C := by
  refine ⟨∑ i ∈ s, |c i|,?_⟩
  intro i hi
  exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) hi)

/-- Taking the maximum over the m^2 inverse targets preserves the height
coefficient; only the constant depends on the finite target collection. -/
theorem maximum_preserves_coefficient {ι X : Type*} (s : Finset ι) (hne : s.Nonempty)
    (proximity : ι → X → ℝ) (height : X → ℝ) (A : ℝ) (c : ι → ℝ)
    (hweak : ∀ i ∈ s, ∀ Q, proximity i Q ≤ A*height Q+c i) :
    ∃ C : ℝ, ∀ Q, s.sup' hne (fun i => proximity i Q) ≤ A*height Q+C := by
  obtain ⟨C,hC⟩ := finite_constants s c
  refine ⟨C,fun Q => Finset.sup'_le hne (fun i => proximity i Q) ?_⟩
  intro i hi
  exact (hweak i hi Q).trans (by have h := hC i hi; linarith)

theorem square_root_height_absorption (h H d C : ℝ) (hh : 0 ≤ h) (hd : 0<d)
    (hC : 0 ≤ C) (hcomp : d*h-C*(Real.sqrt h+1) ≤ H) :
    h ≤ (2/d)*H+(C^2/d^2+2*C/d) := by
  have hs := Real.sq_sqrt hh
  have hsq := sq_nonneg (d*Real.sqrt h-C)
  rw [sub_sq,mul_pow,hs] at hsq
  have hscaled := mul_le_mul_of_nonneg_right hcomp hd.le
  field_simp
  nlinarith

theorem choose_division_factor (A b ε : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) (hε : 0<ε) :
    ∃ m : ℕ, 2 ≤ m ∧ 2*A*b/(m:ℝ)^2 ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (2*A*b/ε))
  have hm2 : (2:ℝ)<m := (le_max_left _ _).trans_lt hm
  have hmb : 2*A*b/ε<(m:ℝ) := (le_max_right _ _).trans_lt hm
  have hm0 : 0<(m:ℝ) := by linarith
  refine ⟨m,by exact_mod_cast hm2.le,?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hm0)).mpr
  have hprod : 2*A*b<(m:ℝ)*ε := (div_lt_iff₀ hε).mp hmb
  have hsq : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hsq hε.le
  nlinarith

section Group
variable {G : Type*} [AddCommGroup G] [AddGroup.FG G]

/-- The needed translated-height bound is derived from the canonical
parallelogram identity and nonnegativity, not assumed as a final bound. -/
theorem translated_height_bound (height : G → ℝ) (hpos : ∀ P, 0 ≤ height P)
    (hpar : ∀ P R, height (P+R)+height (P-R)=2*height P+2*height R) (P R : G) :
    height (P-R) ≤ 2*height P+2*height R := by
  have h := hpar P R
  have hh := hpos (P+R)
  linarith

/-- Producer of the weak estimate from rootwise Roth bounds and an etale
inverse-branch maximum. The number of inverse targets enters only C. -/
theorem weak_from_inverse_targets {ι : Type*} (targets : Finset ι) (hne : targets.Nonempty)
    (canonical proximity : G → ℝ) (localProximity : ι → G → ℝ) (constants : ι → ℝ)
    (admissible : G → Prop) (m : ℕ) (R : G) (rothCoefficient degree metricConstant : ℝ)
    (hdegree : 0 ≤ degree)
    (hRoth : ∀ i ∈ targets, ∀ Q, localProximity i Q ≤ rothCoefficient*canonical Q+constants i)
    (hEtale : ∀ Q, admissible (m • Q+R) → proximity (m • Q+R) ≤
      degree*targets.sup' hne (fun i => localProximity i Q)+metricConstant) :
    ∃ C : ℝ, ∀ Q, admissible (m • Q+R) →
      proximity (m • Q+R) ≤ (degree*rothCoefficient)*canonical Q+C := by
  obtain ⟨C,hC⟩ := maximum_preserves_coefficient targets hne localProximity canonical rothCoefficient constants hRoth
  refine ⟨degree*C+metricConstant,fun Q hQ => ?_⟩
  have hm := mul_le_mul_of_nonneg_left (hC Q) hdegree
  have he := hEtale Q hQ
  nlinarith

/-- Division amplification. The weak Roth/Ridout plus etale pullback estimate
has ONE coefficient A independent of m. Its additive constants may depend
arbitrarily on m and on the coset representative. No final epsilon bound
is supplied as a hypothesis, and division stays within the same group. -/
theorem division_amplified_approximation
    (canonical parameter proximity : G → ℝ) (admissible : G → Prop)
    (A b C0 : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hParameter : ∀ P, 0 ≤ parameter P) (hCanonical : ∀ P, 0 ≤ canonical P)
    (hQuadratic : ∀ m : ℕ, ∀ Q, canonical (m • Q)=(m:ℝ)^2*canonical Q)
    (hParallelogram : ∀ P R, canonical (P+R)+canonical (P-R)=2*canonical P+2*canonical R)
    (hComparison : ∀ P, canonical P ≤ b*parameter P+C0)
    (hWeak : ∀ m : ℕ, 2 ≤ m → ∀ R : G, ∃ c : ℝ,
      ∀ Q, admissible (m • Q+R) → proximity (m • Q+R) ≤ A*canonical Q+c) :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ P, admissible P → proximity P ≤ ε*parameter P+C := by
  classical
  intro ε hε
  obtain ⟨m,hm,hsmall⟩ := choose_division_factor A b ε hA hb hε
  have hm0 : (0:ℝ)<m := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0<2) hm)
  obtain ⟨reps,hreps⟩ := Division.finite_division_representatives (G:=G) m (by omega)
  choose c hc using hWeak m hm
  obtain ⟨C,hC⟩ := finite_constants reps (fun R => c R+(2*A/(m:ℝ)^2)*canonical R)
  refine ⟨C+(2*A/(m:ℝ)^2)*C0,?_⟩
  intro P hP
  obtain ⟨R,hR,Q,hPQ⟩ := hreps P
  have hQ : canonical Q ≤ (2/(m:ℝ)^2)*canonical P+(2/(m:ℝ)^2)*canonical R := by
    have h := translated_height_bound canonical hCanonical hParallelogram P R
    have hQR : P-R=m • Q := by rw [hPQ,add_sub_cancel_right]
    rw [hQR,hQuadratic] at h
    calc
      canonical Q ≤ (2*canonical P+2*canonical R)/(m:ℝ)^2 :=
        (le_div_iff₀ (sq_pos_of_pos hm0)).mpr (by nlinarith)
      _=(2/(m:ℝ)^2)*canonical P+(2/(m:ℝ)^2)*canonical R := by ring
  have hw := hc R Q (by simpa [← hPQ] using hP)
  have hbound : A*canonical Q ≤ (2*A/(m:ℝ)^2)*canonical P+(2*A/(m:ℝ)^2)*canonical R := by
    calc
      _ ≤ A*((2/(m:ℝ)^2)*canonical P+(2/(m:ℝ)^2)*canonical R) := mul_le_mul_of_nonneg_left hQ hA
      _ = _ := by ring
  have hcomp := mul_le_mul_of_nonneg_left (hComparison P) (by positivity : 0 ≤ 2*A/(m:ℝ)^2)
  have hconstant := hC R hR
  have hslope := mul_le_mul_of_nonneg_right hsmall (hParameter P)
  rw [← hPQ] at hw
  calc
    proximity P ≤ A*canonical Q+c R := hw
    _ ≤ (2*A/(m:ℝ)^2)*canonical P+(2*A/(m:ℝ)^2)*canonical R+c R := by linarith
    _ ≤ (2*A/(m:ℝ)^2)*(b*parameter P+C0)+(2*A/(m:ℝ)^2)*canonical R+c R :=
      by linarith
    _ = (2*A*b/(m:ℝ)^2)*parameter P+(c R+(2*A/(m:ℝ)^2)*canonical R)+(2*A/(m:ℝ)^2)*C0 := by ring
    _ ≤ ε*parameter P+C+(2*A/(m:ℝ)^2)*C0 := by linarith
    _ = ε*parameter P+(C+(2*A/(m:ℝ)^2)*C0) := by ring
end Group
end ArithCoh.Parshin.MWDivisionFrobenius.Approximation
