import RequestProject.Parshin.PrymSeparating.NormCorrection
import RequestProject.Parshin.PrymSeparating.Grades
import RequestProject.Parshin.PrymSeparating.SchurDeterminant
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparating

/-- Actual congruence matrix in a three-grade frame. For a real scaling
parameter the two diagonal factors are adjoints. -/
def gradedGram (n₀ n₁ n₂ : ℕ) (r : ℂ)
    (G : Matrix (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂))
      (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂)) ℂ) :=
  gradeScale n₀ n₁ n₂ r * G * gradeScale n₀ n₁ n₂ r

theorem graded_gram_determinant (n₀ n₁ n₂ : ℕ) (r : ℂ)
    (G : Matrix (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂))
      (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂)) ℂ) :
    (gradedGram n₀ n₁ n₂ r G).det = r^(2*(n₁+2*n₂))*G.det := by
  simp only [gradedGram,Matrix.det_mul,grade_scale_det]
  rw [show 2*(n₁+2*n₂)=(n₁+2*n₂)+(n₁+2*n₂) by omega,pow_add]
  ring

theorem separating_source_gram_determinant (r : ℂ)
    (G : Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ) :
    (gradedGram 99 45 45 r G).det=r^270*G.det :=
  graded_gram_determinant 99 45 45 r G

theorem separating_kernel_gram_determinant (r : ℂ)
    (G : Matrix (Fin 95 ⊕ (Fin 44 ⊕ Fin 44))
      (Fin 95 ⊕ (Fin 44 ⊕ Fin 44)) ℂ) :
    (gradedGram 95 44 44 r G).det=r^264*G.det :=
  graded_gram_determinant 95 44 44 r G

/-- Determinant norm computed from an actual Gram matrix. -/
def gramDeterminantNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) : ℝ := Real.sqrt G.det.re

theorem graded_real_gram_determinant (n₀ n₁ n₂ : ℕ) (r : ℝ)
    (G : Matrix (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂))
      (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂)) ℂ) :
    (gradedGram n₀ n₁ n₂ (r:ℂ) G).det.re = r^(2*(n₁+2*n₂))*G.det.re := by
  rw [graded_gram_determinant]
  simp [←Complex.ofReal_pow]

/-- The logarithmic norm exponent is derived from Gram congruence;
it is not supplied as a logarithmic asymptotic hypothesis. -/
theorem graded_gram_log_norm (n₀ n₁ n₂ : ℕ) (r : ℝ) (hr : 0 < r)
    (G : Matrix (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂))
      (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂)) ℂ) (hG : 0 < G.det.re) :
    Real.log (gramDeterminantNorm (gradedGram n₀ n₁ n₂ (r:ℂ) G)) =
      (n₁+2*n₂:ℕ)*Real.log r + (1/2:ℝ)*Real.log G.det.re := by
  unfold gramDeterminantNorm
  rw [graded_real_gram_determinant,Real.log_sqrt (by positivity),
    Real.log_mul (pow_ne_zero _ (ne_of_gt hr)) (ne_of_gt hG),Real.log_pow]
  push_cast
  ring

/-- The separating coefficient computed from two actual graded Gram models.
Identification of these models with geometric Hodge Grams remains separate. -/
theorem separating_graded_packet_log (r : ℝ) (hr : 0 < r)
    (E : Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (F : Matrix (Fin 4 ⊕ (Fin 1 ⊕ Fin 1))
      (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) ℂ)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) :
    normalizedPacketLog 63
      (Real.log (gramDeterminantNorm (gradedGram 99 45 45 (r:ℂ) E)))
      (Real.log (gramDeterminantNorm (gradedGram 4 1 1 (r:ℂ) F))) =
      -(9/7:ℝ)*Real.log r+(1/2:ℝ)*Real.log F.det.re-(1/63:ℝ)*Real.log E.det.re := by
  rw [graded_gram_log_norm 99 45 45 r hr E hE,graded_gram_log_norm 4 1 1 r hr F hF]
  norm_num [normalizedPacketLog]
  ring

theorem separating_graded_packet_log_sqrt (L : ℝ) (hL : 0 < L)
    (E : Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (F : Matrix (Fin 4 ⊕ (Fin 1 ⊕ Fin 1))
      (Fin 4 ⊕ (Fin 1 ⊕ Fin 1)) ℂ)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) :
    normalizedPacketLog 63
      (Real.log (gramDeterminantNorm (gradedGram 99 45 45 (Real.sqrt L:ℂ) E)))
      (Real.log (gramDeterminantNorm (gradedGram 4 1 1 (Real.sqrt L:ℂ) F))) =
      -(9/14:ℝ)*Real.log L+(1/2:ℝ)*Real.log F.det.re-(1/63:ℝ)*Real.log E.det.re := by
  rw [separating_graded_packet_log (Real.sqrt L) (Real.sqrt_pos.mpr hL) E F hE hF,
    Real.log_sqrt (le_of_lt hL)]
  ring

/-- General quotient rule for determinant exponents. The exact factorization
must be supplied by an actual adapted Gram identity, such as
`adapted_source_determinant`; no kernel asymptotic is assumed. -/
theorem kernel_scaled_limit {X : Type*} {l : Filter X}
    (s k q r : X → ℂ) (a b : ℕ) (ha : b ≤ a)
    (hfac : ∀ᶠ x in l, s x=k x*q x)
    (hr : ∀ᶠ x in l, r x≠0)
    {S Q : ℂ} (hQ : Q≠0)
    (hs : Tendsto (fun x => s x/(r x)^a) l (𝓝 S))
    (hq : Tendsto (fun x => q x/(r x)^b) l (𝓝 Q)) :
    Tendsto (fun x => k x/(r x)^(a-b)) l (𝓝 (S/Q)) := by
  have hq0 : ∀ᶠ x in l, q x/(r x)^b≠0 := hq.eventually_ne hQ
  apply (hs.div hq hQ).congr'
  filter_upwards [hfac,hr,hq0] with x hx hrx hqx
  have hqx' : q x≠0 := by intro h; simp [h] at hqx
  change (s x/(r x)^a)/(q x/(r x)^b)=k x/(r x)^(a-b)
  rw [hx,show a=(a-b)+b by omega,pow_add]
  field_simp
  simp only [Nat.add_sub_cancel]

/-- The separating exponent 132 for determinant norms follows from source
135 and quotient 3, via the actual determinant factorization. -/
theorem separating_kernel_scaled_limit {X : Type*} {l : Filter X}
    (s k q r : X → ℂ)
    (hfac : ∀ᶠ x in l, s x=k x*q x)
    (hr : ∀ᶠ x in l, r x≠0)
    {S Q : ℂ} (hQ : Q≠0)
    (hs : Tendsto (fun x => s x/(r x)^270) l (𝓝 S))
    (hq : Tendsto (fun x => q x/(r x)^6) l (𝓝 Q)) :
    Tendsto (fun x => k x/(r x)^264) l (𝓝 (S/Q)) :=
  kernel_scaled_limit s k q r 270 6 (by norm_num) hfac hr hQ hs hq

end ArithCoh.Parshin.PrymSeparating
