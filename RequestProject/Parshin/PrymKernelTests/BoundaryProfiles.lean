import RequestProject.Parshin.PrymSeparating.GramScaling
import RequestProject.Parshin.PrymG3Iteration.SymmetricGram

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
open Filter Topology

namespace ArithCoh.Parshin.PrymKernelTests
open PrymSeparating

/-!
Coordinate consequences of the supplied toric-rank models. The finite root
indices below are label/count models, not constructed geometric covers.
Their identification with Hodge source blocks, the target filtration, and
surjective associated-graded multiplication maps remains a geometric input.
All determinant and logarithmic formulas below are computed from actual
coordinate Gram matrices; no final logarithmic expansion is a hypothesis.
The normalized packet log is a log norm. Its negative has the arithmetic
degree sign, but is not asserted to be an arithmetic degree realization.
-/

/-- A rank-two Hodge block of toric rank τ has τ coordinates of norm r.
In the rank-one case the second coordinate carries that weight. -/
def toricFirstWeight (τ : Fin 3) : ℕ := if τ.val = 2 then 1 else 0
def toricSecondWeight (τ : Fin 3) : ℕ := if τ.val = 0 then 0 else 1

/-- Actual symmetric-product coordinates s²,st,t² add the two input weights. -/
def symmetricBlockWeight (τ : Fin 3) (i : Fin 3) : ℕ :=
  ![2*toricFirstWeight τ, toricFirstWeight τ+toricSecondWeight τ,
    2*toricSecondWeight τ] i

theorem symmetric_block_weights :
    symmetricBlockWeight 0 = ![0,0,0] ∧
    symmetricBlockWeight 1 = ![0,1,2] ∧
    symmetricBlockWeight 2 = ![2,2,2] := by
  constructor
  · funext i; fin_cases i <;> norm_num [symmetricBlockWeight,toricFirstWeight,toricSecondWeight]
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [symmetricBlockWeight,toricFirstWeight,toricSecondWeight]

def toricSymmetricScale (τ : Fin 3) (r : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun i => r ^ symmetricBlockWeight τ i)

/-- The symmetric quotient metric retains the middle coefficient one half. -/
def toricSymmetricGram (τ : Fin 3) (r : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  PrymG3Iteration.symmetricQuotientGram
    (r^(2*toricFirstWeight τ)) 0 0 (r^(2*toricSecondWeight τ))

/-- The weights belong to the actual symmetric quotient Gram constructed
from the rank-two tensor Gram and its symmetric lifts. -/
theorem toric_symmetric_gram_congruence (τ : Fin 3) (r : ℂ) :
    toricSymmetricGram τ r =
      toricSymmetricScale τ r * PrymG3Iteration.symmetricQuotientGram 1 0 0 1 *
        toricSymmetricScale τ r := by
  ext i j
  fin_cases τ <;> fin_cases i <;> fin_cases j <;>
    norm_num [toricSymmetricGram,toricSymmetricScale,symmetricBlockWeight,
      toricFirstWeight,toricSecondWeight,PrymG3Iteration.symmetricQuotientGram,
      Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal] <;> ring

abbrev BananaToricRoots := Fin 33 ⊕ (Fin 12 ⊕ Fin 18)
def bananaToricRank : BananaToricRoots → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))

abbrev K4ToricRoots := Fin 63
def k4ToricRank : K4ToricRoots → Fin 3 := fun _ => 2

def rootToricCount {I : Type*} [Fintype I] (τ : I → Fin 3) (g : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i => τ i = g)).card

def symmetricGradeCount {I : Type*} [Fintype I] (τ : I → Fin 3) (g : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : I × Fin 3 => symmetricBlockWeight (τ i.1) i.2 = g)).card

theorem banana_toric_rank_census :
    rootToricCount bananaToricRank 0 = 33 ∧
    rootToricCount bananaToricRank 1 = 12 ∧
    rootToricCount bananaToricRank 2 = 18 := by decide +kernel

theorem k4_toric_rank_census :
    rootToricCount k4ToricRank 0 = 0 ∧ rootToricCount k4ToricRank 1 = 0 ∧
    rootToricCount k4ToricRank 2 = 63 := by decide +kernel

/-- Each count is taken on the actual three symmetric-product coordinates
of each root-count block. No Hodge representation is inferred from labels. -/
theorem banana_symmetric_grade_census :
    symmetricGradeCount bananaToricRank 0 = 111 ∧
    symmetricGradeCount bananaToricRank 1 = 12 ∧
    symmetricGradeCount bananaToricRank 2 = 66 := by decide +kernel

theorem k4_symmetric_grade_census :
    symmetricGradeCount k4ToricRank 0 = 0 ∧
    symmetricGradeCount k4ToricRank 1 = 0 ∧
    symmetricGradeCount k4ToricRank 2 = 189 := by decide +kernel

theorem boundary_source_coordinate_ranks :
    Module.finrank ℚ (GradedCoordinates 111 12 66) = 189 ∧
    Module.finrank ℚ (GradedCoordinates 0 0 189) = 189 := by
  constructor <;> rw [graded_coordinates_rank]

theorem boundary_target_coordinate_ranks :
    Module.finrank ℚ (GradedCoordinates 4 0 2) = 6 ∧
    Module.finrank ℚ (GradedCoordinates 0 0 6) = 6 := by
  constructor <;> rw [graded_coordinates_rank]

/-- Kernel dimensions follow from the actual grade maps' surjectivity.
Their identification with geometric multiplication is not assumed here. -/
theorem banana_graded_kernel_ranks
    (f₀ : (Fin 111 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ))
    (f₁ : (Fin 12 → ℚ) →ₗ[ℚ] (Fin 0 → ℚ))
    (f₂ : (Fin 66 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
    (h₀ : Function.Surjective f₀) (h₁ : Function.Surjective f₁)
    (h₂ : Function.Surjective f₂) :
    Module.finrank ℚ (LinearMap.ker f₀) = 107 ∧
    Module.finrank ℚ (LinearMap.ker f₁) = 12 ∧
    Module.finrank ℚ (LinearMap.ker f₂) = 64 :=
  ⟨grade_kernel_rank f₀ h₀,grade_kernel_rank f₁ h₁,grade_kernel_rank f₂ h₂⟩

theorem k4_graded_kernel_rank
    (f₂ : (Fin 189 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ))
    (h₂ : Function.Surjective f₂) : Module.finrank ℚ (LinearMap.ker f₂) = 183 :=
  grade_kernel_rank f₂ h₂

theorem boundary_kernel_coordinate_ranks :
    Module.finrank ℚ (GradedCoordinates 107 12 64) = 183 ∧
    Module.finrank ℚ (GradedCoordinates 0 0 183) = 183 := by
  constructor <;> rw [graded_coordinates_rank]

abbrev BoundaryGram (n₀ n₁ n₂ : ℕ) :=
  Matrix (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂)) (Fin n₀ ⊕ (Fin n₁ ⊕ Fin n₂)) ℂ

/-- Exact determinant formulas for the actual graded congruences. Here
r=sqrt L; Gram determinants are squared determinant norms. -/
theorem banana_gram_determinants (r : ℂ)
    (E : BoundaryGram 111 12 66) (F : BoundaryGram 4 0 2)
    (K : BoundaryGram 107 12 64) :
    (gradedGram 111 12 66 r E).det = r^288*E.det ∧
    (gradedGram 4 0 2 r F).det = r^8*F.det ∧
    (gradedGram 107 12 64 r K).det = r^280*K.det :=
  ⟨graded_gram_determinant 111 12 66 r E,
    graded_gram_determinant 4 0 2 r F,graded_gram_determinant 107 12 64 r K⟩

theorem k4_gram_determinants (r : ℂ)
    (E : BoundaryGram 0 0 189) (F : BoundaryGram 0 0 6)
    (K : BoundaryGram 0 0 183) :
    (gradedGram 0 0 189 r E).det = r^756*E.det ∧
    (gradedGram 0 0 6 r F).det = r^24*F.det ∧
    (gradedGram 0 0 183 r K).det = r^732*K.det :=
  ⟨graded_gram_determinant 0 0 189 r E,
    graded_gram_determinant 0 0 6 r F,graded_gram_determinant 0 0 183 r K⟩

theorem banana_gram_log_norms (L : ℝ) (hL : 0 < L)
    (E : BoundaryGram 111 12 66) (F : BoundaryGram 4 0 2)
    (K : BoundaryGram 107 12 64)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) (hK : 0 < K.det.re) :
    Real.log (gramDeterminantNorm (gradedGram 111 12 66 (Real.sqrt L:ℂ) E)) =
      72*Real.log L+(1/2:ℝ)*Real.log E.det.re ∧
    Real.log (gramDeterminantNorm (gradedGram 4 0 2 (Real.sqrt L:ℂ) F)) =
      2*Real.log L+(1/2:ℝ)*Real.log F.det.re ∧
    Real.log (gramDeterminantNorm (gradedGram 107 12 64 (Real.sqrt L:ℂ) K)) =
      70*Real.log L+(1/2:ℝ)*Real.log K.det.re := by
  constructor
  · rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) E hE,
      Real.log_sqrt (le_of_lt hL)]; norm_num; ring
  constructor
  · rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) F hF,
      Real.log_sqrt (le_of_lt hL)]; norm_num; ring
  · rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) K hK,
      Real.log_sqrt (le_of_lt hL)]; norm_num; ring

theorem k4_gram_log_norms (L : ℝ) (hL : 0 < L)
    (E : BoundaryGram 0 0 189) (F : BoundaryGram 0 0 6)
    (K : BoundaryGram 0 0 183)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) (hK : 0 < K.det.re) :
    Real.log (gramDeterminantNorm (gradedGram 0 0 189 (Real.sqrt L:ℂ) E)) =
      189*Real.log L+(1/2:ℝ)*Real.log E.det.re ∧
    Real.log (gramDeterminantNorm (gradedGram 0 0 6 (Real.sqrt L:ℂ) F)) =
      6*Real.log L+(1/2:ℝ)*Real.log F.det.re ∧
    Real.log (gramDeterminantNorm (gradedGram 0 0 183 (Real.sqrt L:ℂ) K)) =
      183*Real.log L+(1/2:ℝ)*Real.log K.det.re := by
  constructor
  · rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) E hE,
      Real.log_sqrt (le_of_lt hL)]; norm_num; ring
  constructor
  · rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) F hF,
      Real.log_sqrt (le_of_lt hL)]; norm_num; ring
  · rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) K hK,
      Real.log_sqrt (le_of_lt hL)]; norm_num; ring

theorem banana_normalized_packet_log (L : ℝ) (hL : 0 < L)
    (E : BoundaryGram 111 12 66) (F : BoundaryGram 4 0 2)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) :
    normalizedPacketLog 63
      (Real.log (gramDeterminantNorm (gradedGram 111 12 66 (Real.sqrt L:ℂ) E)))
      (Real.log (gramDeterminantNorm (gradedGram 4 0 2 (Real.sqrt L:ℂ) F))) =
      -(2/7:ℝ)*Real.log L+(1/2:ℝ)*Real.log F.det.re-(1/63:ℝ)*Real.log E.det.re := by
  rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) E hE,
    graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) F hF,
    Real.log_sqrt (le_of_lt hL)]
  norm_num [normalizedPacketLog]
  ring

theorem k4_normalized_packet_log (L : ℝ) (hL : 0 < L)
    (E : BoundaryGram 0 0 189) (F : BoundaryGram 0 0 6)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) :
    normalizedPacketLog 63
      (Real.log (gramDeterminantNorm (gradedGram 0 0 189 (Real.sqrt L:ℂ) E)))
      (Real.log (gramDeterminantNorm (gradedGram 0 0 6 (Real.sqrt L:ℂ) F))) =
      (1/2:ℝ)*Real.log F.det.re-(1/63:ℝ)*Real.log E.det.re := by
  rw [graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) E hE,
    graded_gram_log_norm _ _ _ _ (Real.sqrt_pos.mpr hL) F hF,
    Real.log_sqrt (le_of_lt hL)]
  norm_num [normalizedPacketLog]
  ring

/-- An arbitrary prescribed target metric is retained as an exact
discrepancy. No boundedness or sign of this correction is assumed. -/
theorem banana_prescribed_metric_identity (L : ℝ) (hL : 0 < L)
    (E : BoundaryGram 111 12 66) (F : BoundaryGram 4 0 2)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) (prescribed : ℝ) :
    -normalizedPacketLog 63
      (Real.log (gramDeterminantNorm (gradedGram 111 12 66 (Real.sqrt L:ℂ) E))) prescribed =
      (2/7:ℝ)*Real.log L -
        (prescribed-Real.log (gramDeterminantNorm
          (gradedGram 4 0 2 (Real.sqrt L:ℂ) F))) -
        (1/2:ℝ)*Real.log F.det.re+(1/63:ℝ)*Real.log E.det.re := by
  have h := banana_normalized_packet_log L hL E F hE hF
  unfold normalizedPacketLog at h ⊢
  linarith

theorem k4_prescribed_metric_identity (L : ℝ) (hL : 0 < L)
    (E : BoundaryGram 0 0 189) (F : BoundaryGram 0 0 6)
    (hE : 0 < E.det.re) (hF : 0 < F.det.re) (prescribed : ℝ) :
    -normalizedPacketLog 63
      (Real.log (gramDeterminantNorm (gradedGram 0 0 189 (Real.sqrt L:ℂ) E))) prescribed =
      -(prescribed-Real.log (gramDeterminantNorm
        (gradedGram 0 0 6 (Real.sqrt L:ℂ) F))) -
        (1/2:ℝ)*Real.log F.det.re+(1/63:ℝ)*Real.log E.det.re := by
  have h := k4_normalized_packet_log L hL E F hE hF
  unfold normalizedPacketLog at h ⊢
  linarith

/-- For an actual adapted source Gram, the kernel determinant factorization
is proved by the Schur formula rather than supplied as a scalar identity.
Only the normalized source and quotient limits are inputs; the normalized
kernel limit is the conclusion. -/
theorem adapted_kernel_scaled_limit {X : Type*} {l : Filter X} {k n : ℕ}
    (K : X → Matrix (Fin k) (Fin k) ℂ)
    (C : X → Matrix (Fin k) (Fin n) ℂ)
    (T : X → Matrix (Fin n) (Fin n) ℂ) (scale : X → ℂ)
    (a b : ℕ) (ha : b ≤ a) (hK : ∀ᶠ x in l, IsUnit (K x))
    (hscale : ∀ᶠ x in l, scale x ≠ 0) {S Q : ℂ} (hQ : Q ≠ 0)
    (hs : Tendsto (fun x => (adaptedSourceGram (K x) (C x) (T x)).det /
      scale x ^ a) l (𝓝 S))
    (hq : Tendsto (fun x => (schurQuotientGram (K x) (C x) (T x)).det /
      scale x ^ b) l (𝓝 Q)) :
    Tendsto (fun x => (K x).det / scale x ^ (a-b)) l (𝓝 (S/Q)) := by
  apply kernel_scaled_limit
    (fun x => (adaptedSourceGram (K x) (C x) (T x)).det)
    (fun x => (K x).det)
    (fun x => (schurQuotientGram (K x) (C x) (T x)).det)
    scale a b ha ?_ hscale hQ hs hq
  filter_upwards [hK] with x hx
  exact adapted_source_determinant (K x) (C x) (T x) hx

/-- The banana kernel Gram exponent 140 in L (280 in sqrt L) is derived
from the actual source--Schur-quotient determinant factorization. -/
theorem banana_adapted_kernel_scaled_limit {X : Type*} {l : Filter X}
    (K : X → Matrix (Fin 183) (Fin 183) ℂ)
    (C : X → Matrix (Fin 183) (Fin 6) ℂ)
    (T : X → Matrix (Fin 6) (Fin 6) ℂ) (scale : X → ℂ)
    (hK : ∀ᶠ x in l, IsUnit (K x)) (hscale : ∀ᶠ x in l, scale x ≠ 0)
    {S Q : ℂ} (hQ : Q ≠ 0)
    (hs : Tendsto (fun x => (adaptedSourceGram (K x) (C x) (T x)).det /
      scale x ^ 288) l (𝓝 S))
    (hq : Tendsto (fun x => (schurQuotientGram (K x) (C x) (T x)).det /
      scale x ^ 8) l (𝓝 Q)) :
    Tendsto (fun x => (K x).det / scale x ^ 280) l (𝓝 (S/Q)) :=
  adapted_kernel_scaled_limit K C T scale 288 8 (by norm_num) hK hscale hQ hs hq

theorem k4_adapted_kernel_scaled_limit {X : Type*} {l : Filter X}
    (K : X → Matrix (Fin 183) (Fin 183) ℂ)
    (C : X → Matrix (Fin 183) (Fin 6) ℂ)
    (T : X → Matrix (Fin 6) (Fin 6) ℂ) (scale : X → ℂ)
    (hK : ∀ᶠ x in l, IsUnit (K x)) (hscale : ∀ᶠ x in l, scale x ≠ 0)
    {S Q : ℂ} (hQ : Q ≠ 0)
    (hs : Tendsto (fun x => (adaptedSourceGram (K x) (C x) (T x)).det /
      scale x ^ 756) l (𝓝 S))
    (hq : Tendsto (fun x => (schurQuotientGram (K x) (C x) (T x)).det /
      scale x ^ 24) l (𝓝 Q)) :
    Tendsto (fun x => (K x).det / scale x ^ 732) l (𝓝 (S/Q)) :=
  adapted_kernel_scaled_limit K C T scale 756 24 (by norm_num) hK hscale hQ hs hq

end ArithCoh.Parshin.PrymKernelTests
