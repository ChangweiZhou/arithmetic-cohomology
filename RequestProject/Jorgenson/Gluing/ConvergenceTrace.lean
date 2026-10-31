module

public import RequestProject.Jorgenson.Gluing.TraceNormResolvent

/-!
# T6, part 1: comparison of `Tr(R⁻¹ R′)` for two forms on the same boundary space

Abstract operator theory on a real Hilbert space `B` (the two-circle trace space). For the pair
fibre/capped base the outside pieces coincide only up to the identification of the two boundary
circles (`X°` isometry, mode relabelling), i.e. up to a unitary `U : B ≃ₗᵢ B`. Here:

* `conjL U T = U T U⁻¹`, `trace_conjL` (`Tr(U A U⁻¹) = Tr A` for nuclear `A`), `norm_conjL_le`,
  `traceNorm_conjL_le`;
* `norm_inv_sub_inv_le`: `‖L_f − L_c‖ ≤ ‖L_f‖ ‖N_f − N_c‖ ‖L_c‖` (operator norm; no nuclearity);
* **`abs_trace_comp_sub_comp_le`**: `|Tr(L₁A₁) − Tr(L₂A₂)| ≤ ‖L₁ − L₂‖ ‖A₁‖₁ + ‖L₂‖ ‖A₁ − A₂‖₁`;
* **`FormData.abs_trace_dtnInv_comp_sub_le`**: for two form data `S_f, S_c` on `B`, a unitary `U`
  and nuclear `A_f, A_c`:
  `|Tr(S_f.dtnInv A_f) − Tr(S_c.dtnInv A_c)| ≤
    ‖S_f.dtnInv‖ ‖S_f.dtn − U S_c.dtn U⁻¹‖ ‖S_c.dtnInv‖ ‖A_f‖₁ + ‖S_c.dtnInv‖ ‖A_f − U A_c U⁻¹‖₁`;
* **`ClosedForm.abs_trace_dtnInv_deriv_sub_le`**: the same for `Tr(R(λ)⁻¹ R′(λ))` of two closed
  forms (`R′ = deriv R`), the per-`λ`, per-`m` estimate of T6, with uniform-invertibility bound
  `K ≥ ‖R(λ)⁻¹‖` and `M ≥ ‖R′_f(λ)‖₁` as parameters: `≤ K² a M + K b` whenever
  `‖R_f − U R_c U⁻¹‖ ≤ a` and `‖R′_f − U R′_c U⁻¹‖₁ ≤ b`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open ContinuousLinearMap
open ArithCoh.Jorgenson.Gluing.Nuclear

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Unitary conjugation -/

/-- `U` as a bounded operator. -/
abbrev uL (U : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E := (U.toContinuousLinearEquiv : E →L[ℝ] E)

/-- `U⁻¹` as a bounded operator. -/
abbrev uLinv (U : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E := (U.symm.toContinuousLinearEquiv : E →L[ℝ] E)

/-- **Unitary conjugation** `U T U⁻¹`. -/
def conjL (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) : E →L[ℝ] E := (uL U).comp (T.comp (uLinv U))

theorem uLinv_comp_uL (U : E ≃ₗᵢ[ℝ] E) : (uLinv U).comp (uL U) = ContinuousLinearMap.id ℝ E := by
  ext x; simp

theorem uL_comp_uLinv (U : E ≃ₗᵢ[ℝ] E) : (uL U).comp (uLinv U) = ContinuousLinearMap.id ℝ E := by
  ext x; simp

theorem norm_uL_le (U : E ≃ₗᵢ[ℝ] E) : ‖uL U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

theorem norm_uLinv_le (U : E ≃ₗᵢ[ℝ] E) : ‖uLinv U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

theorem conjL_comp (U : E ≃ₗᵢ[ℝ] E) (S T : E →L[ℝ] E) :
    conjL U (S.comp T) = (conjL U S).comp (conjL U T) := by
  ext x; simp [conjL]

theorem conjL_sub (U : E ≃ₗᵢ[ℝ] E) (S T : E →L[ℝ] E) :
    conjL U (S - T) = conjL U S - conjL U T := by
  ext x; simp [conjL]

theorem conjL_id (U : E ≃ₗᵢ[ℝ] E) : conjL U (ContinuousLinearMap.id ℝ E) =
    ContinuousLinearMap.id ℝ E := by
  ext x; simp [conjL]

theorem norm_conjL_le (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) : ‖conjL U T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  simp only [conjL, ContinuousLinearMap.comp_apply]
  calc ‖uL U (T (uLinv U x))‖ = ‖T (uLinv U x)‖ := by simp
    _ ≤ ‖T‖ * ‖uLinv U x‖ := T.le_opNorm _
    _ = ‖T‖ * ‖x‖ := by simp

theorem isNuclear_conjL {A : E →L[ℝ] E} (hA : IsNuclear A) (U : E ≃ₗᵢ[ℝ] E) :
    IsNuclear (conjL U A) :=
  (hA.comp_right _).comp_left _

/-- **`Tr(U A U⁻¹) = Tr A`.** -/
theorem trace_conjL {A : E →L[ℝ] E} (hA : IsNuclear A) (U : E ≃ₗᵢ[ℝ] E) :
    trace (conjL U A) = trace A := by
  rw [conjL, ← IsNuclear.trace_comp_comm (hA.comp_right (uLinv U)) (uL U),
    ContinuousLinearMap.comp_assoc, uLinv_comp_uL, ContinuousLinearMap.comp_id]

theorem traceNorm_conjL_le {A : E →L[ℝ] E} (hA : IsNuclear A) (U : E ≃ₗᵢ[ℝ] E) :
    traceNorm (conjL U A) ≤ traceNorm A := by
  calc traceNorm (conjL U A) ≤ ‖uL U‖ * traceNorm (A.comp (uLinv U)) :=
        (hA.comp_right _).traceNorm_comp_left_le _
    _ ≤ 1 * (traceNorm A * 1) :=
        mul_le_mul (norm_uL_le U) ((hA.traceNorm_comp_right_le _).trans
            (mul_le_mul_of_nonneg_left (norm_uLinv_le U) (traceNorm_nonneg _)))
          (traceNorm_nonneg _) zero_le_one
    _ = traceNorm A := by ring

/-! ### Operator-norm resolvent difference -/

/-- `‖L_f − L_c‖ ≤ ‖L_f‖ ‖N_f − N_c‖ ‖L_c‖`. -/
theorem norm_inv_sub_inv_le {Nf Nc Lf Lc : E →L[ℝ] E}
    (hf : Lf.comp Nf = ContinuousLinearMap.id ℝ E)
    (hc : Nc.comp Lc = ContinuousLinearMap.id ℝ E) :
    ‖Lf - Lc‖ ≤ ‖Lf‖ * ‖Nf - Nc‖ * ‖Lc‖ := by
  rw [inv_sub_inv_eq hf hc, norm_neg, mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

/-! ### Comparison of `Tr(L A)` -/

/-- **`|Tr(L₁A₁) − Tr(L₂A₂)| ≤ ‖L₁ − L₂‖ ‖A₁‖₁ + ‖L₂‖ ‖A₁ − A₂‖₁`.** -/
theorem abs_trace_comp_sub_comp_le {L₁ L₂ A₁ A₂ : E →L[ℝ] E} (h₁ : IsNuclear A₁)
    (h₂ : IsNuclear A₂) :
    |trace (L₁.comp A₁) - trace (L₂.comp A₂)| ≤
      ‖L₁ - L₂‖ * traceNorm A₁ + ‖L₂‖ * traceNorm (A₁ - A₂) := by
  have e : L₁.comp A₁ - L₂.comp A₂ = (L₁ - L₂).comp A₁ + L₂.comp (A₁ - A₂) := by
    ext x; simp
  have n₁ : IsNuclear ((L₁ - L₂).comp A₁) := h₁.comp_left _
  have n₂ : IsNuclear (L₂.comp (A₁ - A₂)) := (h₁.sub h₂).comp_left _
  rw [← (h₁.comp_left L₁).trace_sub (h₂.comp_left L₂), e]
  refine (n₁.add n₂).abs_trace_le.trans ((traceNorm_add_le n₁ n₂).trans ?_)
  exact add_le_add (h₁.traceNorm_comp_left_le _) ((h₁.sub h₂).traceNorm_comp_left_le _)

/-- **Comparison with a unitary identification of the boundaries.** If `L_f N_f = 1`,
`N_c L_c = 1`, then
`|Tr(L_f A_f) − Tr(L_c A_c)| ≤ ‖L_f‖ ‖N_f − U N_c U⁻¹‖ ‖L_c‖ ‖A_f‖₁ + ‖L_c‖ ‖A_f − U A_c U⁻¹‖₁`. -/
theorem abs_trace_inv_comp_sub_le (U : E ≃ₗᵢ[ℝ] E) {Nf Nc Lf Lc Af Ac : E →L[ℝ] E}
    (hf : Lf.comp Nf = ContinuousLinearMap.id ℝ E)
    (hc : Nc.comp Lc = ContinuousLinearMap.id ℝ E) (hAf : IsNuclear Af) (hAc : IsNuclear Ac) :
    |trace (Lf.comp Af) - trace (Lc.comp Ac)| ≤
      ‖Lf‖ * ‖Nf - conjL U Nc‖ * ‖Lc‖ * traceNorm Af +
        ‖Lc‖ * traceNorm (Af - conjL U Ac) := by
  have hc' : (conjL U Nc).comp (conjL U Lc) = ContinuousLinearMap.id ℝ E := by
    rw [← conjL_comp, hc, conjL_id]
  have htr : trace (Lc.comp Ac) = trace ((conjL U Lc).comp (conjL U Ac)) := by
    rw [← conjL_comp, trace_conjL (hAc.comp_left Lc)]
  rw [htr]
  refine (abs_trace_comp_sub_comp_le hAf (isNuclear_conjL hAc U)).trans ?_
  have h1 := norm_inv_sub_inv_le hf hc'
  have h2 := norm_conjL_le U Lc
  have hA := traceNorm_nonneg Af
  have hD := traceNorm_nonneg (Af - conjL U Ac)
  have : ‖Lf‖ * ‖Nf - conjL U Nc‖ * ‖conjL U Lc‖ ≤ ‖Lf‖ * ‖Nf - conjL U Nc‖ * ‖Lc‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have := mul_le_mul_of_nonneg_right (h1.trans this) hA
  have := mul_le_mul_of_nonneg_right h2 hD
  linarith

end ArithCoh.Jorgenson.Gluing.Convergence

namespace ArithCoh.Jorgenson.Gluing.Krein

open ArithCoh.Jorgenson.Gluing.Convergence

variable {V B H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **Form-data comparison.** -/
theorem FormData.abs_trace_dtnInv_comp_sub_le (Sf : FormData V B H) (Sc : FormData V' B H')
    (U : B ≃ₗᵢ[ℝ] B) {Af Ac : B →L[ℝ] B} (hAf : IsNuclear Af) (hAc : IsNuclear Ac) :
    |trace (Sf.dtnInv.comp Af) - trace (Sc.dtnInv.comp Ac)| ≤
      ‖Sf.dtnInv‖ * ‖Sf.dtn - conjL U Sc.dtn‖ * ‖Sc.dtnInv‖ * traceNorm Af +
        ‖Sc.dtnInv‖ * traceNorm (Af - conjL U Ac) :=
  abs_trace_inv_comp_sub_le U Sf.dtnInv_comp_dtn Sc.dtn_comp_dtnInv hAf hAc

/-- **The per-`λ` comparison of T6.** For two closed forms on the same boundary space, `λ > 0`,
nuclear `R′_f(λ)`, `R′_c(λ)`, a unitary `U` identifying the boundaries, and bounds
`‖R_f(λ)⁻¹‖, ‖R_c(λ)⁻¹‖ ≤ K` (uniform invertibility), `‖R′_f(λ)‖₁ ≤ M`,
`‖R_f(λ) − U R_c(λ) U⁻¹‖ ≤ a`, `‖R′_f(λ) − U R′_c(λ) U⁻¹‖₁ ≤ b`:
`|Tr(R_f⁻¹ R′_f) − Tr(R_c⁻¹ R′_c)| ≤ K² a M + K b`. -/
theorem ClosedForm.abs_trace_dtnInv_deriv_sub_le (Ff : ClosedForm V B H)
    (Fc : ClosedForm V' B H') {s : ℝ} (hs : 0 < s) (U : B ≃ₗᵢ[ℝ] B)
    (hAf : IsNuclear (deriv Ff.R s)) (hAc : IsNuclear (deriv Fc.R s)) {K M a b : ℝ}
    (hKf : ‖(Ff.toFormData s hs).dtnInv‖ ≤ K) (hKc : ‖(Fc.toFormData s hs).dtnInv‖ ≤ K)
    (hM : traceNorm (deriv Ff.R s) ≤ M)
    (ha : ‖Ff.R s - conjL U (Fc.R s)‖ ≤ a)
    (hb : traceNorm (deriv Ff.R s - conjL U (deriv Fc.R s)) ≤ b) :
    |trace ((Ff.toFormData s hs).dtnInv ∘L deriv Ff.R s) -
        trace ((Fc.toFormData s hs).dtnInv ∘L deriv Fc.R s)| ≤ K ^ 2 * a * M + K * b := by
  have h := FormData.abs_trace_dtnInv_comp_sub_le (Ff.toFormData s hs) (Fc.toFormData s hs) U
    hAf hAc
  rw [← Ff.R_of_pos hs, ← Fc.R_of_pos hs] at h
  refine h.trans ?_
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hKf
  have e1 := norm_nonneg (Ff.toFormData s hs).dtnInv
  have e2 := norm_nonneg (Fc.toFormData s hs).dtnInv
  have e3 := norm_nonneg (Ff.R s - conjL U (Fc.R s))
  have e4 := traceNorm_nonneg (deriv Ff.R s)
  have e5 := traceNorm_nonneg (deriv Ff.R s - conjL U (deriv Fc.R s))
  have t1 : ‖(Ff.toFormData s hs).dtnInv‖ * ‖Ff.R s - conjL U (Fc.R s)‖ *
      ‖(Fc.toFormData s hs).dtnInv‖ * traceNorm (deriv Ff.R s) ≤ K * a * K * M :=
    mul_le_mul (mul_le_mul (mul_le_mul hKf ha e3 hK0) hKc e2 (mul_nonneg hK0 (e3.trans ha)))
      hM e4 (mul_nonneg (mul_nonneg hK0 (e3.trans ha)) hK0)
  have t2 : ‖(Fc.toFormData s hs).dtnInv‖ *
      traceNorm (deriv Ff.R s - conjL U (deriv Fc.R s)) ≤ K * b := by gcongr
  have e6 : K * a * K * M = K ^ 2 * a * M := by ring
  linarith

end ArithCoh.Jorgenson.Gluing.Krein
