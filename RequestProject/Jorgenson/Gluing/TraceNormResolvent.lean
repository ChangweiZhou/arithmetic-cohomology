module

public import RequestProject.Jorgenson.Gluing.TraceNorm
public import RequestProject.Jorgenson.Gluing.KreinForm

/-!
# Trace-norm bounds for differences of inverse DtN operators (gluing route, B6, item T3)

Specialisation of `Nuclear.inv_sub_inv_eq` / `Nuclear.traceNorm_inv_sub_inv_le` to the
Dirichlet-to-Neumann operators of `KreinForm`: for two form data `S_f`, `S_c` on the same
boundary space `B` (e.g. the fine and the coarse surface),

  `R_f⁻¹ − R_c⁻¹ = −R_f⁻¹ (N_f − N_c) R_c⁻¹`,
  `‖R_f⁻¹ − R_c⁻¹‖₁ ≤ ‖R_f⁻¹‖ ‖N_f − N_c‖₁ ‖R_c⁻¹‖`,

where `N = dtn` and `R⁻¹ = dtnInv`; and the same for the `λ`-families `ClosedForm.R`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open ContinuousLinearMap
open ArithCoh.Jorgenson.Gluing.Nuclear

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Krein

variable {V B H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

namespace FormData

theorem dtnInv_comp_dtn (S : FormData V B H) : S.dtnInv.comp S.dtn = ContinuousLinearMap.id ℝ B := by
  ext φ; exact S.dtnInv_dtn φ

theorem dtn_comp_dtnInv (S : FormData V B H) : S.dtn.comp S.dtnInv = ContinuousLinearMap.id ℝ B := by
  ext φ; exact S.dtn_dtnInv φ

/-- **Resolvent-difference identity** for inverse DtN operators:
`R_f⁻¹ − R_c⁻¹ = −R_f⁻¹ (N_f − N_c) R_c⁻¹`. -/
theorem dtnInv_sub_dtnInv (Sf : FormData V B H) (Sc : FormData V' B H') :
    Sf.dtnInv - Sc.dtnInv = -(Sf.dtnInv.comp ((Sf.dtn - Sc.dtn).comp Sc.dtnInv)) :=
  inv_sub_inv_eq Sf.dtnInv_comp_dtn Sc.dtn_comp_dtnInv

theorem isNuclear_dtnInv_sub_dtnInv (Sf : FormData V B H) (Sc : FormData V' B H')
    (hN : IsNuclear (Sf.dtn - Sc.dtn)) : IsNuclear (Sf.dtnInv - Sc.dtnInv) :=
  isNuclear_inv_sub_inv Sf.dtnInv_comp_dtn Sc.dtn_comp_dtnInv hN

/-- `‖R_f⁻¹ − R_c⁻¹‖₁ ≤ ‖R_f⁻¹‖ ‖N_f − N_c‖₁ ‖R_c⁻¹‖`. -/
theorem traceNorm_dtnInv_sub_dtnInv_le (Sf : FormData V B H) (Sc : FormData V' B H')
    (hN : IsNuclear (Sf.dtn - Sc.dtn)) :
    traceNorm (Sf.dtnInv - Sc.dtnInv) ≤
      ‖Sf.dtnInv‖ * traceNorm (Sf.dtn - Sc.dtn) * ‖Sc.dtnInv‖ :=
  traceNorm_inv_sub_inv_le Sf.dtnInv_comp_dtn Sc.dtn_comp_dtnInv hN

theorem abs_trace_dtnInv_sub_dtnInv_le (Sf : FormData V B H) (Sc : FormData V' B H')
    (hN : IsNuclear (Sf.dtn - Sc.dtn)) :
    |trace (Sf.dtnInv - Sc.dtnInv)| ≤
      ‖Sf.dtnInv‖ * traceNorm (Sf.dtn - Sc.dtn) * ‖Sc.dtnInv‖ :=
  abs_trace_inv_sub_inv_le Sf.dtnInv_comp_dtn Sc.dtn_comp_dtnInv hN

end FormData

namespace ClosedForm

/-- `R(λ)⁻¹ − R'(λ)⁻¹ = −R(λ)⁻¹ (R(λ) − R'(λ)) R'(λ)⁻¹` for two closed forms on the same
boundary space. -/
theorem dtnInv_sub_dtnInv (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H') {t : ℝ}
    (ht : 0 < t) :
    (Ff.toFormData t ht).dtnInv - (Fc.toFormData t ht).dtnInv =
      -((Ff.toFormData t ht).dtnInv.comp ((Ff.R t - Fc.R t).comp (Fc.toFormData t ht).dtnInv)) := by
  rw [Ff.R_of_pos ht, Fc.R_of_pos ht]; exact FormData.dtnInv_sub_dtnInv _ _

theorem isNuclear_dtnInv_sub_dtnInv (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H') {t : ℝ}
    (ht : 0 < t) (hN : IsNuclear (Ff.R t - Fc.R t)) :
    IsNuclear ((Ff.toFormData t ht).dtnInv - (Fc.toFormData t ht).dtnInv) := by
  rw [Ff.R_of_pos ht, Fc.R_of_pos ht] at hN; exact FormData.isNuclear_dtnInv_sub_dtnInv _ _ hN

theorem traceNorm_dtnInv_sub_dtnInv_le (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H')
    {t : ℝ} (ht : 0 < t) (hN : IsNuclear (Ff.R t - Fc.R t)) :
    traceNorm ((Ff.toFormData t ht).dtnInv - (Fc.toFormData t ht).dtnInv) ≤
      ‖(Ff.toFormData t ht).dtnInv‖ * traceNorm (Ff.R t - Fc.R t) *
        ‖(Fc.toFormData t ht).dtnInv‖ := by
  rw [Ff.R_of_pos ht, Fc.R_of_pos ht] at hN ⊢
  exact FormData.traceNorm_dtnInv_sub_dtnInv_le _ _ hN

end ClosedForm

end ArithCoh.Jorgenson.Gluing.Krein
