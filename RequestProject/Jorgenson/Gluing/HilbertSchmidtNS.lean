module

public import RequestProject.Jorgenson.Gluing.HilbertSchmidtAnnulus
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityMod

/-!
# The flat-neck NS fibre: the Poisson operator `P(λ)` is HS modulo the outside piece (B6)

For the flat-neck NS two-circle form `plumbingSpinTwoCircleClosedForm …` of a plumbing fibre,
the unconditional splitting `nsTwoCircle_R_eq_add_annulus''`
(`R(μ) = R_out(μ) + 2π • annulusDtNOp ½ μ L`, `L = log(ρ₂/ρ₁)`) and the explicit annulus diagonal
bound (`HilbertSchmidtAnnulus.annulusDtNOp_diag_sum_ne_top`) reduce the Hilbert–Schmidt property of
the fibre Poisson operator `P(t)` to the **outside diagonal sum**
`Σ_k ⟪(R_out(t) − R_out(s)) b_k, b_k⟫ < ∞` (`b = twoCircleBasis`, `0 < s < t`):
`nsTwoCircle_isHilbertSchmidt_P_of_outside`. With `P(t)` HS, the Krein trace identity
`Tr(G_t − G_{D,t}) = Tr(R(t)⁻¹ R′(t))` holds on the fibre (`nsTwoCircle_trace_identity_of_outside`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ENNReal ContDiff Topology
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

section NSHS

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

set_option maxHeartbeats 1000000 in
/-- **The NS fibre Poisson operator `P(t)` is Hilbert–Schmidt, given the outside diagonal sum.**
The annulus contribution is proved (explicit modes); only the outside piece remains. -/
theorem nsTwoCircle_isHilbertSchmidt_P_of_outside {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hout : ∑' k, ENNReal.ofReal
      ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R t -
          (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R s) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ ≠ ⊤) :
    IsHilbertSchmidt
      ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).P t) :=
  isHilbertSchmidt_P_of_R_eq_add_annulus (τ := 1 / 2) (by norm_num) (by norm_num)
    (annLength_pos τ h₁ h₁₂ h₂) (fun μ => (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ)
    hs hst
    (nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ (hs.trans hst))
    (nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hs) hout

set_option maxHeartbeats 1000000 in
/-- **Krein trace identity on the NS fibre**, given the outside diagonal sum:
`G_t − G_{D,t}` and `R′(t)` are nuclear and `Tr(G_t − G_{D,t}) = Tr(R(t)⁻¹ R′(t))`. -/
theorem nsTwoCircle_trace_identity_of_outside {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hout : ∑' k, ENNReal.ofReal
      ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R t -
          (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R s) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ ≠ ⊤) :
    let F := plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
    IsNuclear ((F.toFormData t (hs.trans hst)).resolvent -
        (F.toFormData t (hs.trans hst)).dirichletResolvent) ∧
      IsNuclear (deriv F.R t) ∧
      trace ((F.toFormData t (hs.trans hst)).resolvent -
          (F.toFormData t (hs.trans hst)).dirichletResolvent) =
        trace ((F.toFormData t (hs.trans hst)).dtnInv ∘L deriv F.R t) :=
  ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs _ (hs.trans hst)
    (nsTwoCircle_isHilbertSchmidt_P_of_outside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      hs hst hout)

end NSHS

end ArithCoh.Jorgenson.Gluing.CollarDtN
