module

public import RequestProject.Theta.Support.RiemannCorr
public import RequestProject.Theta.Support.RiemannThetaDeriv
public import RequestProject.Theta.Surface.WedgeIntegral
public import RequestProject.Theta.Surface.HarmonicConstant

/-!
# Riemann's theorem, layer R6 (auxiliary): the correction 2-form and regularity

Plan step R6 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* `holForm_cocycle`: `ωᵢ(z) = τ′(z) ωⱼ(τ z)`;
* `corrDensity m k i z = −π Σ_l (Y⁻¹)_{kl} conj(ω_l) ω_k` — the chart density of the global
  smooth 2-form `∂̄G_k ∧ ω_k` (`G_k` the corrected log-derivative): `corrDensity_cocycle`,
  `corrDensity_continuousOn`;
* **`sum_corrDensity_eq`**: `Σ_k ∫_M corrDensity k = −π g` (from `formInner_normalizedBasis`,
  `⟨ω_k, ω_l⟩ = Y_{kl}`);
* `sum_thetaLogDerivCorr_single`: linearity of the corrected log-derivative in the direction;
* `contDiff_thetaImCorr`, **`contDiffAt_thetaLogDerivCorr_comp`**: regularity of
  `w ↦ thetaLogDerivCorr Ω (L w − e) u` off the zeros (via `differentiable_fderiv_riemannTheta_apply`).
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter MeasureTheory
open scoped Topology Real ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

theorem holForm_cocycle (f : holForms S) {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    f.1 i z = deriv (transition S.chart i j) z * f.1 j (transition S.chart i j z) := by
  have hf := f.2.2.2 i j z hz
  rwa [canonicalCocycle_coeff_of_mem S hz] at hf

theorem holForm_continuousOn (f : holForms S) (i : S.ι) :
    ContinuousOn (f.1 i) (S.chart i).target :=
  (f.2.1 i).continuousOn

/-! ### Linearity and regularity of the corrected logarithmic derivative -/

theorem thetaImCorr_single (Ω : Matrix κ κ ℂ) (z : κ → ℂ) (k : κ) :
    thetaImCorr Ω z (Pi.single k 1) = ((((imMat Ω)⁻¹ *ᵥ imVec z) k : ℝ) : ℂ) := by
  simp [thetaImCorr, Pi.single_apply]

theorem sum_thetaLogDerivCorr_single (Ω : Matrix κ κ ℂ) (z w : κ → ℂ) :
    ∑ k, thetaLogDerivCorr Ω z (Pi.single k 1) * w k = thetaLogDerivCorr Ω z w := by
  have hw : w = ∑ k, w k • (Pi.single k 1 : κ → ℂ) := by
    funext l; simp [Pi.single_apply]
  have h1 : ∑ k, thetaLogDeriv Ω z (Pi.single k 1) * w k = thetaLogDeriv Ω z w := by
    conv_rhs => rw [thetaLogDeriv, hw, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, thetaLogDeriv]
    ring
  have h2 : ∑ k, thetaImCorr Ω z (Pi.single k 1) * w k = thetaImCorr Ω z w := by
    simp only [thetaImCorr_single]
    rfl
  unfold thetaLogDerivCorr
  simp only [add_mul, Finset.sum_add_distrib, h1, ← h2, Finset.mul_sum, mul_assoc]

theorem contDiff_thetaImCorr (Ω : Matrix κ κ ℂ) (u : κ → ℂ) :
    ContDiff ℝ ∞ fun z : κ → ℂ => thetaImCorr Ω z u := by
  unfold thetaImCorr
  refine ContDiff.sum fun k _ => ContDiff.mul ?_ contDiff_const
  refine ofRealCLM.contDiff.comp ?_
  simp only [imVec]
  refine ContDiff.sum fun l _ => contDiff_const.mul ?_
  exact imCLM.contDiff.comp (contDiff_apply ℝ ℂ l)

/-- **Regularity off the zeros**: `w ↦ thetaLogDerivCorr Ω (L w − e) u` is smooth near `z` if `L`
is holomorphic near `z` and `θ(L z − e) ≠ 0`. -/
theorem contDiffAt_thetaLogDerivCorr_comp {Ω : Matrix κ κ ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    {L : ℂ → κ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hL : DifferentiableOn ℂ L U) (e u : κ → ℂ)
    {z : ℂ} (hz : z ∈ U) (hθ : riemannTheta Ω (L z - e) ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => thetaLogDerivCorr Ω (L w - e) u) z := by
  have hcont : ContinuousAt (fun w => riemannTheta Ω (L w - e)) z :=
    (riemannTheta_continuous hΩ).continuousAt.comp
      (((hL.differentiableAt (hU.mem_nhds hz)).continuousAt).sub continuousAt_const)
  set V := U ∩ {w | riemannTheta Ω (L w - e) ≠ 0}
  have hVn : V ∈ 𝓝 z := inter_mem (hU.mem_nhds hz) (hcont.eventually_ne hθ)
  obtain ⟨W, hWV, hWo, hzW⟩ := mem_nhds_iff.1 hVn
  have hd1 : DifferentiableOn ℂ (fun w => fderiv ℂ (riemannTheta Ω) (L w - e) u /
      riemannTheta Ω (L w - e)) W := by
    intro w hw
    have hLd : DifferentiableAt ℂ (fun w => L w - e) w :=
      ((hL.differentiableAt (hU.mem_nhds (hWV hw).1))).sub_const e
    refine (((differentiable_fderiv_riemannTheta_apply hΩ u) _).comp w hLd).div
      (((riemannTheta_differentiable hΩ) _).comp w hLd) (hWV hw).2 |>.differentiableWithinAt
  have h1 : ContDiffAt ℝ ∞ (fun w => fderiv ℂ (riemannTheta Ω) (L w - e) u /
      riemannTheta Ω (L w - e)) z :=
    ((hd1.contDiffOn hWo).restrict_scalars ℝ).contDiffAt (hWo.mem_nhds hzW)
  have hLr : ContDiffAt ℝ ∞ (fun w => L w - e) z :=
    ((((hL.mono (hWV.trans inter_subset_left)).sub_const e : DifferentiableOn ℂ
      (fun w => L w - e) W).contDiffOn hWo).restrict_scalars ℝ).contDiffAt (hWo.mem_nhds hzW)
  have h2 : ContDiffAt ℝ ∞ (fun w => thetaImCorr Ω (L w - e) u) z :=
    (contDiff_thetaImCorr Ω u).contDiffAt.comp z hLr
  exact h1.add (contDiffAt_const.mul h2)

/-! ### The correction 2-form -/

namespace NondegChainMarking

variable [CompactSpace M] [T2Space M] (m : NondegChainMarking S κ)

/-- The chart density of `∂̄G_k ∧ ω_k`: `−π Σ_l (Y⁻¹)_{kl} conj(ω_l) ω_k`. -/
def corrDensity (k : κ) (i : S.ι) (z : ℂ) : ℂ :=
  -(π : ℂ) * ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
    ((starRingEnd ℂ) ((m.normalizedBasis l).1 i z) * (m.normalizedBasis k).1 i z)

theorem corrDensity_cocycle (k : κ) {i j : S.ι} {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    m.corrDensity k i z = (normSq (deriv (transition S.chart i j) z) : ℂ) *
      m.corrDensity k j (transition S.chart i j z) := by
  unfold corrDensity
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [holForm_cocycle (m.normalizedBasis l) hz, holForm_cocycle (m.normalizedBasis k) hz, map_mul,
    Complex.normSq_eq_conj_mul_self]
  ring

theorem corrDensity_continuousOn (k : κ) (i : S.ι) :
    ContinuousOn (m.corrDensity k i) (S.chart i).target := by
  unfold corrDensity
  refine continuousOn_const.mul (continuousOn_finset_sum _ fun l _ => continuousOn_const.mul
    ((continuous_conj.comp_continuousOn (holForm_continuousOn _ i)).mul
      (holForm_continuousOn _ i)))

/-- **`Σ_k ∫_M ∂̄G_k ∧ ω_k = −π g`.** -/
theorem sum_corrDensity_eq (P : ChartPartition S) :
    ∑ k, ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) * m.corrDensity k i z =
      -(π : ℂ) * (genus S : ℂ) := by
  letI := S.fintype
  set Y := imMat m.periodMatrix
  have hint : ∀ i l k, IntegrableOn (fun z => ((P.toPartitionOfUnity i ((S.chart i).symm z) :
      ℝ) : ℂ) * (m.normalizedBasis k).1 i z * (starRingEnd ℂ) ((m.normalizedBasis l).1 i z))
      (S.chart i).target := by
    intro i l k
    have hρc : ContinuousOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z))
        (S.chart i).target :=
      (P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm
    refine integrableOn_target_of_vanishC i
      (((continuous_ofReal.comp_continuousOn hρc).mul (holForm_continuousOn _ i)).mul
        (continuous_conj.comp_continuousOn (holForm_continuousOn _ i)))
      (isClosed_tsupport _).isCompact (P.subordinate i) fun z _ hz => ?_
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hk : ∀ k, ∑ i, ∫ z in (S.chart i).target,
      ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) * m.corrDensity k i z =
      -(π : ℂ) * ∑ l, ((Y⁻¹ k l : ℝ) : ℂ) * ((m.periodMatrix k l).im : ℂ) := by
    intro k
    have hpt : ∀ i z, ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
        m.corrDensity k i z = ∑ l, (-(π : ℂ) * ((Y⁻¹ k l : ℝ) : ℂ)) *
          (((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
            (m.normalizedBasis k).1 i z * (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)) := by
      intro i z
      simp only [corrDensity, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [hpt]
    rw [Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun l _ => (hint i l k).const_mul _]
    rw [Finset.sum_comm]
    simp only [integral_const_mul, ← Finset.mul_sum]
    have hfi : ∀ l, ∑ i, ∫ z in (S.chart i).target,
        ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
          (m.normalizedBasis k).1 i z * (starRingEnd ℂ) ((m.normalizedBasis l).1 i z) =
        ((m.periodMatrix k l).im : ℂ) := by
      intro l
      rw [← m.formInner_normalizedBasis P k l, formInner, finsum_eq_sum_of_fintype]
    simp only [hfi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [hk, ← Finset.mul_sum]
  congr 1
  -- `Σ_{k,l} (Y⁻¹)_{kl} Y_{kl} = tr(Y⁻¹ Y) = g` (Y symmetric)
  have hsymm : Yᵀ = Y := imMat_transpose m.isSiegel.1
  have hinv : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul _ (isUnit_det_imMat m.isSiegel.2)
  have htr : ∑ k, ∑ l, Y⁻¹ k l * Y k l = (Fintype.card κ : ℝ) := by
    have : ∀ k, ∑ l, Y⁻¹ k l * Y k l = (Y⁻¹ * Y) k k := by
      intro k
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hsymm, Matrix.transpose_apply, hsymm]
    simp only [this, hinv, Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [← m.card_eq_genus]
  have : ∑ k, ∑ l, ((Y⁻¹ k l : ℝ) : ℂ) * ((m.periodMatrix k l).im : ℂ) =
      (((∑ k, ∑ l, Y⁻¹ k l * Y k l : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [this, htr]
  push_cast
  rfl

end NondegChainMarking

end ArithCoh.Theta
