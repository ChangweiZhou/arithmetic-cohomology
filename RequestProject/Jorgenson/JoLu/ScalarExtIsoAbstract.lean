module

public import RequestProject.Jorgenson.Gluing.ExteriorIsoAbstract

/-!
# Scalar exterior isometry, part 1: outside transfer with a bounded trace identification

`ExteriorIso.OutsideTransfer` asks the two traces to correspond by a **unitary** `U` and produces a
`TraceIso`. For the scalar capped base the twist-`½` trace normalization of `scalarCapCut`
differs from the twist-`0` normalization of the fibre by a bounded invertible diagonal operator
(`ScalarCut.ratioMap`), so the traces only correspond by a continuous linear equivalence `M`.
This is enough for a `KerIso` (which only sees the zero-trace parts):

* `OutsideTransferM … M`: common parametrization `g₁`, `g₂` with dense outside graphs, equal outside
  energies and masses, and `γ₂ (g₂ w) = M (γ₁ (g₁ w))`;
* `OutsideTransferM.fwd`, `bwd`: the bounded extensions of `ρo₁ (g₁ w) ↦ ρo₂ (g₂ w)` and back
  (`‖ρo₂ (g₂ w)‖ ≤ max 1 ‖M‖ · ‖ρo₁ (g₁ w)‖`), mutually inverse;
* **`OutsideTransferM.kerIso`**: `KerIso (outsideKerClosedForm F₁ …) (outsideKerClosedForm F₂ …)`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarExtIso

open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.ExteriorIso
open ArithCoh.Jorgenson.Gluing.KreinAtlas

section Outside

variable {V₁ V₂ B₁ B₂ H₁ H₂ Va₁ Va₂ W : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂] [CompleteSpace B₂]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup Va₁] [InnerProductSpace ℝ Va₁] [CompleteSpace Va₁]
  [NormedAddCommGroup Va₂] [InnerProductSpace ℝ Va₂] [CompleteSpace Va₂]
  [AddCommGroup W] [Module ℝ W]
  (F₁ : ClosedForm V₁ B₁ H₁) (Fa₁ : KerClosedForm Va₁ B₁) (ρa₁ : V₁ →L[ℝ] Va₁)
  (hq₁ : ∀ u, Fa₁.q (ρa₁ u) (ρa₁ u) ≤ F₁.q u u)
  (hm₁ : ∀ u, Fa₁.m (ρa₁ u) (ρa₁ u) ≤ ‖F₁.ι u‖ ^ 2)
  (F₂ : ClosedForm V₂ B₂ H₂) (Fa₂ : KerClosedForm Va₂ B₂) (ρa₂ : V₂ →L[ℝ] Va₂)
  (hq₂ : ∀ u, Fa₂.q (ρa₂ u) (ρa₂ u) ≤ F₂.q u u)
  (hm₂ : ∀ u, Fa₂.m (ρa₂ u) (ρa₂ u) ≤ ‖F₂.ι u‖ ^ 2)
  (g₁ : W →ₗ[ℝ] V₁) (g₂ : W →ₗ[ℝ] V₂) (M : B₁ ≃L[ℝ] B₂)

/-- **Outside transfer data with a bounded trace identification** `M`. -/
structure OutsideTransferM : Prop where
  dense₁ : DenseRange ((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g₁)
  dense₂ : DenseRange ((outRestr F₂ Fa₂ ρa₂ hq₂ hm₂).toLinearMap ∘ₗ g₂)
  q_eq : ∀ w, F₂.q (g₂ w) (g₂ w) - Fa₂.q (ρa₂ (g₂ w)) (ρa₂ (g₂ w)) =
    F₁.q (g₁ w) (g₁ w) - Fa₁.q (ρa₁ (g₁ w)) (ρa₁ (g₁ w))
  m_eq : ∀ w, ‖F₂.ι (g₂ w)‖ ^ 2 - Fa₂.m (ρa₂ (g₂ w)) (ρa₂ (g₂ w)) =
    ‖F₁.ι (g₁ w)‖ ^ 2 - Fa₁.m (ρa₁ (g₁ w)) (ρa₁ (g₁ w))
  γ_eq : ∀ w, F₂.γ (g₂ w) = M (F₁.γ (g₁ w))

variable {F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M}

/-- A norm comparison from the three-term decomposition of the outside norm. -/
theorem norm_le_of_split {a b q m c d K : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (_hK : 0 ≤ K)
    (ha : a ^ 2 = q + m + c ^ 2) (hb : b ^ 2 = q + m + d ^ 2) (hd : d ≤ K * c)
    (hc : 0 ≤ c) (hd0 : 0 ≤ d) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) : b ≤ max 1 K * a := by
  have hC : 1 ≤ max 1 K := le_max_left _ _
  have hCK : K ≤ max 1 K := le_max_right _ _
  have h1 : d ^ 2 ≤ (max 1 K) ^ 2 * c ^ 2 := by
    have : d ≤ max 1 K * c := hd.trans (mul_le_mul_of_nonneg_right hCK hc)
    nlinarith
  have h2 : b ^ 2 ≤ (max 1 K * a) ^ 2 := by
    have hC2 : 1 ≤ (max 1 K) ^ 2 := by nlinarith
    rw [mul_pow, ha, hb]
    nlinarith
  exact (pow_le_pow_iff_left₀ hb0 (mul_nonneg (by linarith) ha0) two_ne_zero).1 h2

theorem OutsideTransferM.norm_le
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M) (w : W) :
    ‖((outRestr F₂ Fa₂ ρa₂ hq₂ hm₂).toLinearMap ∘ₗ g₂) w‖ ≤
      max 1 ‖(M : B₁ →L[ℝ] B₂)‖ * ‖((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g₁) w‖ := by
  have h1 := norm_sq_outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w)
  have h2 := norm_sq_outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w)
  rw [hT.q_eq, hT.m_eq, hT.γ_eq] at h2
  refine norm_le_of_split (by linarith [hq₁ (g₁ w)]) (by linarith [hm₁ (g₁ w)]) (norm_nonneg _)
    h1 h2 ((M : B₁ →L[ℝ] B₂).le_opNorm _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _)

theorem OutsideTransferM.norm_le'
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M) (w : W) :
    ‖((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g₁) w‖ ≤
      max 1 ‖(M.symm : B₂ →L[ℝ] B₁)‖ * ‖((outRestr F₂ Fa₂ ρa₂ hq₂ hm₂).toLinearMap ∘ₗ g₂) w‖ := by
  have h1 := norm_sq_outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w)
  have h2 := norm_sq_outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w)
  rw [hT.q_eq, hT.m_eq, hT.γ_eq] at h2
  have hγ : F₁.γ (g₁ w) = M.symm (M (F₁.γ (g₁ w))) := (M.symm_apply_apply _).symm
  have hle : ‖F₁.γ (g₁ w)‖ ≤ ‖(M.symm : B₂ →L[ℝ] B₁)‖ * ‖M (F₁.γ (g₁ w))‖ := by
    conv_lhs => rw [hγ]
    exact (M.symm : B₂ →L[ℝ] B₁).le_opNorm _
  exact norm_le_of_split (by linarith [hq₁ (g₁ w)]) (by linarith [hm₁ (g₁ w)]) (norm_nonneg _)
    h2 h1 hle (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

/-- The forward map of the outside spaces. -/
def OutsideTransferM.fwd (_hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M) :
    OutV F₁ Fa₁ ρa₁ hq₁ hm₁ →L[ℝ] OutV F₂ Fa₂ ρa₂ hq₂ hm₂ :=
  ((outRestr F₂ Fa₂ ρa₂ hq₂ hm₂).toLinearMap ∘ₗ g₂).extendOfNorm
    ((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g₁)

/-- The backward map of the outside spaces. -/
def OutsideTransferM.bwd (_hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M) :
    OutV F₂ Fa₂ ρa₂ hq₂ hm₂ →L[ℝ] OutV F₁ Fa₁ ρa₁ hq₁ hm₁ :=
  ((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g₁).extendOfNorm
    ((outRestr F₂ Fa₂ ρa₂ hq₂ hm₂).toLinearMap ∘ₗ g₂)

theorem OutsideTransferM.fwd_apply
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M) (w : W) :
    hT.fwd (outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w)) = outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w) :=
  LinearMap.extendOfNorm_eq hT.dense₁ ⟨_, hT.norm_le⟩ w

theorem OutsideTransferM.bwd_apply
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M) (w : W) :
    hT.bwd (outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w)) = outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w) :=
  LinearMap.extendOfNorm_eq hT.dense₂ ⟨_, hT.norm_le'⟩ w

theorem OutsideTransferM.fwd_bwd
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M)
    (y : OutV F₂ Fa₂ ρa₂ hq₂ hm₂) : hT.fwd (hT.bwd y) = y := by
  refine hT.dense₂.induction_on y
    (isClosed_eq (hT.fwd.continuous.comp hT.bwd.continuous) continuous_id) fun w => ?_
  change hT.fwd (hT.bwd (outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w))) = outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w)
  rw [hT.bwd_apply, hT.fwd_apply]

theorem OutsideTransferM.q_fwd
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M)
    (x y : OutV F₁ Fa₁ ρa₁ hq₁ hm₁) :
    outQV F₂ Fa₂ ρa₂ hq₂ hm₂ (hT.fwd x) (hT.fwd y) = outQV F₁ Fa₁ ρa₁ hq₁ hm₁ x y := by
  refine bilin_transfer_diag hT.dense₁ hT.fwd
    (outQV F₁ Fa₁ ρa₁ hq₁ hm₁) (outQV F₂ Fa₂ ρa₂ hq₂ hm₂)
    (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁).q_symm
    (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂).q_symm (fun w => ?_) x y
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hT.fwd_apply, outQV_outRestr, outQV_outRestr, hT.q_eq]

theorem OutsideTransferM.m_fwd
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M)
    (x y : OutV F₁ Fa₁ ρa₁ hq₁ hm₁) :
    outMV F₂ Fa₂ ρa₂ hq₂ hm₂ (hT.fwd x) (hT.fwd y) = outMV F₁ Fa₁ ρa₁ hq₁ hm₁ x y := by
  refine bilin_transfer_diag hT.dense₁ hT.fwd
    (outMV F₁ Fa₁ ρa₁ hq₁ hm₁) (outMV F₂ Fa₂ ρa₂ hq₂ hm₂)
    (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁).m_symm
    (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂).m_symm (fun w => ?_) x y
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hT.fwd_apply, outMV_outRestr, outMV_outRestr, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hT.m_eq]

theorem OutsideTransferM.γ_fwd
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M)
    (x : OutV F₁ Fa₁ ρa₁ hq₁ hm₁) :
    outγV F₂ Fa₂ ρa₂ hq₂ hm₂ (hT.fwd x) = M (outγV F₁ Fa₁ ρa₁ hq₁ hm₁ x) := by
  refine clm_transfer hT.dense₁ hT.fwd (outγV F₁ Fa₁ ρa₁ hq₁ hm₁) (outγV F₂ Fa₂ ρa₂ hq₂ hm₂)
    (M : B₁ →L[ℝ] B₂) (fun w => ?_) x
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hT.fwd_apply, outRestr_γ, outRestr_γ, hT.γ_eq]
  rfl

theorem OutsideTransferM.γ_bwd
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M)
    (y : OutV F₂ Fa₂ ρa₂ hq₂ hm₂) :
    outγV F₁ Fa₁ ρa₁ hq₁ hm₁ (hT.bwd y) = M.symm (outγV F₂ Fa₂ ρa₂ hq₂ hm₂ y) := by
  refine clm_transfer hT.dense₂ hT.bwd (outγV F₂ Fa₂ ρa₂ hq₂ hm₂) (outγV F₁ Fa₁ ρa₁ hq₁ hm₁)
    (M.symm : B₂ →L[ℝ] B₁) (fun w => ?_) y
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [hT.bwd_apply, outRestr_γ, outRestr_γ, hT.γ_eq]
  exact (M.symm_apply_apply _).symm

/-- **The exterior `KerIso`** from outside transfer data with a bounded trace identification. -/
def OutsideTransferM.kerIso
    (hT : OutsideTransferM F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ M) :
    KerIso (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁) (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂) where
  T := hT.fwd
  γ_T u hu := by
    change outγV F₂ Fa₂ ρa₂ hq₂ hm₂ (hT.fwd u) = 0
    rw [hT.γ_fwd]
    have : outγV F₁ Fa₁ ρa₁ hq₁ hm₁ u = 0 := hu
    rw [this, map_zero]
  surj w hw := by
    refine ⟨hT.bwd w, ?_, hT.fwd_bwd w⟩
    change outγV F₁ Fa₁ ρa₁ hq₁ hm₁ (hT.bwd w) = 0
    rw [hT.γ_bwd]
    have : outγV F₂ Fa₂ ρa₂ hq₂ hm₂ w = 0 := hw
    rw [this, map_zero]
  q_T u v _ _ := hT.q_fwd u v
  m_T u v _ _ := hT.m_fwd u v

end Outside

end ArithCoh.Jorgenson.JoLu.ScalarExtIso
