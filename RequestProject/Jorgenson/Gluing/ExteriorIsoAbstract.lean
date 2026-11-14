module

public import RequestProject.Jorgenson.Gluing.DirichletConcreteIso
public import RequestProject.Jorgenson.Gluing.ConvergenceTrace
public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionOutside

/-!
# The exterior isometry, part 1: abstract transport of outside pieces (T5/T6)

Abstract half of the construction of `IX : KerIso (nsOutside …) (matchedCapOutside …)`.

* `isoOfDense a b`: two linear maps `a : W → H₁`, `b : W → H₂` into Hilbert spaces with dense
  ranges and `‖b w‖ = ‖a w‖` induce a linear isometric equivalence `H₁ ≃ₗᵢ H₂` with
  `a w ↦ b w` (`isoOfDense_apply`); bounded bilinear forms and bounded maps agreeing on the
  dense parametrization are transported (`bilin_transfer`, `clm_transfer`).
* `KerClosedForm.TraceIso G G' U`: a continuous linear equivalence of the form domains carrying
  `q` to `q'`, `m` to `m'` and intertwining the traces by the unitary `U`.
  - `TraceIso.toKerIso : KerIso G G'`;
  - **`TraceIso.R_apply`**: `G'.R t φ = U (G.R t (U⁻¹ φ))` — the DtN families are unitarily
    conjugate (Dirichlet principle); `TraceIso.R_eq_conjL` for `B₁ = B₂`.
* `OutsideTransfer`: a common parametrization `g₁ : W → V₁`, `g₂ : W → V₂` of two surfaces' form
  domains whose **outside energies, outside masses and traces agree** (up to `U`) and whose
  outside graphs are dense. **`OutsideTransfer.traceIso`**: then the two outside pieces
  `outsideKerClosedForm` are `TraceIso` (by `isoOfDense` on the closures of the outside graphs).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorIso

open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Convergence

/-! ### Isometries from dense parametrizations -/

section Dense

variable {W H₁ H₂ : Type*} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (a : W →ₗ[ℝ] H₁) (b : W →ₗ[ℝ] H₂)

/-- The continuous extension of `a w ↦ b w`. -/
def isoMap : H₁ →L[ℝ] H₂ := b.extendOfNorm a

variable {a b}

theorem isoMap_apply (ha : DenseRange a) (hn : ∀ w, ‖b w‖ = ‖a w‖) (w : W) :
    isoMap a b (a w) = b w :=
  LinearMap.extendOfNorm_eq ha ⟨1, fun w => by rw [hn, one_mul]⟩ w

theorem norm_isoMap (ha : DenseRange a) (hn : ∀ w, ‖b w‖ = ‖a w‖) (x : H₁) :
    ‖isoMap a b x‖ = ‖x‖ := by
  refine ha.induction_on x (isClosed_eq (isoMap a b).continuous.norm continuous_norm) fun w => ?_
  rw [isoMap_apply ha hn, hn]

theorem isoMap_surjective (ha : DenseRange a) (hb : DenseRange b) (hn : ∀ w, ‖b w‖ = ‖a w‖) :
    Function.Surjective (isoMap a b) := by
  have hiso : Isometry (isoMap a b) :=
    AddMonoidHomClass.isometry_of_norm _ (norm_isoMap ha hn)
  have hcl : IsClosed (Set.range (isoMap a b)) := hiso.isClosedEmbedding.isClosed_range
  have hsub : Set.range b ⊆ Set.range (isoMap a b) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨a w, isoMap_apply ha hn w⟩
  intro y
  exact closure_minimal hsub hcl (hb y)

/-- **The isometric equivalence induced by two dense parametrizations with equal norms.** -/
def isoOfDense (ha : DenseRange a) (hb : DenseRange b) (hn : ∀ w, ‖b w‖ = ‖a w‖) :
    H₁ ≃ₗᵢ[ℝ] H₂ :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (isoMap a b).toLinearMap
      norm_map' := norm_isoMap ha hn }
    (isoMap_surjective ha hb hn)

theorem isoOfDense_apply (ha : DenseRange a) (hb : DenseRange b) (hn : ∀ w, ‖b w‖ = ‖a w‖)
    (w : W) : isoOfDense ha hb hn (a w) = b w :=
  isoMap_apply ha hn w

theorem isoOfDense_coe (ha : DenseRange a) (hb : DenseRange b) (hn : ∀ w, ‖b w‖ = ‖a w‖)
    (x : H₁) : isoOfDense ha hb hn x = isoMap a b x := rfl

end Dense

section Transfer

variable {W H₁ H₂ B₁ B₂ : Type*} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁]
  [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂]

/-- Polarization for a symmetric bounded bilinear form. -/
theorem polar (Q : H₁ →L[ℝ] H₁ →L[ℝ] ℝ) (hs : ∀ u v, Q u v = Q v u) (u v : H₁) :
    Q u v = (Q (u + v) (u + v) - Q (u - v) (u - v)) / 4 := by
  simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
  rw [hs v u]; ring

/-- **Transport of bilinear forms along a dense parametrization.** -/
theorem bilin_transfer {a : W →ₗ[ℝ] H₁} (ha : DenseRange a) (T : H₁ →L[ℝ] H₂)
    (Q₁ : H₁ →L[ℝ] H₁ →L[ℝ] ℝ) (Q₂ : H₂ →L[ℝ] H₂ →L[ℝ] ℝ)
    (h : ∀ w w', Q₂ (T (a w)) (T (a w')) = Q₁ (a w) (a w')) (x y : H₁) :
    Q₂ (T x) (T y) = Q₁ x y := by
  have h1 : ∀ x w', Q₂ (T x) (T (a w')) = Q₁ x (a w') := fun x w' =>
    ha.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun w => h w w'
  exact ha.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun w' => h1 x w'

/-- **Transport of bilinear forms, diagonal version** (symmetric forms). -/
theorem bilin_transfer_diag {a : W →ₗ[ℝ] H₁} (ha : DenseRange a) (T : H₁ →L[ℝ] H₂)
    (Q₁ : H₁ →L[ℝ] H₁ →L[ℝ] ℝ) (Q₂ : H₂ →L[ℝ] H₂ →L[ℝ] ℝ)
    (hs₁ : ∀ u v, Q₁ u v = Q₁ v u) (hs₂ : ∀ u v, Q₂ u v = Q₂ v u)
    (h : ∀ w, Q₂ (T (a w)) (T (a w)) = Q₁ (a w) (a w)) (x y : H₁) :
    Q₂ (T x) (T y) = Q₁ x y := by
  refine bilin_transfer ha T Q₁ Q₂ (fun w w' => ?_) x y
  rw [polar Q₂ hs₂, polar Q₁ hs₁, ← map_add T, ← map_sub T, ← map_add a, ← map_sub a, h, h]

/-- **Transport of bounded maps along a dense parametrization.** -/
theorem clm_transfer {a : W →ₗ[ℝ] H₁} (ha : DenseRange a) (T : H₁ →L[ℝ] H₂)
    (γ₁ : H₁ →L[ℝ] B₁) (γ₂ : H₂ →L[ℝ] B₂) (U : B₁ →L[ℝ] B₂)
    (h : ∀ w, γ₂ (T (a w)) = U (γ₁ (a w))) (x : H₁) : γ₂ (T x) = U (γ₁ x) :=
  ha.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) h

end Transfer

/-! ### Trace-intertwining isometries of `KerClosedForm`s -/

section TraceIso

variable {V₁ B₁ V₂ B₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂] [CompleteSpace B₂]

/-- **A trace-intertwining isometry** of two `KerClosedForm`s: a continuous linear equivalence of
the form domains carrying the energy and the mass, and intertwining the traces by the unitary
`U` (the identification of the two boundaries). -/
structure TraceIso (G : KerClosedForm V₁ B₁) (G' : KerClosedForm V₂ B₂) (U : B₁ ≃ₗᵢ[ℝ] B₂) where
  /-- The map of form domains. -/
  L : V₁ ≃L[ℝ] V₂
  q_L : ∀ u v, G'.q (L u) (L v) = G.q u v
  m_L : ∀ u v, G'.m (L u) (L v) = G.m u v
  γ_L : ∀ u, G'.γ (L u) = U (G.γ u)

namespace TraceIso

variable {G : KerClosedForm V₁ B₁} {G' : KerClosedForm V₂ B₂} {U : B₁ ≃ₗᵢ[ℝ] B₂}
  (I : TraceIso G G' U)

theorem qt_L (t : ℝ) (u v : V₁) : G'.qt t (I.L u) (I.L v) = G.qt t u v := by
  rw [G'.qt_apply, G.qt_apply, I.q_L, I.m_L]

theorem γ_L_symm (w : V₂) : G.γ (I.L.symm w) = U.symm (G'.γ w) := by
  rw [← I.L.apply_symm_apply w, I.γ_L, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The inverse isometry. -/
def symm : TraceIso G' G U.symm where
  L := I.L.symm
  q_L u v := by rw [← I.q_L, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  m_L u v := by rw [← I.m_L, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  γ_L u := I.γ_L_symm u

/-- **A trace-intertwining isometry is a `KerIso`.** -/
def toKerIso : KerIso G G' where
  T := (I.L : V₁ →L[ℝ] V₂)
  γ_T u hu := by
    change G'.γ (I.L u) = 0
    rw [I.γ_L, hu, map_zero]
  surj w hw := ⟨I.L.symm w, by rw [I.γ_L_symm, hw, map_zero], I.L.apply_symm_apply w⟩
  q_T u v _ _ := I.q_L u v
  m_T u v _ _ := I.m_L u v

theorem R_symm' {t : ℝ} (ht : 0 < t) (φ ψ : B₁) : ⟪G.R t φ, ψ⟫_ℝ = ⟪G.R t ψ, φ⟫_ℝ := by
  rw [G.inner_R ht, G.inner_R ht, G.qt_apply, G.qt_apply, G.q_symm, G.m_symm]

include I in
/-- **The DtN families are unitarily conjugate**: `R'(t) φ = U (R(t) (U⁻¹ φ))`. -/
theorem R_apply (t : ℝ) (φ : B₂) : G'.R t φ = U (G.R t (U.symm φ)) := by
  by_cases ht : 0 < t
  swap
  · simp [KerClosedForm.R, ht]
  set N : B₂ →L[ℝ] B₂ := (U.toContinuousLinearEquiv : B₁ →L[ℝ] B₂).comp
    ((G.R t).comp (U.symm.toContinuousLinearEquiv : B₂ →L[ℝ] B₁)) with hNdef
  have hN : ∀ φ, N φ = U (G.R t (U.symm φ)) := fun φ => rfl
  have hNφ : ∀ φ, ⟪N φ, φ⟫_ℝ = ⟪G.R t (U.symm φ), U.symm φ⟫_ℝ := by
    intro φ
    rw [hN, ← LinearIsometryEquiv.inner_map_map U.symm, LinearIsometryEquiv.symm_apply_apply]
  have key : (G'.toKerFormData t ht).dtn = N := by
    refine KerFormData.dtn_eq_of_dirichlet_principle _ ?_ ?_ ?_
    · intro φ ψ
      rw [hN, hN, ← LinearIsometryEquiv.inner_map_map U.symm,
        LinearIsometryEquiv.symm_apply_apply, ← LinearIsometryEquiv.inner_map_map U.symm,
        LinearIsometryEquiv.symm_apply_apply, R_symm' ht]
    · intro φ w hw
      rw [hNφ]
      change _ ≤ G'.qt t w w
      have h1 : G.γ (I.L.symm w) = U.symm φ := by
        rw [I.γ_L_symm]; exact congrArg U.symm hw
      have h2 := G.inner_R_le ht (U.symm φ) h1
      rw [← I.qt_L, ContinuousLinearEquiv.apply_symm_apply] at h2
      exact h2
    · intro φ
      refine ⟨I.L (G.E t (U.symm φ)), ?_, ?_⟩
      · change G'.γ (I.L (G.E t (U.symm φ))) = φ
        rw [I.γ_L, G.γ_E ht, LinearIsometryEquiv.apply_symm_apply]
      · change G'.qt t (I.L (G.E t (U.symm φ))) (I.L (G.E t (U.symm φ))) = _
        rw [hNφ, I.qt_L, G.inner_R ht]
  rw [G'.R_of_pos ht, key]
  exact hN φ

end TraceIso

/-- **Unitary conjugation of the DtN families** (same boundary space). -/
theorem TraceIso.R_eq_conjL {V₁ V₂ B : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    {G : KerClosedForm V₁ B} {G' : KerClosedForm V₂ B} {U : B ≃ₗᵢ[ℝ] B} (I : TraceIso G G' U)
    (t : ℝ) : G'.R t = conjL U (G.R t) := by
  ext φ
  rw [I.R_apply]
  rfl

end TraceIso

/-! ### Outside pieces with the same outside data -/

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
  (g₁ : W →ₗ[ℝ] V₁) (g₂ : W →ₗ[ℝ] V₂) (U : B₁ ≃ₗᵢ[ℝ] B₂)

theorem outQV_outRestr (F : ClosedForm V₁ B₁ H₁) (Fa : KerClosedForm Va₁ B₁) (ρa : V₁ →L[ℝ] Va₁)
    (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2)
    (u v : V₁) :
    outQV F Fa ρa hq hm (outRestr F Fa ρa hq hm u) (outRestr F Fa ρa hq hm v) =
      F.q u v - Fa.q (ρa u) (ρa v) := by
  have := outRestr_q_split F Fa ρa hq hm u v; linarith

theorem outMV_outRestr (F : ClosedForm V₁ B₁ H₁) (Fa : KerClosedForm Va₁ B₁) (ρa : V₁ →L[ℝ] Va₁)
    (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2)
    (u v : V₁) :
    outMV F Fa ρa hq hm (outRestr F Fa ρa hq hm u) (outRestr F Fa ρa hq hm v) =
      ⟪F.ι u, F.ι v⟫_ℝ - Fa.m (ρa u) (ρa v) := by
  have := outRestr_ι_split F Fa ρa hq hm u v; linarith

theorem norm_sq_outRestr (F : ClosedForm V₁ B₁ H₁) (Fa : KerClosedForm Va₁ B₁)
    (ρa : V₁ →L[ℝ] Va₁)
    (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2)
    (u : V₁) :
    ‖outRestr F Fa ρa hq hm u‖ ^ 2 = (F.q u u - Fa.q (ρa u) (ρa u)) +
      (‖F.ι u‖ ^ 2 - Fa.m (ρa u) (ρa u)) + ‖F.γ u‖ ^ 2 := by
  rw [norm_sq_outV, outQV_outRestr, outMV_outRestr, real_inner_self_eq_norm_sq, outRestr_γ]

/-- **Outside transfer data**: a common parametrization `g₁ : W → V₁`, `g₂ : W → V₂` of the form
domains of two surfaces (e.g. smooth sections of the fibre and their transfers to the capped base)
whose **outside energies and masses agree** and whose **traces correspond by `U`**, with dense
outside graphs on both sides. -/
structure OutsideTransfer : Prop where
  dense₁ : DenseRange ((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g₁)
  dense₂ : DenseRange ((outRestr F₂ Fa₂ ρa₂ hq₂ hm₂).toLinearMap ∘ₗ g₂)
  q_eq : ∀ w, F₂.q (g₂ w) (g₂ w) - Fa₂.q (ρa₂ (g₂ w)) (ρa₂ (g₂ w)) =
    F₁.q (g₁ w) (g₁ w) - Fa₁.q (ρa₁ (g₁ w)) (ρa₁ (g₁ w))
  m_eq : ∀ w, ‖F₂.ι (g₂ w)‖ ^ 2 - Fa₂.m (ρa₂ (g₂ w)) (ρa₂ (g₂ w)) =
    ‖F₁.ι (g₁ w)‖ ^ 2 - Fa₁.m (ρa₁ (g₁ w)) (ρa₁ (g₁ w))
  γ_eq : ∀ w, F₂.γ (g₂ w) = U (F₁.γ (g₁ w))

/-- The outside graph of a dense parametrization is dense. -/
theorem denseRange_outRestr_comp {g : W →ₗ[ℝ] V₁} (hg : DenseRange g) :
    DenseRange ((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g) :=
  (outRestr_denseRange F₁ Fa₁ ρa₁ hq₁ hm₁).comp hg (outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).continuous

variable {F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U}

theorem OutsideTransfer.norm_eq
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U) (w : W) :
    ‖((outRestr F₂ Fa₂ ρa₂ hq₂ hm₂).toLinearMap ∘ₗ g₂) w‖ =
      ‖((outRestr F₁ Fa₁ ρa₁ hq₁ hm₁).toLinearMap ∘ₗ g₁) w‖ := by
  have h1 := norm_sq_outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w)
  have h2 := norm_sq_outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w)
  rw [hT.q_eq, hT.m_eq, hT.γ_eq, LinearIsometryEquiv.norm_map, ← h1] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **The isometry of the outside spaces.** -/
def OutsideTransfer.iso (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U) :
    OutV F₁ Fa₁ ρa₁ hq₁ hm₁ ≃ₗᵢ[ℝ] OutV F₂ Fa₂ ρa₂ hq₂ hm₂ :=
  isoOfDense hT.dense₁ hT.dense₂ hT.norm_eq

theorem OutsideTransfer.iso_apply
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U) (w : W) :
    hT.iso (outRestr F₁ Fa₁ ρa₁ hq₁ hm₁ (g₁ w)) = outRestr F₂ Fa₂ ρa₂ hq₂ hm₂ (g₂ w) :=
  isoOfDense_apply hT.dense₁ hT.dense₂ hT.norm_eq w

theorem OutsideTransfer.q_iso
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U)
    (x y : OutV F₁ Fa₁ ρa₁ hq₁ hm₁) :
    outQV F₂ Fa₂ ρa₂ hq₂ hm₂ (hT.iso x) (hT.iso y) = outQV F₁ Fa₁ ρa₁ hq₁ hm₁ x y := by
  refine bilin_transfer_diag hT.dense₁ hT.iso.toLinearIsometry.toContinuousLinearMap
    (outQV F₁ Fa₁ ρa₁ hq₁ hm₁) (outQV F₂ Fa₂ ρa₂ hq₂ hm₂)
    (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁).q_symm
    (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂).q_symm (fun w => ?_) x y
  have e := hT.iso_apply w
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [e, outQV_outRestr, outQV_outRestr, hT.q_eq]

theorem OutsideTransfer.m_iso
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U)
    (x y : OutV F₁ Fa₁ ρa₁ hq₁ hm₁) :
    outMV F₂ Fa₂ ρa₂ hq₂ hm₂ (hT.iso x) (hT.iso y) = outMV F₁ Fa₁ ρa₁ hq₁ hm₁ x y := by
  refine bilin_transfer_diag hT.dense₁ hT.iso.toLinearIsometry.toContinuousLinearMap
    (outMV F₁ Fa₁ ρa₁ hq₁ hm₁) (outMV F₂ Fa₂ ρa₂ hq₂ hm₂)
    (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁).m_symm
    (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂).m_symm (fun w => ?_) x y
  have e := hT.iso_apply w
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [e, outMV_outRestr, outMV_outRestr, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hT.m_eq]

theorem OutsideTransfer.γ_iso
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U)
    (x : OutV F₁ Fa₁ ρa₁ hq₁ hm₁) :
    outγV F₂ Fa₂ ρa₂ hq₂ hm₂ (hT.iso x) = U (outγV F₁ Fa₁ ρa₁ hq₁ hm₁ x) := by
  refine clm_transfer hT.dense₁ hT.iso.toLinearIsometry.toContinuousLinearMap
    (outγV F₁ Fa₁ ρa₁ hq₁ hm₁) (outγV F₂ Fa₂ ρa₂ hq₂ hm₂)
    U.toLinearIsometry.toContinuousLinearMap (fun w => ?_) x
  have e := hT.iso_apply w
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [e, outRestr_γ, outRestr_γ, hT.γ_eq]

/-- **The two outside pieces are trace-isometric.** -/
def OutsideTransfer.traceIso
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U) :
    TraceIso (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁) (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂)
      U where
  L := hT.iso.toContinuousLinearEquiv
  q_L u v := hT.q_iso u v
  m_L u v := hT.m_iso u v
  γ_L u := hT.γ_iso u

/-- **The exterior `KerIso`** from outside transfer data. -/
def OutsideTransfer.kerIso
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U) :
    KerIso (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁) (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂) :=
  hT.traceIso.toKerIso

/-- The reverse `KerIso`. -/
def OutsideTransfer.kerIsoSymm
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U) :
    KerIso (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂) (outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁) :=
  hT.traceIso.symm.toKerIso

/-- **The outside DtN families agree up to `U`.** -/
theorem OutsideTransfer.R_apply
    (hT : OutsideTransfer F₁ Fa₁ ρa₁ hq₁ hm₁ F₂ Fa₂ ρa₂ hq₂ hm₂ g₁ g₂ U) (t : ℝ) (φ : B₂) :
    (outsideKerClosedForm F₂ Fa₂ ρa₂ hq₂ hm₂).R t φ =
      U ((outsideKerClosedForm F₁ Fa₁ ρa₁ hq₁ hm₁).R t (U.symm φ)) :=
  hT.traceIso.R_apply t φ

end Outside

end ArithCoh.Jorgenson.Gluing.ExteriorIso
