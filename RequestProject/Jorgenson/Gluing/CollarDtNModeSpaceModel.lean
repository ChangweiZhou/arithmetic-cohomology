module

public import RequestProject.Jorgenson.Gluing.CollarDtNModeSpace

/-!
# Non-vacuity of the `Ker`-repair, and the remaining link to the surface (gluing route, B4b/B6)

**Inhabitants.** Every new structure is inhabited non-trivially:

* `KerFormData`, `KerClosedForm`: the annulus piece `annulusKerClosedForm τ hL` (and its
  `toKerFormData μ`), whose form is **not** coercive (`annulus_not_isCoercive`);
* `PosForm`: `qPos τ L`, `mPos τ L`;
* `KerClosedSplitting` **with annulus piece `annulusKerClosedForm`**: the model surface
  `modelClosedForm τ hL`, a genuine `ClosedForm` on `Va τ L` with form `q_ann + ⟪γ ·, γ ·⟫`
  (the annulus with a coercive boundary term), split as outside piece `idKerClosedForm` (form
  `⟪φ, ψ⟫` on `TwoCircleTraceSpace`, `γ = id`, DtN `= id`, `idKerClosedForm_R`) plus the annulus
  piece (`modelSplitting`). Hence (`model_R`)

    `(modelClosedForm τ hL).R μ = 1 + (2 * π) • annulusDtNOp τ μ L`,

  an instance of `R = N_out + N_ann` with `N_ann = 2π • annulusDtNOp` non-coercive and `R`
  coercive. So `R_eq_add_two_pi_annulusDtNOp` is **not vacuous**.

**The remaining link to the AtlasPort surface form** (`twoCircle_R_eq_add_annulus`, item 4).
For the AtlasPort two-circle closed form `twoCircleClosedForm P A H T` with
`L = log (r₀(C₂)/r₀(C₁))`, the identity

  `(twoCircleClosedForm P A H T).R μ = Fo.R μ + (2 * π) • annulusDtNOp T.c₁.τ μ L`

follows from the following data, which are **not constructed here** (they are the hypotheses of
`twoCircle_R_eq_add_annulus`):

1. `ρa : V →L[ℝ] Va T.c₁.τ L` (restriction to the annulus `{r₀(C₁) ≤ |z| ≤ r₀(C₂)}`): on the graph
   element of a smooth section `f`, `ρa f = ΦVa ⟨G_f⟩` with `G_f` the cylinder frame of the neck-chart
   coefficient shifted by `log r₀(C₁)` (in `cylSub`: `cylinderC1_cylFrame`, and `ℓ²` traces since
   they are `twoTrace` coordinates, `traceCoord_eq_cylMode`, provided `T.c₂.τ = T.c₁.τ`), extended
   from smooth sections to the graph closure `V` by continuity — this needs the bound
   `q_ann(ρa f) + m_ann(ρa f) ≤ q(f) + ‖ι f‖²` (annulus energy ≤ total energy, from pointwise
   nonnegativity of the densities and the flat-collar identities of `CollarDtNFlatLink` /
   `collar_qt_eq_cylEnergy` *localized* to the annulus) and linearity of `f ↦ G_f`;
2. `ρo : V →L[ℝ] Vo` and an outside `KerClosedForm Vo` `Fo` (e.g. the closure of the graph of the
   restriction to the complement of the annulus) with `γ_out ∘ ρo = γ`;
3. `q_split`, `ι_split`: additivity of the AtlasPort ∂̄-energy and `L²` mass over the
   decomposition `annulus ⊔ complement` (the two-circle cut has measure zero);
4. `glue_ann`: every `w ∈ Va` with `γ w = 0` is `ρa u` for some `u ∈ V` with `ρo u = 0`, i.e. the
   **`H¹₀` density**: `ker γVa` is the closure of graphs of sections compactly supported in the
   open annulus, and these extend by zero to smooth sections of the surface;
5. `glue_out`: the same for the outside piece.

`γa : γVa (ρa u) = twoTrace u` holds on smooth sections by `modeValue_traceCoord` and extends by
continuity once 1. is done.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The identity piece -/

/-- The `KerClosedForm` on `B` with form `⟪φ, ψ⟫`, no mass, trace `id`. -/
def idKerClosedForm (B : Type*) [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] :
    KerClosedForm B B where
  q := innerSL ℝ
  q_symm u v := real_inner_comm _ _
  m := 0
  m_symm _ _ := rfl
  m_nonneg _ := le_rfl
  γ := ContinuousLinearMap.id ℝ B
  surj := Function.surjective_id
  q_nonneg₀ _ _ := real_inner_self_nonneg
  closed₀ := ⟨1, one_pos, fun u _ => by
    change 1 * ‖u‖ ^ 2 ≤ ⟪u, u⟫_ℝ + 0
    rw [real_inner_self_eq_norm_sq]; simp⟩

section IdPiece

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- Its DtN operator is the identity. -/
theorem idKerClosedForm_R {μ : ℝ} (hμ : 0 < μ) :
    (idKerClosedForm B).R μ = ContinuousLinearMap.id ℝ B := by
  rw [KerClosedForm.R_of_pos _ hμ]
  refine ((idKerClosedForm B).toKerFormData μ hμ).dtn_eq_of_dirichlet_principle
    (fun φ ψ => by simp [real_inner_comm]) (fun φ w hw => ?_) (fun φ => ⟨φ, rfl, ?_⟩)
  · change ⟪φ, φ⟫_ℝ ≤ (idKerClosedForm B).qt μ w w
    rw [KerClosedForm.qt_apply]
    change ⟪φ, φ⟫_ℝ ≤ ⟪w, w⟫_ℝ + μ * 0
    have : w = φ := hw
    rw [this]; simp
  · change (idKerClosedForm B).qt μ φ φ = ⟪φ, φ⟫_ℝ
    rw [KerClosedForm.qt_apply]
    change ⟪φ, φ⟫_ℝ + μ * 0 = ⟪φ, φ⟫_ℝ
    simp

end IdPiece

/-! ### The model surface: annulus plus a coercive boundary term -/

section Model

variable (τ : ℝ) {L : ℝ}

/-- The boundary form `⟪γ u, γ v⟫` on `Va`. -/
def γForm (τ L : ℝ) : Va τ L →L[ℝ] Va τ L →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (γVa τ L) (γVa τ L)

theorem γForm_apply (u v : Va τ L) : γForm τ L u v = ⟪γVa τ L u, γVa τ L v⟫_ℝ := rfl

/-- **A genuine `ClosedForm` with the annulus as a piece**: form domain `Va τ L`, form
`q_ann(u, v) + ⟪γ u, γ v⟫`, ambient map the mass component, trace `γVa`. -/
def modelClosedForm (hL : 0 < L) :
    ClosedForm (Va τ L) TwoCircleTraceSpace (mPos τ L).Hilb where
  q := qVa τ L + γForm τ L
  symm u v := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, qVa_apply, qVa_apply,
      γForm_apply, γForm_apply, real_inner_comm (πq τ L u), real_inner_comm (γVa τ L u)]
  nonneg u := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, qVa_apply, γForm_apply]
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  ι := (πm τ L).comp (ιVa τ L)
  closed := ⟨1, one_pos, fun u => by
    rw [one_mul, norm_sq_Va, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
      γForm_apply, real_inner_self_eq_norm_sq, mVa_apply, real_inner_self_eq_norm_sq]
    have : ‖((πm τ L).comp (ιVa τ L)) u‖ = ‖(πm τ L) (u : KSpace τ L)‖ := rfl
    rw [this]; linarith⟩
  γ := γVa τ L
  surj := γVa_surjective τ hL

/-- **The model splitting**: outside piece `idKerClosedForm`, annulus piece
`annulusKerClosedForm τ hL`. -/
def modelSplitting (hL : 0 < L) :
    KerClosedSplitting (KerClosedForm.ofClosedForm (modelClosedForm τ hL))
      (idKerClosedForm TwoCircleTraceSpace) (annulusKerClosedForm τ hL) :=
  KerClosedSplitting.ofClosedForm (γVa τ L) (ContinuousLinearMap.id ℝ _)
    (fun _ => rfl) (fun _ => rfl)
    (fun u v => by
      change (qVa τ L + γForm τ L) u v = ⟪γVa τ L u, γVa τ L v⟫_ℝ + qVa τ L u v
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, γForm_apply]
      ring)
    (fun u v => by
      change ⟪πm τ L u, πm τ L v⟫_ℝ = (0 : TwoCircleTraceSpace →L[ℝ] _ →L[ℝ] ℝ) _ _ +
        mVa τ L u v
      simp [mVa_apply])
    (fun w hw => ⟨0, by
      have : w = 0 := hw
      rw [this, map_zero, map_zero]; exact ⟨rfl, rfl⟩⟩)
    (fun w hw => ⟨w, hw, rfl⟩)

/-- **Non-vacuity of the splitting theorem with the annulus piece**:
`(modelClosedForm τ hL).R μ = 1 + (2 * π) • annulusDtNOp τ μ L`. -/
theorem model_R (hL : 0 < L) {μ : ℝ} (hμ : 0 < μ) :
    (modelClosedForm τ hL).R μ =
      ContinuousLinearMap.id ℝ TwoCircleTraceSpace + (2 * π) • annulusDtNOp τ μ L := by
  rw [R_eq_add_two_pi_annulusDtNOp τ hL (modelSplitting τ hL) hμ, idKerClosedForm_R hμ]

end Model

/-! ### The remaining link to the AtlasPort two-circle form -/

/-- **`R = N_out + 2π • annulusDtNOp` for the AtlasPort two-circle form**, given the restriction
and gluing data of the module docstring (items 1–5): restriction maps `ρo`, `ρa` to the outside
piece `Fo` and the annulus energy space `Va T.c₁.τ L`, compatible with the traces, splitting the
form and the mass, and gluing by zero of zero-trace pieces. -/
theorem twoCircle_R_eq_add_annulus {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : ArithCoh.Archimedean.AtlasPort.LineAtlas 𝔐}
    (P : ArithCoh.Archimedean.AtlasPort.ComplexFibreFiniteFramePartition 𝔛)
    (A : ArithCoh.Archimedean.AtlasPort.ComplexFibreSmoothAreaDensity 𝔛)
    (H : ArithCoh.Archimedean.AtlasPort.ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (T : TwoCircleCut 𝔛) (hL : 0 < Real.log (T.c₂.r₀ / T.c₁.r₀))
    {Vo : Type*} [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
    (Fo : KerClosedForm Vo TwoCircleTraceSpace)
    (ρo : Realify (ArithCoh.Archimedean.AtlasPort.complexFibreIntegratedGlobalGraph 𝔛 P A H)
      →L[ℝ] Vo)
    (ρa : Realify (ArithCoh.Archimedean.AtlasPort.complexFibreIntegratedGlobalGraph 𝔛 P A H)
      →L[ℝ] Va T.c₁.τ (Real.log (T.c₂.r₀ / T.c₁.r₀)))
    (γo : ∀ u, Fo.γ (ρo u) = (twoCircleClosedForm P A H T).γ u)
    (γa : ∀ u, γVa _ _ (ρa u) = (twoCircleClosedForm P A H T).γ u)
    (q_split : ∀ u v, (twoCircleClosedForm P A H T).q u v =
      Fo.q (ρo u) (ρo v) + qVa _ _ (ρa u) (ρa v))
    (ι_split : ∀ u v, ⟪(twoCircleClosedForm P A H T).ι u, (twoCircleClosedForm P A H T).ι v⟫_ℝ =
      Fo.m (ρo u) (ρo v) + mVa _ _ (ρa u) (ρa v))
    (glue_out : ∀ w : Vo, Fo.γ w = 0 → ∃ u, ρo u = w ∧ ρa u = 0)
    (glue_ann : ∀ w, γVa _ _ w = 0 → ∃ u, ρo u = 0 ∧ ρa u = w)
    {μ : ℝ} (hμ : 0 < μ) :
    (twoCircleClosedForm P A H T).R μ =
      Fo.R μ + (2 * π) • annulusDtNOp T.c₁.τ μ (Real.log (T.c₂.r₀ / T.c₁.r₀)) :=
  R_eq_add_two_pi_annulusDtNOp T.c₁.τ hL
    (KerClosedSplitting.ofClosedForm (Fa := annulusKerClosedForm T.c₁.τ hL) ρo ρa γo γa q_split
      ι_split glue_out glue_ann) hμ

end ArithCoh.Jorgenson.Gluing.CollarDtN
