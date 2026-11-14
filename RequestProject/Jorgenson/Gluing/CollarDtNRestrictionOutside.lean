module

public import RequestProject.Jorgenson.Gluing.CollarDtNModeSpace

/-!
# The outside piece of a splitting and the gluing reduction (gluing route, B4b/B6)

Abstract half of the restriction data for `twoCircle_R_eq_add_annulus`
(`CollarDtNModeSpaceModel`). Fix a `ClosedForm F` on `V` (the surface) and a `KerClosedForm Fa`
on `Va` (the annulus) with a bounded restriction `ρa : V →L[ℝ] Va` that **decreases the
energies**: `Fa.q (ρa u) (ρa u) ≤ F.q u u` and `Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖²`.

**The outside piece** (`outsideKerClosedForm`). The differences
`q_out = F.q − Fa.q ∘ ρa`, `m_out = ⟪ι ·, ι ·⟫ − Fa.m ∘ ρa` are nonnegative symmetric forms on
`V` (`outQ`, `outM`, `PosForm`s). `Vo` (`OutV`) is the closure of the graph
`u ↦ (u, u, γ u)` in `Ĥ_{q_out} ⊕ Ĥ_{m_out} ⊕ B` (the same construction as `Va`), with
`Fo.q`, `Fo.m`, `Fo.γ` the three components. Then:

* `outsideKerClosedForm F Fa ρa hq hm : KerClosedForm (OutV …) B` — `closed₀` with constant `1`
  (the norm of `Vo` is `q + m + ‖γ‖²`), `γ` surjective because `F.γ` is;
* `outRestr : V →L[ℝ] OutV …` (`ρo`), bounded (`‖ρo u‖² ≤ q + ‖ι‖² + ‖γ‖²`), dense range;
* `outRestr_γ` (`γo`), `outRestr_q_split` (`q_split`), `outRestr_ι_split` (`ι_split`): exact.

When `F` is the AtlasPort form and `ρa` the restriction to the annulus, `q_out(u,u)` is literally
the energy of `u` over the complement of the annulus (`CollarDtNRestrictionEnergy`), so `Fo` is
the form closure of the outside energy.

**Gluing reduction** (`glue_of_dense`). Given `q_split`, `ι_split` and the closedness of `F`,
`‖u‖² ≤ K (‖ρo u‖² + ‖ρa u‖²)` (`exists_norm_sq_le_restr`), so `ρa` restricted to `ker ρo` is
antilipschitz and has **closed range**. Hence `glue_ann` (`∀ w, γ w = 0 → ∃ u, ρo u = 0 ∧ ρa u = w`)
follows as soon as `ker γ_a ⊆ closure (ρa '' ker ρo)` — e.g. when the zero-trace annulus elements
are limits of restrictions of sections supported in the open annulus. Symmetrically for
`glue_out`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real NNReal
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Bilinear-form helpers -/

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A symmetric continuous bilinear form, nonnegative on the diagonal, as a `PosForm`. -/
def PosForm.ofCLM (Q : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ u v, Q u v = Q v u) (hn : ∀ u, 0 ≤ Q u u) :
    PosForm V where
  b := Q.toLinearMap₁₂
  symm := hs
  nonneg := hn

theorem PosForm.ofCLM_b (Q : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ u v, Q u v = Q v u)
    (hn : ∀ u, 0 ≤ Q u u) (u v : V) : (PosForm.ofCLM Q hs hn).b u v = Q u v := rfl

theorem self_le_opNorm₂ (Q : V →L[ℝ] V →L[ℝ] ℝ) (u : V) : Q u u ≤ ‖Q‖ * ‖u‖ ^ 2 := by
  have h := Q.le_opNorm₂ u u
  rw [Real.norm_eq_abs] at h
  calc Q u u ≤ |Q u u| := le_abs_self _
    _ ≤ ‖Q‖ * ‖u‖ * ‖u‖ := h
    _ = _ := by ring

end Helpers

/-! ### The outside piece -/

section Outside

variable {V B H Va : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  (F : ClosedForm V B H) (Fa : KerClosedForm Va B) (ρa : V →L[ℝ] Va)
  (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u)
  (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2)

/-- The outside energy form `q_out = F.q − Fa.q ∘ ρa`. -/
def outQForm : V →L[ℝ] V →L[ℝ] ℝ := F.q - Fa.q.bilinearComp ρa ρa

/-- The outside mass form `m_out = ⟪ι ·, ι ·⟫ − Fa.m ∘ ρa`. -/
def outMForm : V →L[ℝ] V →L[ℝ] ℝ := F.ambientForm - Fa.m.bilinearComp ρa ρa

theorem outQForm_apply (u v : V) : outQForm F Fa ρa u v = F.q u v - Fa.q (ρa u) (ρa v) := rfl

theorem outMForm_apply (u v : V) :
    outMForm F Fa ρa u v = ⟪F.ι u, F.ι v⟫_ℝ - Fa.m (ρa u) (ρa v) := rfl

/-- `q_out` as a `PosForm`. -/
def outQ : PosForm V :=
  PosForm.ofCLM (outQForm F Fa ρa)
    (fun u v => by rw [outQForm_apply, outQForm_apply, F.symm, Fa.q_symm])
    (fun u => by rw [outQForm_apply]; linarith [hq u])

/-- `m_out` as a `PosForm`. -/
def outM : PosForm V :=
  PosForm.ofCLM (outMForm F Fa ρa)
    (fun u v => by rw [outMForm_apply, outMForm_apply, real_inner_comm, Fa.m_symm])
    (fun u => by rw [outMForm_apply, real_inner_self_eq_norm_sq]; linarith [hm u])

/-- The ambient Hilbert space `Ĥ_{q_out} ⊕ Ĥ_{m_out} ⊕ B` of the outside piece. -/
def OutK : Type _ :=
  WithLp 2 ((outQ F Fa ρa hq).Hilb × WithLp 2 ((outM F Fa ρa hm).Hilb × B))

instance instNACGOutK : NormedAddCommGroup (OutK F Fa ρa hq hm) :=
  inferInstanceAs (NormedAddCommGroup
    (WithLp 2 ((outQ F Fa ρa hq).Hilb × WithLp 2 ((outM F Fa ρa hm).Hilb × B))))
instance instIPSOutK : InnerProductSpace ℝ (OutK F Fa ρa hq hm) :=
  inferInstanceAs (InnerProductSpace ℝ
    (WithLp 2 ((outQ F Fa ρa hq).Hilb × WithLp 2 ((outM F Fa ρa hm).Hilb × B))))
instance instCSOutK : CompleteSpace (OutK F Fa ρa hq hm) :=
  inferInstanceAs (CompleteSpace
    (WithLp 2 ((outQ F Fa ρa hq).Hilb × WithLp 2 ((outM F Fa ρa hm).Hilb × B))))

/-- The graph map `u ↦ (u, u, γ u)`. -/
def outΦ : V →ₗ[ℝ] OutK F Fa ρa hq hm where
  toFun u := WithLp.toLp 2 ((outQ F Fa ρa hq).emb u,
    WithLp.toLp 2 ((outM F Fa ρa hm).emb u, F.γ u))
  map_add' u v := by simp only [map_add]; rfl
  map_smul' c u := by simp only [map_smul]; rfl

/-- The `q`-component. -/
def outπq : OutK F Fa ρa hq hm →L[ℝ] (outQ F Fa ρa hq).Hilb :=
  WithLp.fstL 2 ℝ (outQ F Fa ρa hq).Hilb (WithLp 2 ((outM F Fa ρa hm).Hilb × B))

/-- The `m`-component. -/
def outπm : OutK F Fa ρa hq hm →L[ℝ] (outM F Fa ρa hm).Hilb :=
  (WithLp.fstL 2 ℝ (outM F Fa ρa hm).Hilb B).comp
    (WithLp.sndL 2 ℝ (outQ F Fa ρa hq).Hilb (WithLp 2 ((outM F Fa ρa hm).Hilb × B)))

/-- The trace component. -/
def outπγ : OutK F Fa ρa hq hm →L[ℝ] B :=
  (WithLp.sndL 2 ℝ (outM F Fa ρa hm).Hilb B).comp
    (WithLp.sndL 2 ℝ (outQ F Fa ρa hq).Hilb (WithLp 2 ((outM F Fa ρa hm).Hilb × B)))

theorem outπq_Φ (u : V) : outπq F Fa ρa hq hm (outΦ F Fa ρa hq hm u) = (outQ F Fa ρa hq).emb u :=
  rfl
theorem outπm_Φ (u : V) : outπm F Fa ρa hq hm (outΦ F Fa ρa hq hm u) = (outM F Fa ρa hm).emb u :=
  rfl
theorem outπγ_Φ (u : V) : outπγ F Fa ρa hq hm (outΦ F Fa ρa hq hm u) = F.γ u := rfl

theorem norm_sq_outK (k : OutK F Fa ρa hq hm) :
    ‖k‖ ^ 2 = ‖outπq F Fa ρa hq hm k‖ ^ 2 + ‖outπm F Fa ρa hq hm k‖ ^ 2 +
      ‖outπγ F Fa ρa hq hm k‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (α := (outQ F Fa ρa hq).Hilb)
    (β := WithLp 2 ((outM F Fa ρa hm).Hilb × B)) k
  have h2 := WithLp.prod_norm_sq_eq_of_L2 (α := (outM F Fa ρa hm).Hilb) (β := B) (WithLp.snd k)
  change ‖k‖ ^ 2 = ‖WithLp.fst k‖ ^ 2 + ‖WithLp.fst (WithLp.snd k)‖ ^ 2 +
    ‖WithLp.snd (WithLp.snd k)‖ ^ 2
  rw [h1, h2]; ring

/-- The outside energy space: closure of the graph. -/
def OutVSub : Submodule ℝ (OutK F Fa ρa hq hm) :=
  (LinearMap.range (outΦ F Fa ρa hq hm)).topologicalClosure

/-- **The outside energy space `Vo`.** -/
abbrev OutV : Type _ := OutVSub F Fa ρa hq hm

instance instNACGOutV : NormedAddCommGroup (OutV F Fa ρa hq hm) := Submodule.normedAddCommGroup _
instance instIPSOutV : InnerProductSpace ℝ (OutV F Fa ρa hq hm) := Submodule.innerProductSpace _
instance instNSOutV : NormedSpace ℝ (OutV F Fa ρa hq hm) := InnerProductSpace.toNormedSpace
instance instCSOutV : CompleteSpace (OutV F Fa ρa hq hm) :=
  Submodule.topologicalClosure.completeSpace _

/-- The inclusion `Vo → K`. -/
def outιV : OutV F Fa ρa hq hm →L[ℝ] OutK F Fa ρa hq hm := (OutVSub F Fa ρa hq hm).subtypeL

theorem norm_sq_outΦ (u : V) :
    ‖outΦ F Fa ρa hq hm u‖ ^ 2 =
      (F.q u u - Fa.q (ρa u) (ρa u)) + (‖F.ι u‖ ^ 2 - Fa.m (ρa u) (ρa u)) + ‖F.γ u‖ ^ 2 := by
  rw [norm_sq_outK, outπq_Φ, outπm_Φ, outπγ_Φ, PosForm.norm_emb_sq, PosForm.norm_emb_sq]
  change outQForm F Fa ρa u u + outMForm F Fa ρa u u + _ = _
  rw [outQForm_apply, outMForm_apply, real_inner_self_eq_norm_sq]

/-- `‖Φ u‖² ≤ (‖q‖ + ‖ι‖² + ‖γ‖² + ‖q_a‖ ‖ρa‖²) ‖u‖²`. -/
def outConst : ℝ := ‖F.q‖ + ‖F.ι‖ ^ 2 + ‖F.γ‖ ^ 2 + ‖Fa.q‖ * ‖ρa‖ ^ 2

theorem outConst_nonneg : 0 ≤ outConst F Fa ρa := by unfold outConst; positivity

theorem norm_sq_outΦ_le (u : V) :
    ‖outΦ F Fa ρa hq hm u‖ ^ 2 ≤ outConst F Fa ρa * ‖u‖ ^ 2 := by
  rw [norm_sq_outΦ]
  have h1 := self_le_opNorm₂ F.q u
  have h2 : -Fa.q (ρa u) (ρa u) ≤ ‖Fa.q‖ * ‖ρa‖ ^ 2 * ‖u‖ ^ 2 := by
    have := self_le_opNorm₂ (-Fa.q) (ρa u)
    rw [ContinuousLinearMap.opNorm_neg] at this
    have h3 : ‖ρa u‖ ^ 2 ≤ (‖ρa‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (ρa.le_opNorm u) 2
    calc -Fa.q (ρa u) (ρa u) = (-Fa.q) (ρa u) (ρa u) := rfl
      _ ≤ ‖Fa.q‖ * ‖ρa u‖ ^ 2 := this
      _ ≤ ‖Fa.q‖ * (‖ρa‖ * ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left h3 (norm_nonneg Fa.q)
      _ = _ := by ring
  have h4 : ‖F.ι u‖ ^ 2 ≤ ‖F.ι‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.ι.le_opNorm u) 2
  have h5 : ‖F.γ u‖ ^ 2 ≤ ‖F.γ‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.γ.le_opNorm u) 2
  have h6 := Fa.m_nonneg (ρa u)
  unfold outConst
  nlinarith

/-- The graph element in `Vo`. -/
def outΦV : V →ₗ[ℝ] OutV F Fa ρa hq hm :=
  (outΦ F Fa ρa hq hm).codRestrict (OutVSub F Fa ρa hq hm) fun u =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)

/-- **The outside restriction `ρo : V →L[ℝ] Vo`.** -/
def outRestr : V →L[ℝ] OutV F Fa ρa hq hm :=
  (outΦV F Fa ρa hq hm).mkContinuous (Real.sqrt (outConst F Fa ρa)) fun u => by
    have h := norm_sq_outΦ_le F Fa ρa hq hm u
    have : ‖outΦV F Fa ρa hq hm u‖ = ‖outΦ F Fa ρa hq hm u‖ := rfl
    rw [this]
    rw [← Real.sqrt_sq (norm_nonneg (outΦ F Fa ρa hq hm u)), ← Real.sqrt_sq (norm_nonneg u),
      ← Real.sqrt_mul (outConst_nonneg F Fa ρa)]
    exact Real.sqrt_le_sqrt h

@[simp] theorem coe_outRestr (u : V) :
    ((outRestr F Fa ρa hq hm u : OutV F Fa ρa hq hm) : OutK F Fa ρa hq hm) =
      outΦ F Fa ρa hq hm u := rfl

theorem outRestr_denseRange : DenseRange (outRestr F Fa ρa hq hm) := by
  rw [DenseRange, Subtype.dense_iff]
  intro k hk
  have h2 : k ∈ ((LinearMap.range (outΦ F Fa ρa hq hm)).topologicalClosure : Set _) := hk
  rw [Submodule.topologicalClosure_coe, LinearMap.coe_range] at h2
  rw [← Set.range_comp]
  exact h2

/-- **The outside form** `Fo.q(x, y) = ⟪πq x, πq y⟫`. -/
def outQV : OutV F Fa ρa hq hm →L[ℝ] OutV F Fa ρa hq hm →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((outπq F Fa ρa hq hm).comp (outιV F Fa ρa hq hm))
    ((outπq F Fa ρa hq hm).comp (outιV F Fa ρa hq hm))

/-- **The outside mass** `Fo.m(x, y) = ⟪πm x, πm y⟫`. -/
def outMV : OutV F Fa ρa hq hm →L[ℝ] OutV F Fa ρa hq hm →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((outπm F Fa ρa hq hm).comp (outιV F Fa ρa hq hm))
    ((outπm F Fa ρa hq hm).comp (outιV F Fa ρa hq hm))

/-- **The outside trace.** -/
def outγV : OutV F Fa ρa hq hm →L[ℝ] B := (outπγ F Fa ρa hq hm).comp (outιV F Fa ρa hq hm)

theorem outQV_apply (x y : OutV F Fa ρa hq hm) :
    outQV F Fa ρa hq hm x y = ⟪outπq F Fa ρa hq hm x, outπq F Fa ρa hq hm y⟫_ℝ := rfl
theorem outMV_apply (x y : OutV F Fa ρa hq hm) :
    outMV F Fa ρa hq hm x y = ⟪outπm F Fa ρa hq hm x, outπm F Fa ρa hq hm y⟫_ℝ := rfl
theorem outγV_apply (x : OutV F Fa ρa hq hm) :
    outγV F Fa ρa hq hm x = outπγ F Fa ρa hq hm x := rfl

theorem norm_sq_outV (x : OutV F Fa ρa hq hm) :
    ‖x‖ ^ 2 = outQV F Fa ρa hq hm x x + outMV F Fa ρa hq hm x x + ‖outγV F Fa ρa hq hm x‖ ^ 2 := by
  rw [outQV_apply, outMV_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    outγV_apply, ← norm_sq_outK]
  rfl

/-- **`γo`**: `Fo.γ (ρo u) = F.γ u`. -/
theorem outRestr_γ (u : V) : outγV F Fa ρa hq hm (outRestr F Fa ρa hq hm u) = F.γ u := rfl

/-- **`q_split`**: `F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v)`. -/
theorem outRestr_q_split (u v : V) :
    F.q u v = outQV F Fa ρa hq hm (outRestr F Fa ρa hq hm u) (outRestr F Fa ρa hq hm v) +
      Fa.q (ρa u) (ρa v) := by
  rw [outQV_apply]
  change _ = ⟪(outQ F Fa ρa hq).emb u, (outQ F Fa ρa hq).emb v⟫_ℝ + _
  rw [PosForm.inner_emb]
  change _ = outQForm F Fa ρa u v + _
  rw [outQForm_apply]; ring

/-- **`ι_split`**: `⟪ι u, ι v⟫ = Fo.m (ρo u) (ρo v) + Fa.m (ρa u) (ρa v)`. -/
theorem outRestr_ι_split (u v : V) :
    ⟪F.ι u, F.ι v⟫_ℝ = outMV F Fa ρa hq hm (outRestr F Fa ρa hq hm u) (outRestr F Fa ρa hq hm v) +
      Fa.m (ρa u) (ρa v) := by
  rw [outMV_apply]
  change _ = ⟪(outM F Fa ρa hm).emb u, (outM F Fa ρa hm).emb v⟫_ℝ + _
  rw [PosForm.inner_emb]
  change _ = outMForm F Fa ρa u v + _
  rw [outMForm_apply]; ring

/-- **The outside piece as a `KerClosedForm`**: form `Fo.q`, mass `Fo.m`, trace `Fo.γ` on the
closure `Vo` of the outside graph. -/
def outsideKerClosedForm : KerClosedForm (OutV F Fa ρa hq hm) B where
  q := outQV F Fa ρa hq hm
  q_symm x y := by rw [outQV_apply, outQV_apply, real_inner_comm]
  m := outMV F Fa ρa hq hm
  m_symm x y := by rw [outMV_apply, outMV_apply, real_inner_comm]
  m_nonneg x := by rw [outMV_apply]; exact real_inner_self_nonneg
  γ := outγV F Fa ρa hq hm
  surj φ := by
    obtain ⟨u, hu⟩ := F.surj φ
    exact ⟨outRestr F Fa ρa hq hm u, hu⟩
  q_nonneg₀ x _ := by rw [outQV_apply]; exact real_inner_self_nonneg
  closed₀ := ⟨1, one_pos, fun x hx => by
    rw [one_mul, norm_sq_outV, hx, norm_zero]; simp⟩

@[simp] theorem outsideKerClosedForm_γ :
    (outsideKerClosedForm F Fa ρa hq hm).γ = outγV F Fa ρa hq hm := rfl
@[simp] theorem outsideKerClosedForm_q :
    (outsideKerClosedForm F Fa ρa hq hm).q = outQV F Fa ρa hq hm := rfl
@[simp] theorem outsideKerClosedForm_m :
    (outsideKerClosedForm F Fa ρa hq hm).m = outMV F Fa ρa hq hm := rfl

/-- **Vanishing of `ρo`**: if `u` has no outside energy, no outside mass and zero trace. -/
theorem outRestr_eq_zero_of {u : V} (hq' : F.q u u = Fa.q (ρa u) (ρa u))
    (hm' : ‖F.ι u‖ ^ 2 = Fa.m (ρa u) (ρa u)) (hγ : F.γ u = 0) :
    outRestr F Fa ρa hq hm u = 0 := by
  have h0 := norm_sq_outΦ F Fa ρa hq hm u
  rw [← hq', ← hm', hγ, norm_zero] at h0
  have h1 : ‖outRestr F Fa ρa hq hm u‖ ^ 2 = 0 := by
    change ‖outΦ F Fa ρa hq hm u‖ ^ 2 = 0
    rw [h0]; ring
  exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)

end Outside

/-! ### The gluing reduction -/

section Glue

variable {V B H Vo Va : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  {F : ClosedForm V B H} {Fo : KerClosedForm Vo B} {Fa : KerClosedForm Va B}
  {ρo : V →L[ℝ] Vo} {ρa : V →L[ℝ] Va}

/-- **The restrictions control the norm**: `‖u‖² ≤ K (‖ρo u‖² + ‖ρa u‖²)`. -/
theorem exists_norm_sq_le_restr
    (q_split : ∀ u v, F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v))
    (ι_split : ∀ u v, ⟪F.ι u, F.ι v⟫_ℝ = Fo.m (ρo u) (ρo v) + Fa.m (ρa u) (ρa v)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖u‖ ^ 2 ≤ K * (‖ρo u‖ ^ 2 + ‖ρa u‖ ^ 2) := by
  obtain ⟨c, hc, hcl⟩ := F.closed
  set M := ‖Fo.q‖ + ‖Fo.m‖ + ‖Fa.q‖ + ‖Fa.m‖
  have hM : 0 ≤ M := by positivity
  refine ⟨c⁻¹ * M, by positivity, fun u => ?_⟩
  have h := hcl u
  rw [q_split, ← real_inner_self_eq_norm_sq (F.ι u), ι_split] at h
  have e1 := self_le_opNorm₂ Fo.q (ρo u)
  have e2 := self_le_opNorm₂ Fo.m (ρo u)
  have e3 := self_le_opNorm₂ Fa.q (ρa u)
  have e4 := self_le_opNorm₂ Fa.m (ρa u)
  have hbound : c * ‖u‖ ^ 2 ≤ M * (‖ρo u‖ ^ 2 + ‖ρa u‖ ^ 2) := by
    have n1 := norm_nonneg Fo.q
    have n2 := norm_nonneg Fo.m
    have n3 := norm_nonneg Fa.q
    have n4 := norm_nonneg Fa.m
    have p1 := sq_nonneg ‖ρo u‖
    have p2 := sq_nonneg ‖ρa u‖
    simp only [M]; nlinarith
  rw [mul_assoc, le_inv_mul_iff₀ hc]
  exact hbound

/-- **`ρa` on `ker ρo` has closed range.** -/
theorem isClosed_restr_range_ker
    (q_split : ∀ u v, F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v))
    (ι_split : ∀ u v, ⟪F.ι u, F.ι v⟫_ℝ = Fo.m (ρo u) (ρo v) + Fa.m (ρa u) (ρa v)) :
    IsClosed (ρa '' {u | ρo u = 0}) := by
  obtain ⟨K, hK, hb⟩ := exists_norm_sq_le_restr q_split ι_split
  set W : Submodule ℝ V := LinearMap.ker (ρo : V →ₗ[ℝ] Vo)
  haveI : CompleteSpace W := (ρo.isClosed_ker).completeSpace_coe
  set g : W →L[ℝ] Va := ρa.comp W.subtypeL
  have hg : ∀ w : W, ‖w‖ ≤ (⟨Real.sqrt K, Real.sqrt_nonneg K⟩ : ℝ≥0) * ‖g w‖ := by
    intro w
    have h := hb w
    have h0 : ρo (w : V) = 0 := w.2
    rw [h0, norm_zero] at h
    change ‖(w : V)‖ ≤ Real.sqrt K * ‖ρa w‖
    rw [← Real.sqrt_sq (norm_nonneg (w : V)), ← Real.sqrt_sq (norm_nonneg (ρa w)),
      ← Real.sqrt_mul hK]
    refine Real.sqrt_le_sqrt ?_
    simpa using h
  have hcl := (g.antilipschitz_of_bound hg).isClosed_range g.uniformContinuous
  have e : Set.range g = ρa '' {u | ρo u = 0} := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w, w.2, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  rwa [← e]

/-- **Gluing from density, annulus side.** If every zero-trace annulus element is a limit of
restrictions of global elements with zero outside restriction, then `glue_ann` holds. -/
theorem glue_ann_of_dense
    (q_split : ∀ u v, F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v))
    (ι_split : ∀ u v, ⟪F.ι u, F.ι v⟫_ℝ = Fo.m (ρo u) (ρo v) + Fa.m (ρa u) (ρa v))
    (hdense : ∀ w, Fa.γ w = 0 → w ∈ closure (ρa '' {u | ρo u = 0})) :
    ∀ w, Fa.γ w = 0 → ∃ u, ρo u = 0 ∧ ρa u = w := by
  intro w hw
  have h := hdense w hw
  rw [(isClosed_restr_range_ker q_split ι_split).closure_eq] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, hu, rfl⟩

/-- **Gluing from density, outside side.** -/
theorem glue_out_of_dense
    (q_split : ∀ u v, F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v))
    (ι_split : ∀ u v, ⟪F.ι u, F.ι v⟫_ℝ = Fo.m (ρo u) (ρo v) + Fa.m (ρa u) (ρa v))
    (hdense : ∀ w, Fo.γ w = 0 → w ∈ closure (ρo '' {u | ρa u = 0})) :
    ∀ w, Fo.γ w = 0 → ∃ u, ρo u = w ∧ ρa u = 0 := by
  intro w hw
  have h := hdense w hw
  rw [(isClosed_restr_range_ker (Fo := Fa) (Fa := Fo) (ρo := ρa) (ρa := ρo)
    (fun u v => by rw [q_split, add_comm]) (fun u v => by rw [ι_split, add_comm])).closure_eq] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, rfl, hu⟩

end Glue

/-! ### `R = Fo.R + 2π • annulusDtNOp` from the restriction data -/

section AnnulusSplit

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **`R = N_out + 2π • annulusDtNOp` from an energy-decreasing annulus restriction.** Given a
closed form `F` with boundary `TwoCircleTraceSpace`, a bounded `ρa : V → Va τ L` compatible with
the traces and decreasing the energies, the outside piece `outsideKerClosedForm F Fa ρa hq hm`
completes a `KerClosedSplitting` as soon as the two density statements `hDa`, `hDo` hold
(`glue_ann_of_dense`, `glue_out_of_dense`). -/
theorem R_eq_outside_add_two_pi_annulusDtNOp {F : ClosedForm V TwoCircleTraceSpace H} {τ L : ℝ}
    (hL : 0 < L) (ρa : V →L[ℝ] Va τ L) (γa : ∀ u, γVa τ L (ρa u) = F.γ u)
    (hq : ∀ u, (annulusKerClosedForm τ hL).q (ρa u) (ρa u) ≤ F.q u u)
    (hm : ∀ u, (annulusKerClosedForm τ hL).m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2)
    (hDa : ∀ w, γVa τ L w = 0 →
      w ∈ closure (ρa '' {u | outRestr F (annulusKerClosedForm τ hL) ρa hq hm u = 0}))
    (hDo : ∀ w, (outsideKerClosedForm F (annulusKerClosedForm τ hL) ρa hq hm).γ w = 0 →
      w ∈ closure (outRestr F (annulusKerClosedForm τ hL) ρa hq hm '' {u | ρa u = 0}))
    {μ : ℝ} (hμ : 0 < μ) :
    F.R μ = (outsideKerClosedForm F (annulusKerClosedForm τ hL) ρa hq hm).R μ +
      (2 * π) • annulusDtNOp τ μ L := by
  have qs := outRestr_q_split F (annulusKerClosedForm τ hL) ρa hq hm
  have ms := outRestr_ι_split F (annulusKerClosedForm τ hL) ρa hq hm
  exact R_eq_add_two_pi_annulusDtNOp τ hL
    (KerClosedSplitting.ofClosedForm (Fo := outsideKerClosedForm F (annulusKerClosedForm τ hL) ρa hq hm)
      (outRestr F (annulusKerClosedForm τ hL) ρa hq hm) ρa
      (outRestr_γ F (annulusKerClosedForm τ hL) ρa hq hm) γa qs ms
      (glue_out_of_dense (Fo := outsideKerClosedForm F (annulusKerClosedForm τ hL) ρa hq hm)
        (Fa := annulusKerClosedForm τ hL) qs ms hDo)
      (glue_ann_of_dense (Fo := outsideKerClosedForm F (annulusKerClosedForm τ hL) ρa hq hm)
        (Fa := annulusKerClosedForm τ hL) qs ms hDa)) hμ

end AnnulusSplit

end ArithCoh.Jorgenson.Gluing.CollarDtN
