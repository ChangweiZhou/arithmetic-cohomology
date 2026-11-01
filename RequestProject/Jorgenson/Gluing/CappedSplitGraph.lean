module

public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionOutside
public import RequestProject.Jorgenson.Gluing.DirichletConcreteIso
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Capped splittings, part 2: `Ker`-pieces as graph closures of a local model (T5, capped side)

The cap pair of a capped base is a `KerClosedForm` built from **local data only** (sections on two
disks with the convex-cap metric), so that the cap pairs of two members with the same cap profile
are literally the same form and `ICap` is `KerIso.refl`. Here the abstract layer:

* **The graph closure of a local model.** A real vector space `M` (local sections), two
  nonnegative symmetric forms `qP`, `mP` (`PosForm`: energy and mass) and a linear trace
  `γ : M →ₗ[ℝ] B`. `GV qP mP γ` is the closure of the graph `x ↦ (x, x, γ x)` in
  `Ĥ_q ⊕ Ĥ_m ⊕ B` (the construction of `Va` / `OutV`), with the three components `gQ`, `gM`,
  `gγ`; `‖x‖² = q + m + ‖γ‖²` (`norm_sq_GV`).
  `graphKerForm qP mP γ hs : KerClosedForm (GV qP mP γ) B` for any proof `hs` that `gγ` is onto
  (`closed₀` with constant `1`).
* **Proof irrelevance gives `ICap`.** `graphKerForm qP mP γ hs₁` and `graphKerForm qP mP γ hs₂`
  are definitionally equal; `graphKerIso` is `KerIso.refl`.
* **Restriction from a surface.** For a closed form `F : ClosedForm V B H`, a dense linear
  parametrization `g : W →ₗ[ℝ] V` (smooth sections) and a linear `r : W →ₗ[ℝ] M` (restriction of
  smooth sections to the local model) whose energy and mass are dominated by those of `F` and
  whose trace is the trace of `F`, the extension `graphRestr : V →L[ℝ] GV` (`extendOfNorm`)
  satisfies `gγ ∘ ρ = F.γ`, `gQ(ρu,ρu) ≤ F.q(u,u)`, `gM(ρu,ρu) ≤ ‖ι u‖²`, and `gγ` is onto
  (`graphRestr_surj`: from `F.γ` onto — the surjectivity of the model trace is inherited from the
  surface, the proof is irrelevant).
* **`graphKerSplitting`**: the `KerClosedSplitting` of `F` into the outside piece
  `outsideKerClosedForm F G ρ` and the model piece `G = graphKerForm …`, from the two density
  statements `hDa` (zero-trace model elements are limits of restrictions of sections with zero
  outside part) and `hDo` (zero-trace outside elements are limits of outside restrictions of
  sections with zero model part).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

section Graph

variable {M B : Type*} [AddCommGroup M] [Module ℝ M]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (qP mP : PosForm M) (γ : M →ₗ[ℝ] B)

/-- The ambient Hilbert space `Ĥ_q ⊕ Ĥ_m ⊕ B` of the graph. -/
def GK : Type _ := WithLp 2 (qP.Hilb × WithLp 2 (mP.Hilb × B))

instance instNACGGK : NormedAddCommGroup (GK qP mP (B := B)) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (qP.Hilb × WithLp 2 (mP.Hilb × B))))
instance instIPSGK : InnerProductSpace ℝ (GK qP mP (B := B)) :=
  inferInstanceAs (InnerProductSpace ℝ (WithLp 2 (qP.Hilb × WithLp 2 (mP.Hilb × B))))
instance instCSGK : CompleteSpace (GK qP mP (B := B)) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (qP.Hilb × WithLp 2 (mP.Hilb × B))))

/-- The graph map `x ↦ (x, x, γ x)`. -/
def gΦ : M →ₗ[ℝ] GK qP mP (B := B) where
  toFun x := WithLp.toLp 2 (qP.emb x, WithLp.toLp 2 (mP.emb x, γ x))
  map_add' x y := by simp only [map_add]; rfl
  map_smul' c x := by simp only [map_smul]; rfl

/-- The `q`-component. -/
def gπq : GK qP mP (B := B) →L[ℝ] qP.Hilb :=
  WithLp.fstL 2 ℝ qP.Hilb (WithLp 2 (mP.Hilb × B))

/-- The `m`-component. -/
def gπm : GK qP mP (B := B) →L[ℝ] mP.Hilb :=
  (WithLp.fstL 2 ℝ mP.Hilb B).comp (WithLp.sndL 2 ℝ qP.Hilb (WithLp 2 (mP.Hilb × B)))

/-- The trace component. -/
def gπγ : GK qP mP (B := B) →L[ℝ] B :=
  (WithLp.sndL 2 ℝ mP.Hilb B).comp (WithLp.sndL 2 ℝ qP.Hilb (WithLp 2 (mP.Hilb × B)))

theorem gπq_Φ (x : M) : gπq qP mP (gΦ qP mP γ x) = qP.emb x := rfl
theorem gπm_Φ (x : M) : gπm qP mP (gΦ qP mP γ x) = mP.emb x := rfl
theorem gπγ_Φ (x : M) : gπγ qP mP (gΦ qP mP γ x) = γ x := rfl

theorem norm_sq_GK (k : GK qP mP (B := B)) :
    ‖k‖ ^ 2 = ‖gπq qP mP k‖ ^ 2 + ‖gπm qP mP k‖ ^ 2 + ‖gπγ qP mP k‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (α := qP.Hilb) (β := WithLp 2 (mP.Hilb × B)) k
  have h2 := WithLp.prod_norm_sq_eq_of_L2 (α := mP.Hilb) (β := B) (WithLp.snd k)
  change ‖k‖ ^ 2 = ‖WithLp.fst k‖ ^ 2 + ‖WithLp.fst (WithLp.snd k)‖ ^ 2 +
    ‖WithLp.snd (WithLp.snd k)‖ ^ 2
  rw [h1, h2]; ring

/-- The graph closure. -/
def GSub : Submodule ℝ (GK qP mP (B := B)) := (LinearMap.range (gΦ qP mP γ)).topologicalClosure

/-- **The energy space of the local model**: the closure of the graph. -/
abbrev GV : Type _ := GSub qP mP γ

instance instNACGGV : NormedAddCommGroup (GV qP mP γ) := Submodule.normedAddCommGroup _
instance instIPSGV : InnerProductSpace ℝ (GV qP mP γ) := Submodule.innerProductSpace _
instance instNSGV : NormedSpace ℝ (GV qP mP γ) := InnerProductSpace.toNormedSpace
instance instCSGV : CompleteSpace (GV qP mP γ) := Submodule.topologicalClosure.completeSpace _

/-- The inclusion `GV → GK`. -/
def gιV : GV qP mP γ →L[ℝ] GK qP mP (B := B) := (GSub qP mP γ).subtypeL

/-- The graph element of a local section. -/
def gΦV : M →ₗ[ℝ] GV qP mP γ :=
  (gΦ qP mP γ).codRestrict (GSub qP mP γ) fun x =>
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x)

@[simp] theorem coe_gΦV (x : M) : ((gΦV qP mP γ x : GV qP mP γ) : GK qP mP (B := B)) =
    gΦ qP mP γ x := rfl

theorem gΦV_denseRange : DenseRange (gΦV qP mP γ) := by
  rw [DenseRange, Subtype.dense_iff]
  intro k hk
  have h2 : k ∈ ((LinearMap.range (gΦ qP mP γ)).topologicalClosure : Set _) := hk
  rw [Submodule.topologicalClosure_coe, LinearMap.coe_range] at h2
  rw [← Set.range_comp]
  exact h2

/-- **The model energy** `gQ(x, y) = ⟪πq x, πq y⟫`. -/
def gQ : GV qP mP γ →L[ℝ] GV qP mP γ →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((gπq qP mP).comp (gιV qP mP γ)) ((gπq qP mP).comp (gιV qP mP γ))

/-- **The model mass** `gM(x, y) = ⟪πm x, πm y⟫`. -/
def gM : GV qP mP γ →L[ℝ] GV qP mP γ →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp ((gπm qP mP).comp (gιV qP mP γ)) ((gπm qP mP).comp (gιV qP mP γ))

/-- **The model trace.** -/
def gγ : GV qP mP γ →L[ℝ] B := (gπγ qP mP).comp (gιV qP mP γ)

theorem gQ_apply (x y : GV qP mP γ) :
    gQ qP mP γ x y = ⟪gπq qP mP (gιV qP mP γ x), gπq qP mP (gιV qP mP γ y)⟫_ℝ := rfl
theorem gM_apply (x y : GV qP mP γ) :
    gM qP mP γ x y = ⟪gπm qP mP (gιV qP mP γ x), gπm qP mP (gιV qP mP γ y)⟫_ℝ := rfl
theorem gγ_apply (x : GV qP mP γ) : gγ qP mP γ x = gπγ qP mP (gιV qP mP γ x) := rfl

theorem gQ_ΦV (x y : M) : gQ qP mP γ (gΦV qP mP γ x) (gΦV qP mP γ y) = qP.b x y := by
  rw [gQ_apply]; exact PosForm.inner_emb qP x y

theorem gM_ΦV (x y : M) : gM qP mP γ (gΦV qP mP γ x) (gΦV qP mP γ y) = mP.b x y := by
  rw [gM_apply]; exact PosForm.inner_emb mP x y

theorem gγ_ΦV (x : M) : gγ qP mP γ (gΦV qP mP γ x) = γ x := rfl

theorem norm_sq_GV (x : GV qP mP γ) :
    ‖x‖ ^ 2 = gQ qP mP γ x x + gM qP mP γ x x + ‖gγ qP mP γ x‖ ^ 2 := by
  rw [gQ_apply, gM_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, gγ_apply,
    ← norm_sq_GK]
  rfl

theorem norm_sq_gΦV (x : M) : ‖gΦV qP mP γ x‖ ^ 2 = qP.b x x + mP.b x x + ‖γ x‖ ^ 2 := by
  rw [norm_sq_GV, gQ_ΦV, gM_ΦV, gγ_ΦV]

/-- **The local model as a `KerClosedForm`**, given (any proof) that its trace is onto. -/
def graphKerForm (hs : Function.Surjective (gγ qP mP γ)) : KerClosedForm (GV qP mP γ) B where
  q := gQ qP mP γ
  q_symm x y := by rw [gQ_apply, gQ_apply, real_inner_comm]
  m := gM qP mP γ
  m_symm x y := by rw [gM_apply, gM_apply, real_inner_comm]
  m_nonneg x := by rw [gM_apply]; exact real_inner_self_nonneg
  γ := gγ qP mP γ
  surj := hs
  q_nonneg₀ x _ := by rw [gQ_apply]; exact real_inner_self_nonneg
  closed₀ := ⟨1, one_pos, fun x hx => by
    rw [one_mul, norm_sq_GV]
    have : gγ qP mP γ x = 0 := hx
    rw [this, norm_zero]; simp⟩

@[simp] theorem graphKerForm_q (hs) : (graphKerForm qP mP γ hs).q = gQ qP mP γ := rfl
@[simp] theorem graphKerForm_m (hs) : (graphKerForm qP mP γ hs).m = gM qP mP γ := rfl
@[simp] theorem graphKerForm_γ (hs) : (graphKerForm qP mP γ hs).γ = gγ qP mP γ := rfl

/-- **The model pieces built from the same local data are the same form** (proof irrelevance). -/
theorem graphKerForm_eq (hs₁ hs₂ : Function.Surjective (gγ qP mP γ)) :
    graphKerForm qP mP γ hs₁ = graphKerForm qP mP γ hs₂ := rfl

/-- **`ICap`**: the model pieces of two surfaces with the same local data are isometric
(`KerIso.refl`). -/
def graphKerIso (hs₁ hs₂ : Function.Surjective (gγ qP mP γ)) :
    KerIso (graphKerForm qP mP γ hs₁) (graphKerForm qP mP γ hs₂) :=
  KerIso.refl _

end Graph

/-! ### Restriction from a surface -/

section Restr

variable {M B W V H : Type*} [AddCommGroup M] [Module ℝ M]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (qP mP : PosForm M) (γ : M →ₗ[ℝ] B) (F : ClosedForm V B H) (g : W →ₗ[ℝ] V)
  (r : W →ₗ[ℝ] M)

/-- **Data of a restriction from a surface to a local model**: a dense parametrization `g` of
the form domain and a linear restriction `r` of the parameters to local sections, with energy
and mass dominated by those of `F` and the same trace. -/
structure RestrData : Prop where
  dense : DenseRange g
  q_le : ∀ w, qP.b (r w) (r w) ≤ F.q (g w) (g w)
  m_le : ∀ w, mP.b (r w) (r w) ≤ ‖F.ι (g w)‖ ^ 2
  γ_eq : ∀ w, γ (r w) = F.γ (g w)

variable {qP mP γ F g r} (hR : RestrData qP mP γ F g r)

/-- The bound constant `‖q‖ + ‖ι‖² + ‖γ‖²`. -/
def restrConst (F' : ClosedForm V B H) : ℝ := ‖F'.q‖ + ‖F'.ι‖ ^ 2 + ‖F'.γ‖ ^ 2

theorem restrConst_nonneg (F' : ClosedForm V B H) : 0 ≤ restrConst F' := by
  unfold restrConst; positivity

include hR in
theorem norm_gΦV_r_le (w : W) :
    ‖gΦV qP mP γ (r w)‖ ≤ Real.sqrt (restrConst F) * ‖g w‖ := by
  have h0 := norm_sq_gΦV qP mP γ (r w)
  have h1 := self_le_opNorm₂ F.q (g w)
  have h4 : ‖F.ι (g w)‖ ^ 2 ≤ ‖F.ι‖ ^ 2 * ‖g w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.ι.le_opNorm _) 2
  have h5 : ‖F.γ (g w)‖ ^ 2 ≤ ‖F.γ‖ ^ 2 * ‖g w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.γ.le_opNorm _) 2
  have hq := hR.q_le w
  have hm := hR.m_le w
  have hγ := hR.γ_eq w
  have hsq : ‖gΦV qP mP γ (r w)‖ ^ 2 ≤ restrConst F * ‖g w‖ ^ 2 := by
    rw [h0, hγ]; unfold restrConst; nlinarith
  rw [← Real.sqrt_sq (norm_nonneg (gΦV qP mP γ (r w))), ← Real.sqrt_sq (norm_nonneg (g w)),
    ← Real.sqrt_mul (restrConst_nonneg F)]
  exact Real.sqrt_le_sqrt hsq

variable (qP mP γ g r) in
/-- **The restriction `ρ : V →L[ℝ] GV`** to the local model (continuous extension of
`g w ↦ gΦV (r w)`). -/
def graphRestr : V →L[ℝ] GV qP mP γ := ((gΦV qP mP γ).comp r).extendOfNorm g

include hR in
theorem graphRestr_apply (w : W) : graphRestr qP mP γ g r (g w) = gΦV qP mP γ (r w) :=
  LinearMap.extendOfNorm_eq hR.dense ⟨_, norm_gΦV_r_le hR⟩ w

include hR in
/-- **Trace compatibility** `γ_model ∘ ρ = F.γ`. -/
theorem graphRestr_γ (u : V) : gγ qP mP γ (graphRestr qP mP γ g r u) = F.γ u := by
  refine hR.dense.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  rw [graphRestr_apply hR, gγ_ΦV, hR.γ_eq]

include hR in
/-- **Energy decrease** on the whole form domain. -/
theorem graphRestr_q_le (u : V) :
    gQ qP mP γ (graphRestr qP mP γ g r u) (graphRestr qP mP γ g r u) ≤ F.q u u := by
  refine hR.dense.induction_on u (isClosed_le (by fun_prop) (by fun_prop)) fun w => ?_
  rw [graphRestr_apply hR, gQ_ΦV]; exact hR.q_le w

include hR in
/-- **Mass decrease** on the whole form domain. -/
theorem graphRestr_m_le (u : V) :
    gM qP mP γ (graphRestr qP mP γ g r u) (graphRestr qP mP γ g r u) ≤ ‖F.ι u‖ ^ 2 := by
  refine hR.dense.induction_on u (isClosed_le (by fun_prop) (by fun_prop)) fun w => ?_
  rw [graphRestr_apply hR, gM_ΦV]; exact hR.m_le w

include hR in
/-- **The model trace is onto**, inherited from the surface trace. -/
theorem graphRestr_surj : Function.Surjective (gγ qP mP γ) := fun φ => by
  obtain ⟨u, hu⟩ := F.surj φ
  exact ⟨graphRestr qP mP γ g r u, by rw [graphRestr_γ hR, hu]⟩

/-- The model piece of a restriction datum. -/
abbrev restrKerForm : KerClosedForm (GV qP mP γ) B := graphKerForm qP mP γ (graphRestr_surj hR)

/-- The restriction as a map into the model piece, with the energy and mass bounds in the form
needed by `outsideKerClosedForm`. -/
theorem restrKerForm_q_le (u : V) :
    (restrKerForm hR).q (graphRestr qP mP γ g r u) (graphRestr qP mP γ g r u) ≤ F.q u u :=
  graphRestr_q_le hR u

theorem restrKerForm_m_le (u : V) :
    (restrKerForm hR).m (graphRestr qP mP γ g r u) (graphRestr qP mP γ g r u) ≤ ‖F.ι u‖ ^ 2 :=
  graphRestr_m_le hR u

theorem restrKerForm_γ (u : V) :
    (restrKerForm hR).γ (graphRestr qP mP γ g r u) = F.γ u := graphRestr_γ hR u

/-- **The outside piece** `X°` of a restriction datum. -/
abbrev restrOutside :=
  outsideKerClosedForm F (restrKerForm hR) (graphRestr qP mP γ g r) (restrKerForm_q_le hR)
    (restrKerForm_m_le hR)

/-- The outside restriction `ρo`. -/
abbrev restrOutRestr :=
  outRestr F (restrKerForm hR) (graphRestr qP mP γ g r) (restrKerForm_q_le hR)
    (restrKerForm_m_le hR)

/-- **The model density statement `hDa`**: every zero-trace model element is a limit of
restrictions of global elements with zero outside restriction. -/
def ModelDense : Prop :=
  ∀ w, gγ qP mP γ w = 0 →
    w ∈ closure (graphRestr qP mP γ g r '' {u | restrOutRestr hR u = 0})

/-- **The outside density statement `hDo`**: every zero-trace outside element is a limit of
outside restrictions of global elements with zero model restriction. -/
def OutsideDense : Prop :=
  ∀ w, (restrOutside hR).γ w = 0 →
    w ∈ closure (restrOutRestr hR '' {u | graphRestr qP mP γ g r u = 0})

/-- **The splitting of `F` along the boundary of the local model** into the outside piece and the
model piece, from the two density statements. -/
def graphKerSplitting (hDa : ModelDense hR) (hDo : OutsideDense hR) :
    KerClosedSplitting (KerClosedForm.ofClosedForm F) (restrOutside hR) (restrKerForm hR) :=
  have qs := outRestr_q_split F (restrKerForm hR) (graphRestr qP mP γ g r)
    (restrKerForm_q_le hR) (restrKerForm_m_le hR)
  have ms := outRestr_ι_split F (restrKerForm hR) (graphRestr qP mP γ g r)
    (restrKerForm_q_le hR) (restrKerForm_m_le hR)
  KerClosedSplitting.ofClosedForm (Fo := restrOutside hR) (Fa := restrKerForm hR)
    (restrOutRestr hR) (graphRestr qP mP γ g r)
    (outRestr_γ F (restrKerForm hR) (graphRestr qP mP γ g r) (restrKerForm_q_le hR)
      (restrKerForm_m_le hR))
    (restrKerForm_γ hR) qs ms
    (glue_out_of_dense (Fo := restrOutside hR) (Fa := restrKerForm hR) qs ms hDo)
    (glue_ann_of_dense (Fo := restrOutside hR) (Fa := restrKerForm hR) qs ms hDa)

end Restr

end ArithCoh.Jorgenson.Gluing.CappedSplit
