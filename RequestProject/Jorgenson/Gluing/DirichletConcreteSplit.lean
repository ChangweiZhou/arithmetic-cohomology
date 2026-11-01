module

public import RequestProject.Jorgenson.Gluing.DirichletCancelForm
public import RequestProject.Jorgenson.Gluing.KerForm
public import RequestProject.Jorgenson.Gluing.SpectralInputsRealify

/-!
# Concrete Dirichlet splittings, part 1: pieces of a cut surface and the `Split` (T5)

Target T5 (`docs/Jorgenson/ROADMAP.md`, "Path to `hdd` (B6)"). The abstract cancellation
`DirichletCancel.hδ_of_formData` needs, for each of the four cut surfaces, a `CoerciveForm.Split`
of its Dirichlet form `(F.toFormData s hs).dirichletForm` into an exterior piece `X°` and an inner
piece (annulus / cap pair). Here the pieces are built **inside the cut surface** from a
`KerClosedSplitting` (the splitting of the form along the cut used for `R = N_out + N_ann`):

* `W₁ = {u ∈ ker γ | ρa u = 0}` (sections of the cut surface vanishing on the inner piece) and
  `W₂ = {u ∈ ker γ | ρo u = 0}` (vanishing outside), closed subspaces of the Dirichlet domain;
* their Dirichlet forms are the restriction of the energy `q + s ‖ι·‖²` (`CoerciveForm.piece`),
  with ambient space the `L²`-closure of the image (`pieceAmb`);
* `KerClosedSplitting.dirichletSplit`: **the Dirichlet form of the cut surface is the orthogonal
  sum of the two pieces**: extension by zero is the inclusion `Wᵢ ⊆ ker γ`, no cross energy
  (`q_split`, `m_split`), every `u ∈ ker γ` is `u₁ + u₂` (`glue_out` applied to `ρo u`), and
  `L² = L²₁ ⊕ L²₂` by orthogonality plus the density of `ι(ker γ)` (`DirichletDense`, proved for
  every two-circle cut by `twoCircle_dirichletDense`).

General tools:

* `unitaryOfNorm`: two dense-range maps `f : W → H`, `g : W → H'` with `‖g u‖ = ‖f u‖` give a
  unitary `U : H ≃ₗᵢ H'` with `U (f u) = g u` (`LinearEquiv.extend` of the identity);
* `CoerciveForm.Iso.ofDense`: a surjective energy-preserving map of form domains whose
  embeddings have equal norms is an `Iso` as soon as both embeddings have dense range.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.DirichletConcrete

open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.SpectralInputs

/-! ### Unitaries from isometric dense embeddings -/

section Unitary

variable {W H H' : Type*} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- The continuous linear equivalence `H ≃ H'` extending `f u ↦ g u`. -/
def equivOfNorm (f : W →ₗ[ℝ] H) (g : W →ₗ[ℝ] H') (hfg : ∀ u, ‖g u‖ = ‖f u‖)
    (hf : DenseRange f) (hg : DenseRange g) : H ≃L[ℝ] H' :=
  (LinearEquiv.refl ℝ W).extend f g hf ⟨1, fun x => by simp [hfg]⟩ hg
    ⟨1, fun x => by simp [hfg]⟩

theorem equivOfNorm_apply (f : W →ₗ[ℝ] H) (g : W →ₗ[ℝ] H') (hfg : ∀ u, ‖g u‖ = ‖f u‖)
    (hf : DenseRange f) (hg : DenseRange g) (u : W) :
    equivOfNorm f g hfg hf hg (f u) = g u := by
  rw [equivOfNorm, LinearEquiv.extend_eq]; rfl

theorem norm_equivOfNorm (f : W →ₗ[ℝ] H) (g : W →ₗ[ℝ] H') (hfg : ∀ u, ‖g u‖ = ‖f u‖)
    (hf : DenseRange f) (hg : DenseRange g) (x : H) :
    ‖equivOfNorm f g hfg hf hg x‖ = ‖x‖ := by
  refine hf.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) continuous_norm) x
  obtain ⟨u, rfl⟩ := hy
  rw [equivOfNorm_apply, hfg]

/-- **The unitary `H ≃ₗᵢ H'` with `U (f u) = g u`.** -/
def unitaryOfNorm (f : W →ₗ[ℝ] H) (g : W →ₗ[ℝ] H') (hfg : ∀ u, ‖g u‖ = ‖f u‖)
    (hf : DenseRange f) (hg : DenseRange g) : H ≃ₗᵢ[ℝ] H' :=
  { (equivOfNorm f g hfg hf hg).toLinearEquiv with
    norm_map' := norm_equivOfNorm f g hfg hf hg }

theorem unitaryOfNorm_apply (f : W →ₗ[ℝ] H) (g : W →ₗ[ℝ] H') (hfg : ∀ u, ‖g u‖ = ‖f u‖)
    (hf : DenseRange f) (hg : DenseRange g) (u : W) :
    unitaryOfNorm f g hfg hf hg (f u) = g u :=
  equivOfNorm_apply f g hfg hf hg u

end Unitary

/-! ### Pieces of a coercive form on closed subspaces -/

end ArithCoh.Jorgenson.Gluing.DirichletConcrete

namespace ArithCoh.Jorgenson.Gluing.DirichletCancel

section Piece

variable {W H : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace CoerciveForm

variable (F : CoerciveForm W H)

/-- The ambient space of a piece: the closure of `ι(K)`. -/
def pieceAmb (K : Submodule ℝ W) : Submodule ℝ H :=
  (LinearMap.range ((F.ι.comp K.subtypeL : K →L[ℝ] H) : K →ₗ[ℝ] H)).topologicalClosure

instance (K : Submodule ℝ W) : CompleteSpace (F.pieceAmb K) := by
  unfold pieceAmb; infer_instance

theorem mem_pieceAmb (K : Submodule ℝ W) (u : K) : F.ι u ∈ F.pieceAmb K :=
  Submodule.le_topologicalClosure _ ⟨u, rfl⟩

/-- The restriction of the form to a closed subspace. -/
theorem coercive_restrict (K : Submodule ℝ W) :
    IsCoercive (F.a.bilinearComp K.subtypeL K.subtypeL) := by
  obtain ⟨C, hC, hb⟩ := F.coercive
  exact ⟨C, hC, fun u => by simpa using hb (u : W)⟩

/-- **The piece of `F` on the closed subspace `K`**: the restricted form, with ambient space the
closure of `ι(K)`. -/
def piece (K : Submodule ℝ W) [CompleteSpace K] : CoerciveForm K (F.pieceAmb K) where
  a := F.a.bilinearComp K.subtypeL K.subtypeL
  coercive := F.coercive_restrict K
  symm u v := F.symm u v
  ι := (F.ι.comp K.subtypeL).codRestrict (F.pieceAmb K) (F.mem_pieceAmb K)

theorem piece_a (K : Submodule ℝ W) [CompleteSpace K] (u v : K) :
    (F.piece K).a u v = F.a u v := rfl

theorem piece_ι (K : Submodule ℝ W) [CompleteSpace K] (u : K) :
    ((F.piece K).ι u : H) = F.ι u := rfl

/-- The embedding of a piece has dense range. -/
theorem piece_denseRange (K : Submodule ℝ W) [CompleteSpace K] : DenseRange (F.piece K).ι := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [pieceAmb, Submodule.topologicalClosure_coe] at hx
  refine closure_mono ?_ hx
  rintro _ ⟨u, rfl⟩
  exact ⟨(F.piece K).ι u, ⟨u, rfl⟩, rfl⟩

end CoerciveForm

end Piece

end ArithCoh.Jorgenson.Gluing.DirichletCancel

namespace ArithCoh.Jorgenson.Gluing.DirichletConcrete

open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.SpectralInputs

/-! ### Orthogonal splittings by closed subspaces -/

section OrthoSub

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Two orthogonal closed subspaces `K₁ ⊥ K₂` whose joint orthogonal complement is `0` give an
orthogonal splitting `H = K₁ ⊕ K₂` (inclusions `subtypeL`). -/
def orthoSplitOfSub (K₁ K₂ : Submodule ℝ H) [CompleteSpace K₁] [CompleteSpace K₂]
    (horth : K₁ ≤ K₂ᗮ)
    (htot : ∀ y : H, (∀ a ∈ K₁, ⟪y, a⟫_ℝ = 0) → (∀ b ∈ K₂, ⟪y, b⟫_ℝ = 0) → y = 0) :
    OrthoSplit K₁ K₂ H where
  J₁ := K₁.subtypeL
  J₂ := K₂.subtypeL
  inner₁ _ _ := rfl
  inner₂ _ _ := rfl
  orth x y := by
    have := horth x.2
    rw [Submodule.mem_orthogonal] at this
    rw [real_inner_comm]; exact this y y.2
  complete x := by
    have hJ₁ : ∀ a : K₁, ⟪(K₁.subtypeL (adjoint K₁.subtypeL x) : H), a⟫_ℝ = ⟪x, a⟫_ℝ :=
      fun a => by
        change ⟪adjoint K₁.subtypeL x, a⟫_ℝ = _
        rw [adjoint_inner_left]; rfl
    have hJ₂ : ∀ b : K₂, ⟪(K₂.subtypeL (adjoint K₂.subtypeL x) : H), b⟫_ℝ = ⟪x, b⟫_ℝ :=
      fun b => by
        change ⟪adjoint K₂.subtypeL x, b⟫_ℝ = _
        rw [adjoint_inner_left]; rfl
    have o₁ : ∀ (a : K₁) (b : K₂), ⟪(a : H), (b : H)⟫_ℝ = 0 := fun a b => by
      have := horth a.2
      rw [Submodule.mem_orthogonal] at this
      rw [real_inner_comm]; exact this b b.2
    have h := htot (x - K₁.subtypeL (adjoint K₁.subtypeL x) - K₂.subtypeL (adjoint K₂.subtypeL x))
      (fun a ha => by
        rw [inner_sub_left, inner_sub_left]
        have e1 : ⟪(K₁.subtypeL (adjoint K₁.subtypeL x) : H), a⟫_ℝ = ⟪x, a⟫_ℝ := hJ₁ ⟨a, ha⟩
        have e2 : ⟪(K₂.subtypeL (adjoint K₂.subtypeL x) : H), a⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact o₁ ⟨a, ha⟩ _
        rw [e1, e2]; ring)
      (fun b hb => by
        rw [inner_sub_left, inner_sub_left]
        have e1 : ⟪(K₂.subtypeL (adjoint K₂.subtypeL x) : H), b⟫_ℝ = ⟪x, b⟫_ℝ := hJ₂ ⟨b, hb⟩
        have e2 : ⟪(K₁.subtypeL (adjoint K₁.subtypeL x) : H), b⟫_ℝ = 0 := o₁ _ ⟨b, hb⟩
        rw [e1, e2]; ring)
    rw [sub_sub, sub_eq_zero] at h
    exact h.symm

end OrthoSub

/-! ### `Iso` from isometric dense embeddings -/

section IsoDense

variable {W H W' H' : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **An isometry of Dirichlet problems from a surjective energy-preserving map of form domains**
whose embeddings have equal norms, when both embeddings have dense range. -/
def CoerciveForm.Iso.ofDense (F : CoerciveForm W H) (F' : CoerciveForm W' H') (T : W →L[ℝ] W')
    (surj : Function.Surjective T) (ha : ∀ u v, F'.a (T u) (T v) = F.a u v)
    (hι : ∀ u, ‖F'.ι (T u)‖ = ‖F.ι u‖) (hd : DenseRange F.ι) (hd' : DenseRange F'.ι) :
    CoerciveForm.Iso F F' where
  T := T
  U := unitaryOfNorm (F.ι : W →ₗ[ℝ] H) ((F'.ι.comp T : W →L[ℝ] H') : W →ₗ[ℝ] H') hι hd
    (by
      have : Set.range (F'.ι.comp T) = Set.range F'.ι := by
        rw [ContinuousLinearMap.coe_comp', Set.range_comp, surj.range_eq, Set.image_univ]
      change Dense (Set.range (F'.ι.comp T))
      rw [this]; exact hd')
  surj := surj
  a := ha
  ι u := (unitaryOfNorm_apply (F.ι : W →ₗ[ℝ] H) ((F'.ι.comp T : W →L[ℝ] H') : W →ₗ[ℝ] H') hι hd
    _ u).symm

end IsoDense

end ArithCoh.Jorgenson.Gluing.DirichletConcrete

namespace ArithCoh.Jorgenson.Gluing.KerForm.KerClosedSplitting

open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.SpectralInputs ArithCoh.Jorgenson.Gluing.DirichletConcrete

/-! ### The Dirichlet splitting of a cut surface -/

section Split

variable {V B H Vo Va : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  {F : ClosedForm V B H} {Fo : KerClosedForm Vo B} {Fa : KerClosedForm Va B}

variable (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa) {s : ℝ} (hs : 0 < s)

/-- The pieces exchanged. -/
def swap : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fa Fo where
  ρo := X.ρa
  ρa := X.ρo
  γo := X.γa
  γa := X.γo
  q_split u v := by rw [X.q_split, add_comm]
  m_split u v := by rw [X.m_split, add_comm]
  glue_out w hw := by
    obtain ⟨u, h1, h2⟩ := X.glue_ann w hw
    exact ⟨u, h2, h1⟩
  glue_ann w hw := by
    obtain ⟨u, h1, h2⟩ := X.glue_out w hw
    exact ⟨u, h2, h1⟩

/-- **Energy splitting**: `q_s(u, v) = (Fo.q + s Fo.m)(ρo u, ρo v) + (Fa.q + s Fa.m)(ρa u, ρa v)`. -/
theorem qt_split (u v : V) :
    F.qt s u v = (Fo.q (X.ρo u) (X.ρo v) + s * Fo.m (X.ρo u) (X.ρo v)) +
      (Fa.q (X.ρa u) (X.ρa v) + s * Fa.m (X.ρa u) (X.ρa v)) := by
  have hq := X.q_split u v
  have hm := X.m_split u v
  rw [KerClosedForm.ofClosedForm_q] at hq
  rw [KerClosedForm.ofClosedForm_m_apply] at hm
  rw [F.qt_apply, hq, hm]; ring

/-- `ρo u = 0` and `ρa u = 0` force `u = 0`. -/
theorem eq_zero_of_restr (hs : 0 < s) (u : V) (ho : X.ρo u = 0) (ha : X.ρa u = 0) : u = 0 := by
  have h := (F.toFormData s hs).eq_zero_of_a_self (u := u)
  apply h
  change F.qt s u u = 0
  rw [qt_split X, ho, ha]; simp

/-- The Dirichlet domain `ker γ`. -/
abbrev dirForm := (F.toFormData s hs).dirichletForm

/-- **The inner piece's Dirichlet domain** `W₂ = {u ∈ ker γ | ρo u = 0}` (sections vanishing
outside the inner piece; extension by zero is the inclusion). -/
def annDom : Submodule ℝ (F.toFormData s hs).V₀ :=
  LinearMap.ker ((X.ρo.comp (F.toFormData s hs).J₀ : (F.toFormData s hs).V₀ →L[ℝ] Vo) :
    (F.toFormData s hs).V₀ →ₗ[ℝ] Vo)

instance : CompleteSpace (annDom X hs) := by
  unfold annDom; infer_instance

/-- **The exterior piece's Dirichlet domain** `W₁ = {u ∈ ker γ | ρa u = 0}`. -/
abbrev outDom : Submodule ℝ (F.toFormData s hs).V₀ := annDom X.swap hs

/-- **The Dirichlet form of the inner piece** (annulus / cap pair). -/
def annPiece := (dirForm hs).piece (annDom X hs)

/-- **The Dirichlet form of the exterior piece `X°`.** -/
abbrev outPiece := annPiece X.swap hs

theorem mem_annDom {u : (F.toFormData s hs).V₀} : u ∈ annDom X hs ↔ X.ρo u = 0 := Iff.rfl

theorem γ_of_V₀ (u : (F.toFormData s hs).V₀) : F.γ u = 0 := u.2

/-- **No cross energy** between the two pieces. -/
theorem cross (u : outDom X hs) (v : annDom X hs) :
    (dirForm hs).a ((outDom X hs).subtypeL u) ((annDom X hs).subtypeL v) = 0 := by
  change F.qt s ((u : (F.toFormData s hs).V₀) : V) ((v : (F.toFormData s hs).V₀) : V) = 0
  have hu : X.ρa ((u : (F.toFormData s hs).V₀) : V) = 0 := u.2
  have hv : X.ρo ((v : (F.toFormData s hs).V₀) : V) = 0 := v.2
  rw [qt_split X, hu, hv]; simp

/-- `L²`-orthogonality of the two pieces. -/
theorem inner_ι (u : outDom X hs) (v : annDom X hs) :
    ⟪F.ι ((u : (F.toFormData s hs).V₀) : V), F.ι ((v : (F.toFormData s hs).V₀) : V)⟫_ℝ = 0 := by
  have hu : X.ρa ((u : (F.toFormData s hs).V₀) : V) = 0 := u.2
  have hv : X.ρo ((v : (F.toFormData s hs).V₀) : V) = 0 := v.2
  have hm := X.m_split ((u : (F.toFormData s hs).V₀) : V) ((v : (F.toFormData s hs).V₀) : V)
  rw [KerClosedForm.ofClosedForm_m_apply] at hm
  rw [hm, hu, hv]; simp

theorem pieceAmb_orth :
    (dirForm hs).pieceAmb (outDom X hs) ≤ ((dirForm hs).pieceAmb (annDom X hs))ᗮ := by
  have h0 : LinearMap.range (((dirForm hs).ι.comp (annDom X hs).subtypeL :
      annDom X hs →L[ℝ] H) : annDom X hs →ₗ[ℝ] H) ≤
      (LinearMap.range (((dirForm hs).ι.comp (outDom X hs).subtypeL :
        outDom X hs →L[ℝ] H) : outDom X hs →ₗ[ℝ] H))ᗮ := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨u, rfl⟩
    exact inner_ι X hs u v
  have h0' := Submodule.topologicalClosure_minimal _ h0 (Submodule.isClosed_orthogonal _)
  have h1 := (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le h0')
  exact Submodule.topologicalClosure_minimal _ h1 (Submodule.isClosed_orthogonal _)

/-- Every element of `ker γ` is the sum of a piece vanishing on the inner piece and a piece
vanishing outside (`glue_out` applied to `ρo u`). -/
theorem span_pieces (w : (F.toFormData s hs).V₀) :
    ∃ (u₁ : outDom X hs) (u₂ : annDom X hs),
      w = (outDom X hs).subtypeL u₁ + (annDom X hs).subtypeL u₂ := by
  have hw : F.γ (w : V) = 0 := w.2
  obtain ⟨u, hu1, hu2⟩ := X.glue_out (X.ρo w) (by rw [X.γo]; exact hw)
  have hγu : F.γ u = 0 := by
    have h1 := X.γo u
    rw [hu1, X.γo] at h1
    exact h1.symm.trans hw
  let u' : (F.toFormData s hs).V₀ := ⟨u, hγu⟩
  have h1 : u' ∈ outDom X hs := hu2
  have h2 : w - u' ∈ annDom X hs := by
    change X.ρo ((w : V) - u) = 0
    rw [map_sub, hu1, sub_self]
  refine ⟨⟨u', h1⟩, ⟨w - u', h2⟩, ?_⟩
  simp

/-- **The Dirichlet form of the cut surface splits** into the exterior piece and the inner piece
(given `DirichletDense`: `ι(ker γ)` is dense in `L²`). -/
def dirichletSplit (hd : DirichletDense (F.toFormData s hs)) :
    CoerciveForm.Split (F.toFormData s hs).dirichletForm (outPiece X hs) (annPiece X hs) where
  O := orthoSplitOfSub _ _ (pieceAmb_orth X hs) (fun y h₁ h₂ => by
    refine hd y fun v hv => ?_
    obtain ⟨u₁, u₂, he⟩ := span_pieces X hs ⟨v, hv⟩
    have hv' : v = ((u₁ : (F.toFormData s hs).V₀) : V) + ((u₂ : (F.toFormData s hs).V₀) : V) := by
      have := congrArg Subtype.val he
      simpa using this
    change ⟪y, F.ι v⟫_ℝ = 0
    have e1 : ⟪y, F.ι ((u₁ : (F.toFormData s hs).V₀) : V)⟫_ℝ = 0 :=
      h₁ _ ((dirForm (F := F) hs).mem_pieceAmb (outDom X hs) u₁)
    have e2 : ⟪y, F.ι ((u₂ : (F.toFormData s hs).V₀) : V)⟫_ℝ = 0 :=
      h₂ _ ((dirForm (F := F) hs).mem_pieceAmb (annDom X hs) u₂)
    rw [hv', map_add, inner_add_right, e1, e2, add_zero])
  E₁ := (outDom X hs).subtypeL
  E₂ := (annDom X hs).subtypeL
  a₁ _ _ := rfl
  a₂ _ _ := rfl
  cross := cross X hs
  ι₁ _ := rfl
  ι₂ _ := rfl
  span := span_pieces X hs

end Split

end ArithCoh.Jorgenson.Gluing.KerForm.KerClosedSplitting
