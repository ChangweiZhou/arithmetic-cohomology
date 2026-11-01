module

public import RequestProject.Jorgenson.Gluing.DirichletConcreteSplit
public import RequestProject.Jorgenson.Gluing.DirichletConcreteEigen

/-!
# Concrete Dirichlet splittings, part 3: transport of pieces and `hδ` from cut splittings (T5)

* `KerIso G G'`: an isometry of the **zero-trace parts** of two `Ker`-pieces (a bounded map
  `T` sending `ker γ` onto `ker γ'` and preserving the energy `q` and the mass `m` there).
  `KerIso.refl`: two cut surfaces whose splittings have the *same* inner piece (e.g. the flat
  annulus `annulusKerClosedForm ½ (log (ρ₂/ρ₁))`, the same for every fibre with the same cut radii)
  are related by the identity.
* `KerClosedSplitting.annPieceIso`, `outPieceIso`: a `KerIso` of the inner (resp. outside)
  pieces of two splittings induces a `CoerciveForm.Iso` of the corresponding **Dirichlet pieces
  of the cut surfaces**: the map is `W₂ ≅ ker γ_a ≅ ker γ_a' ≅ W₂'` (`ρa` restricted to
  `W₂ = {u ∈ ker γ | ρo u = 0}` is an isomorphism onto `ker γ_a`: injective by coercivity, onto
  by `glue_ann`), the unitary of `L²` pieces is `unitaryOfNorm` (mass preserved).
* `KerClosedSplitting.cutData`: the full `CutDirichletData` of a cut surface (Dirichlet form,
  its `Split` into `X°` and the inner piece, and eigenfamilies of the three resolvents — the
  pieces' by compression).
* **`hδ_of_kerSplittings`**: the Dirichlet cancellation `hδ` for four cut surfaces, from
  `KerClosedSplitting`s of their forms, `DirichletDense`, Hilbert eigenbases of their Dirichlet
  resolvents, finite heat traces, and four `KerIso`s: annulus₁ ≅ annulus₀, capPair₁ ≅ capPair₀,
  `X°₁(fib) ≅ X°₁(cap)`, `X°₀(fib) ≅ X°₀(cap)`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.KerForm

open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.SpectralInputs ArithCoh.Jorgenson.Gluing.DirichletConcrete
open ArithCoh.Archimedean.HeatZetaBridge

/-! ### Isometries of zero-trace parts -/

section KerIso

variable {V₁ B₁ V₂ B₂ : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂] [CompleteSpace B₂]

/-- **An isometry of the zero-trace parts** of two `Ker`-pieces: `T` maps `ker γ` onto
`ker γ'`, preserving the energy and the mass. (For the exterior `X°` of a fibre and of a capped
base: the identification of the two copies of `X°` — the same surface region with the same metric
and spin line.) -/
structure KerIso (G : KerClosedForm V₁ B₁) (G' : KerClosedForm V₂ B₂) where
  /-- The map. -/
  T : V₁ →L[ℝ] V₂
  γ_T : ∀ u, G.γ u = 0 → G'.γ (T u) = 0
  surj : ∀ w, G'.γ w = 0 → ∃ u, G.γ u = 0 ∧ T u = w
  q_T : ∀ u v, G.γ u = 0 → G.γ v = 0 → G'.q (T u) (T v) = G.q u v
  m_T : ∀ u v, G.γ u = 0 → G.γ v = 0 → G'.m (T u) (T v) = G.m u v

/-- The identity isometry. -/
def KerIso.refl (G : KerClosedForm V₁ B₁) : KerIso G G where
  T := ContinuousLinearMap.id ℝ V₁
  γ_T _ h := h
  surj w h := ⟨w, h, rfl⟩
  q_T _ _ _ _ := rfl
  m_T _ _ _ _ := rfl

/-- The map on zero-trace parts. -/
def KerIso.kerMap {G : KerClosedForm V₁ B₁} {G' : KerClosedForm V₂ B₂} (I : KerIso G G') :
    LinearMap.ker (G.γ : V₁ →ₗ[ℝ] B₁) →L[ℝ] LinearMap.ker (G'.γ : V₂ →ₗ[ℝ] B₂) :=
  (I.T.comp (LinearMap.ker (G.γ : V₁ →ₗ[ℝ] B₁)).subtypeL).codRestrict _ fun u => I.γ_T u u.2

theorem KerIso.kerMap_surjective {G : KerClosedForm V₁ B₁} {G' : KerClosedForm V₂ B₂}
    (I : KerIso G G') : Function.Surjective I.kerMap := by
  rintro ⟨w, hw⟩
  obtain ⟨u, hu, rfl⟩ := I.surj w hw
  exact ⟨⟨u, hu⟩, rfl⟩

end KerIso

/-! ### Transport of the Dirichlet pieces -/

namespace KerClosedSplitting

section Transport

variable {V B H Vo Va : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  {F : ClosedForm V B H} {Fo : KerClosedForm Vo B} {Fa : KerClosedForm Va B}
  (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa) {s : ℝ} (hs : 0 < s)

theorem ρo_ann (u : annDom X hs) : X.ρo ((u : (F.toFormData s hs).V₀) : V) = 0 := u.2

/-- The energy of the inner piece is the inner piece's energy of `ρa`. -/
theorem annPiece_a (u v : annDom X hs) :
    (annPiece X hs).a u v =
      Fa.q (X.ρa ((u : (F.toFormData s hs).V₀) : V)) (X.ρa ((v : (F.toFormData s hs).V₀) : V)) +
        s * Fa.m (X.ρa ((u : (F.toFormData s hs).V₀) : V))
          (X.ρa ((v : (F.toFormData s hs).V₀) : V)) := by
  change F.qt s ((u : (F.toFormData s hs).V₀) : V) ((v : (F.toFormData s hs).V₀) : V) = _
  rw [qt_split X, ρo_ann X hs u, ρo_ann X hs v]; simp

/-- The `L²` pairing of the inner piece is the inner piece's mass of `ρa`. -/
theorem annPiece_inner (u v : annDom X hs) :
    ⟪F.ι ((u : (F.toFormData s hs).V₀) : V), F.ι ((v : (F.toFormData s hs).V₀) : V)⟫_ℝ =
      Fa.m (X.ρa ((u : (F.toFormData s hs).V₀) : V)) (X.ρa ((v : (F.toFormData s hs).V₀) : V)) := by
  have hm := X.m_split ((u : (F.toFormData s hs).V₀) : V) ((v : (F.toFormData s hs).V₀) : V)
  rw [KerClosedForm.ofClosedForm_m_apply] at hm
  rw [hm, ρo_ann X hs u, ρo_ann X hs v]; simp

/-- `ρa` restricted to the inner piece, into `ker γ_a`. -/
def annRestrK : annDom X hs →L[ℝ] LinearMap.ker (Fa.γ : Va →ₗ[ℝ] B) :=
  (X.ρa.comp ((F.toFormData s hs).J₀.comp (annDom X hs).subtypeL)).codRestrict _ fun u => by
    change Fa.γ (X.ρa ((u : (F.toFormData s hs).V₀) : V)) = 0
    rw [X.γa]; exact (u : (F.toFormData s hs).V₀).2

theorem annRestrK_coe (u : annDom X hs) :
    ((annRestrK X hs u : LinearMap.ker (Fa.γ : Va →ₗ[ℝ] B)) : Va) =
      X.ρa ((u : (F.toFormData s hs).V₀) : V) := rfl

theorem annRestrK_ker : LinearMap.ker ((annRestrK X hs : annDom X hs →L[ℝ] _) : annDom X hs →ₗ[ℝ] LinearMap.ker (Fa.γ : Va →ₗ[ℝ] B)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have h0 : X.ρa ((u : (F.toFormData s hs).V₀) : V) = 0 := by
    have := congrArg Subtype.val (show annRestrK X hs u = 0 from hu)
    rw [annRestrK_coe] at this
    exact this
  have := eq_zero_of_restr X hs _ (ρo_ann X hs u) h0
  ext; exact this

theorem annRestrK_range : LinearMap.range ((annRestrK X hs : annDom X hs →L[ℝ] _) : annDom X hs →ₗ[ℝ] LinearMap.ker (Fa.γ : Va →ₗ[ℝ] B)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  rintro ⟨w, hw⟩
  obtain ⟨u, hu0, huw⟩ := X.glue_ann w hw
  have hγ : F.γ u = 0 := by
    have := X.γa u
    rw [huw] at this
    exact this.symm.trans hw
  refine ⟨⟨⟨u, hγ⟩, hu0⟩, ?_⟩
  ext; exact huw

/-- **The inner piece is isomorphic to the zero-trace part of the inner `Ker`-piece.** -/
def annEquivK : annDom X hs ≃L[ℝ] LinearMap.ker (Fa.γ : Va →ₗ[ℝ] B) :=
  ContinuousLinearEquiv.ofBijective (annRestrK X hs) (annRestrK_ker X hs) (annRestrK_range X hs)

theorem annEquivK_coe (u : annDom X hs) :
    ((annEquivK X hs u : LinearMap.ker (Fa.γ : Va →ₗ[ℝ] B)) : Va) =
      X.ρa ((u : (F.toFormData s hs).V₀) : V) := rfl

variable {V' B' H' Vo' Va' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup B'] [InnerProductSpace ℝ B'] [CompleteSpace B']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup Vo'] [InnerProductSpace ℝ Vo'] [CompleteSpace Vo']
  [NormedAddCommGroup Va'] [InnerProductSpace ℝ Va'] [CompleteSpace Va']
  {F' : ClosedForm V' B' H'} {Fo' : KerClosedForm Vo' B'} {Fa' : KerClosedForm Va' B'}
  (X' : KerClosedSplitting (KerClosedForm.ofClosedForm F') Fo' Fa')

/-- The transport map of inner pieces `W₂ → W₂'`. -/
def annTransport (I : KerIso Fa Fa') : annDom X hs →L[ℝ] annDom X' hs :=
  ((annEquivK X' hs).symm : _ →L[ℝ] annDom X' hs).comp (I.kerMap.comp (annEquivK X hs : _ →L[ℝ] _))

theorem annTransport_surjective (I : KerIso Fa Fa') :
    Function.Surjective (annTransport X hs X' I) :=
  (annEquivK X' hs).symm.surjective.comp (I.kerMap_surjective.comp (annEquivK X hs).surjective)

theorem ρa_annTransport (I : KerIso Fa Fa') (u : annDom X hs) :
    X'.ρa (((annTransport X hs X' I u : annDom X' hs) : (F'.toFormData s hs).V₀) : V') =
      I.T (X.ρa ((u : (F.toFormData s hs).V₀) : V)) := by
  rw [← annEquivK_coe]
  change (((annEquivK X' hs) ((annEquivK X' hs).symm (I.kerMap (annEquivK X hs u))) :
    LinearMap.ker (Fa'.γ : Va' →ₗ[ℝ] B')) : Va') = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem γa_ann (u : annDom X hs) : Fa.γ (X.ρa ((u : (F.toFormData s hs).V₀) : V)) = 0 :=
  (annEquivK X hs u).2

/-- **Transport of the inner Dirichlet piece** along a `KerIso` of the inner `Ker`-pieces. -/
def annPieceIso (I : KerIso Fa Fa') : CoerciveForm.Iso (annPiece X hs) (annPiece X' hs) :=
  CoerciveForm.Iso.ofDense (annPiece X hs) (annPiece X' hs) (annTransport X hs X' I)
    (annTransport_surjective X hs X' I)
    (fun u v => by
      rw [annPiece_a, annPiece_a, ρa_annTransport, ρa_annTransport,
        I.q_T _ _ (γa_ann X hs u) (γa_ann X hs v), I.m_T _ _ (γa_ann X hs u) (γa_ann X hs v)])
    (fun u => by
      have h1 := annPiece_inner X' hs (annTransport X hs X' I u) (annTransport X hs X' I u)
      have h2 := annPiece_inner X hs u u
      rw [ρa_annTransport, I.m_T _ _ (γa_ann X hs u) (γa_ann X hs u), ← h2,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
      have h3 := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
      have e1 : ‖(annPiece X' hs).ι (annTransport X hs X' I u)‖ =
          ‖F'.ι (((annTransport X hs X' I u : annDom X' hs) : (F'.toFormData s hs).V₀) : V')‖ :=
        rfl
      have e2 : ‖(annPiece X hs).ι u‖ = ‖F.ι ((u : (F.toFormData s hs).V₀) : V)‖ := rfl
      rw [e1, e2, h3])
    ((dirForm (F := F) hs).piece_denseRange _) ((dirForm (F := F') hs).piece_denseRange _)

/-- **Transport of the exterior Dirichlet piece `X°`** along a `KerIso` of the outside pieces. -/
def outPieceIso (I : KerIso Fo Fo') : CoerciveForm.Iso (outPiece X hs) (outPiece X' hs) :=
  annPieceIso X.swap hs X'.swap I

end Transport

/-! ### The cut-surface data -/

section CutData

variable {V B H Vo Va : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  {F : ClosedForm V B H} {Fo : KerClosedForm Vo B} {Fa : KerClosedForm Va B}
  (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa) {s : ℝ} (hs : 0 < s)

/-- **The Dirichlet data of a cut surface** from a splitting of its form: the Dirichlet form,
its `Split` into `X°` and the inner piece, the total eigenfamily from a Hilbert eigenbasis of
`G_D`, and the pieces' eigenfamilies by compression. -/
def cutData (hd : DirichletDense (F.toFormData s hs)) {ι : Type*} (b : HilbertBasis ι ℝ H)
    (m : ι → ℝ) (hb : ∀ j, (F.toFormData s hs).dirichletResolvent (b j) = (s + m j)⁻¹ • b j) :
    CutDirichletData s H ((dirForm (F := F) hs).pieceAmb (outDom X hs))
      ((dirForm (F := F) hs).pieceAmb (annDom X hs)) :=
  CutDirichletData.ofFormData (F.toFormData s hs) b m hb (outPiece X hs) (annPiece X hs)
    (dirichletSplit X hs hd)
    ((dirichletSplit X hs hd).eigenFamily₁ ((F.toFormData s hs).dirichletEigenFamily b m hb))
    ((dirichletSplit X hs hd).eigenFamily₁_ev _ s)
    ((dirichletSplit X hs hd).eigenFamily₂ ((F.toFormData s hs).dirichletEigenFamily b m hb))
    ((dirichletSplit X hs hd).eigenFamily₂_ev _ s)

end CutData

end KerClosedSplitting

/-! ### `hδ` from cut splittings -/

open KerClosedSplitting in
/-- **The Dirichlet cancellation `hδ` from splittings of the four cut surfaces** (target T5).

Fibres `Ff₁, Ff₀` split (`Xf₁, Xf₀`) into outside pieces `Fo₁, Fo₀` and annulus pieces
`Fa₁, Fa₀`; capped bases `Fc₁, Fc₀` split (`Xc₁, Xc₀`) into outside pieces `Go₁, Go₀` and cap
pairs `Gc₁, Gc₀`. Given `DirichletDense` and Hilbert eigenbases `G_D bⱼ = (s + mⱼ)⁻¹ bⱼ` of the
four Dirichlet resolvents with finite heat traces, and isometries of zero-trace parts
annulus₁ ≅ annulus₀, capPair₁ ≅ capPair₀, `X°₁(fib) ≅ X°₁(cap)`, `X°₀(fib) ≅ X°₀(cap)`:

  `δ_{f₁}(t) − δ_{f₀}(t) − δ_{c₁}(t) + δ_{c₀}(t) = 0` for all `t > 0`. -/
theorem hδ_of_kerSplittings {s : ℝ} (hs : 0 < s)
    {V₁ B₁ H₁ V₀ B₀ H₀ U₁ C₁ K₁ U₀ C₀ K₀ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
    [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [CompleteSpace B₀]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁] [CompleteSpace U₁]
    [NormedAddCommGroup C₁] [InnerProductSpace ℝ C₁] [CompleteSpace C₁]
    [NormedAddCommGroup K₁] [InnerProductSpace ℝ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup U₀] [InnerProductSpace ℝ U₀] [CompleteSpace U₀]
    [NormedAddCommGroup C₀] [InnerProductSpace ℝ C₀] [CompleteSpace C₀]
    [NormedAddCommGroup K₀] [InnerProductSpace ℝ K₀] [CompleteSpace K₀]
    {Vo₁ Va₁ Vo₀ Va₀ Wo₁ Wc₁ Wo₀ Wc₀ : Type*}
    [NormedAddCommGroup Vo₁] [InnerProductSpace ℝ Vo₁] [CompleteSpace Vo₁]
    [NormedAddCommGroup Va₁] [InnerProductSpace ℝ Va₁] [CompleteSpace Va₁]
    [NormedAddCommGroup Vo₀] [InnerProductSpace ℝ Vo₀] [CompleteSpace Vo₀]
    [NormedAddCommGroup Va₀] [InnerProductSpace ℝ Va₀] [CompleteSpace Va₀]
    [NormedAddCommGroup Wo₁] [InnerProductSpace ℝ Wo₁] [CompleteSpace Wo₁]
    [NormedAddCommGroup Wc₁] [InnerProductSpace ℝ Wc₁] [CompleteSpace Wc₁]
    [NormedAddCommGroup Wo₀] [InnerProductSpace ℝ Wo₀] [CompleteSpace Wo₀]
    [NormedAddCommGroup Wc₀] [InnerProductSpace ℝ Wc₀] [CompleteSpace Wc₀]
    {Ff₁ : ClosedForm V₁ B₁ H₁} {Ff₀ : ClosedForm V₀ B₀ H₀}
    {Fc₁ : ClosedForm U₁ C₁ K₁} {Fc₀ : ClosedForm U₀ C₀ K₀}
    {Fo₁ : KerClosedForm Vo₁ B₁} {Fa₁ : KerClosedForm Va₁ B₁}
    {Fo₀ : KerClosedForm Vo₀ B₀} {Fa₀ : KerClosedForm Va₀ B₀}
    {Go₁ : KerClosedForm Wo₁ C₁} {Gc₁ : KerClosedForm Wc₁ C₁}
    {Go₀ : KerClosedForm Wo₀ C₀} {Gc₀ : KerClosedForm Wc₀ C₀}
    (Xf₁ : KerClosedSplitting (KerClosedForm.ofClosedForm Ff₁) Fo₁ Fa₁)
    (Xf₀ : KerClosedSplitting (KerClosedForm.ofClosedForm Ff₀) Fo₀ Fa₀)
    (Xc₁ : KerClosedSplitting (KerClosedForm.ofClosedForm Fc₁) Go₁ Gc₁)
    (Xc₀ : KerClosedSplitting (KerClosedForm.ofClosedForm Fc₀) Go₀ Gc₀)
    (hdf₁ : DirichletDense (Ff₁.toFormData s hs)) (hdf₀ : DirichletDense (Ff₀.toFormData s hs))
    (hdc₁ : DirichletDense (Fc₁.toFormData s hs)) (hdc₀ : DirichletDense (Fc₀.toFormData s hs))
    {ιf₁ ιf₀ ιc₁ ιc₀ : Type*}
    (bf₁ : HilbertBasis ιf₁ ℝ H₁) (bf₀ : HilbertBasis ιf₀ ℝ H₀)
    (bc₁ : HilbertBasis ιc₁ ℝ K₁) (bc₀ : HilbertBasis ιc₀ ℝ K₀)
    (mf₁ : ιf₁ → ℝ) (mf₀ : ιf₀ → ℝ) (mc₁ : ιc₁ → ℝ) (mc₀ : ιc₀ → ℝ)
    (hf₁ : ∀ j, (Ff₁.toFormData s hs).dirichletResolvent (bf₁ j) = (s + mf₁ j)⁻¹ • bf₁ j)
    (hf₀ : ∀ j, (Ff₀.toFormData s hs).dirichletResolvent (bf₀ j) = (s + mf₀ j)⁻¹ • bf₀ j)
    (hc₁ : ∀ j, (Fc₁.toFormData s hs).dirichletResolvent (bc₁ j) = (s + mc₁ j)⁻¹ • bc₁ j)
    (hc₀ : ∀ j, (Fc₀.toFormData s hs).dirichletResolvent (bc₀ j) = (s + mc₀ j)⁻¹ • bc₀ j)
    (IAnn : KerIso Fa₁ Fa₀) (ICap : KerIso Gc₁ Gc₀) (IX₁ : KerIso Fo₁ Go₁)
    (IX₀ : KerIso Fo₀ Go₀)
    (hθf₁ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mf₁ j))
    (hθf₀ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mf₀ j))
    (hθc₁ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mc₁ j))
    (hθc₀ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mc₀ j)) :
    ∀ t, 0 < t → spectralTrace mf₁ t - spectralTrace mf₀ t - spectralTrace mc₁ t +
      spectralTrace mc₀ t = 0 :=
  hδ_of_dirichletSplit (cutData Xf₁ hs hdf₁ bf₁ mf₁ hf₁) (cutData Xf₀ hs hdf₀ bf₀ mf₀ hf₀)
    (cutData Xc₁ hs hdc₁ bc₁ mc₁ hc₁) (cutData Xc₀ hs hdc₀ bc₀ mc₀ hc₀)
    (annPieceIso Xf₁ hs Xf₀ IAnn) (annPieceIso Xc₁ hs Xc₀ ICap)
    (outPieceIso Xf₁ hs Xc₁ IX₁) (outPieceIso Xf₀ hs Xc₀ IX₀) hθf₁ hθf₀ hθc₁ hθc₀

end ArithCoh.Jorgenson.Gluing.KerForm
