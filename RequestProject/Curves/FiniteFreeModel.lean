module

public import RequestProject.Curves.PerfectModel

/-!
# Round 4C (C8, C9): finite free two-term models over `ℤ`

See the module docstring of `RequestProject.Curves.PerfectModel` for the overview.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

variable {C0 C1 : Type*} [AddCommGroup C0] [AddCommGroup C1] (δ : C0 →ₗ[ℤ] C1)

/-- A **finite free model** of the two-term complex `δ : C⁰ → C¹`: a two-term complex
`d : P⁰ → P¹` of finitely generated free abelian groups together with a quasi-isomorphism
`P → C`.  (Here `C` may be an actual Čech complex with huge terms.) -/
structure FiniteFreeModel where
  /-- Degree-zero term. -/
  P0 : Type
  /-- Degree-one term. -/
  P1 : Type
  [acg0 : AddCommGroup P0]
  [acg1 : AddCommGroup P1]
  [free0 : Module.Free ℤ P0]
  [fin0 : Module.Finite ℤ P0]
  [free1 : Module.Free ℤ P1]
  [fin1 : Module.Finite ℤ P1]
  /-- The differential. -/
  d : P0 →ₗ[ℤ] P1
  /-- The comparison chain map to `C`. -/
  toC : TwoTermHom d δ
  /-- The comparison is a quasi-isomorphism. -/
  quasiIso : IsQuasiIso toC

attribute [instance] FiniteFreeModel.acg0 FiniteFreeModel.acg1 FiniteFreeModel.free0
  FiniteFreeModel.fin0 FiniteFreeModel.free1 FiniteFreeModel.fin1

/-! ### Existence (C8) -/

section Existence

variable {δ}

/-- **(C8) Existence of a finite free two-term model.**  If `H⁰ = ker δ` is finitely generated and
torsion-free and `H¹ = coker δ` is finitely generated, then `δ` admits a finite free model
`P⁰ → P¹` with a quasi-isomorphism to `δ`.  The torsion of `coker δ` is retained:
`coker(P⁰ → P¹) ≃ coker δ`. -/
theorem exists_finiteFreeModel (h0fin : Module.Finite ℤ (LinearMap.ker δ))
    (h0tf : Module.IsTorsionFree ℤ (LinearMap.ker δ))
    (h1fin : Module.Finite ℤ (C1 ⧸ LinearMap.range δ)) : Nonempty (FiniteFreeModel δ) := by
  haveI := Module.free_of_finite_type_torsion_free' (R := ℤ) (M := LinearMap.ker δ)
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' ℤ (C1 ⧸ LinearMap.range δ)
  obtain ⟨p1, hp1⟩ := Module.projective_lifting_property (LinearMap.range δ).mkQ π
    (Submodule.mkQ_surjective _)
  have hp1' : ∀ x, (Submodule.Quotient.mk (p1 x) : C1 ⧸ LinearMap.range δ) = π x :=
    fun x => congrArg (fun k => k x) hp1
  set K := LinearMap.ker π with hK
  obtain ⟨σ, hσ⟩ := exists_lift_range δ (p1 ∘ₗ K.subtype) (fun k => by
    apply mem_range_of_mk_eq_zero
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, hp1']
    exact k.2)
  have hσ' : ∀ k, δ (σ k) = p1 k := fun k => congrArg (fun f => f k) hσ
  set e := (Module.finBasis ℤ (LinearMap.ker δ)).equivFun
  let d : ((Fin (Module.finrank ℤ (LinearMap.ker δ)) → ℤ) × K) →ₗ[ℤ] (Fin m → ℤ) :=
    K.subtype ∘ₗ LinearMap.snd ℤ _ _
  let f0 : ((Fin (Module.finrank ℤ (LinearMap.ker δ)) → ℤ) × K) →ₗ[ℤ] C0 :=
    (LinearMap.ker δ).subtype ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.fst ℤ _ _ + σ ∘ₗ LinearMap.snd ℤ _ _
  have hcomm : δ ∘ₗ f0 = p1 ∘ₗ d := by
    ext x
    · simp [f0, d]
    · simp [f0, d, hσ']
  let t : TwoTermHom d δ := { f0 := f0, f1 := p1, comm := hcomm }
  refine ⟨{ P0 := _, P1 := _, d := d, toC := t, quasiIso := ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ }⟩
  · rintro ⟨⟨a, k⟩, hak⟩ ⟨⟨a', k'⟩, hak'⟩ h
    have hk : k = 0 := Subtype.ext hak
    have hk' : k' = 0 := Subtype.ext hak'
    subst hk hk'
    have h' : ((e.symm a : LinearMap.ker δ) : C0) = e.symm a' := by
      have := congrArg Subtype.val h
      simpa [t, f0] using this
    have : a = a' := e.symm.injective (Subtype.ext h')
    subst this; rfl
  · rintro ⟨y, hy⟩
    refine ⟨⟨(e ⟨y, hy⟩, 0), by simp [d]⟩, Subtype.ext ?_⟩
    simp [t, f0]
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | _ x =>
    rw [TwoTermHom.H1map_mk, Submodule.Quotient.mk_eq_zero] at hx
    have hπx : π x = 0 := by
      rw [← hp1']; exact (Submodule.Quotient.mk_eq_zero _).2 hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨(0, ⟨x, hπx⟩), by simp [d]⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ y =>
    obtain ⟨x, hx⟩ := hπ (Submodule.Quotient.mk y)
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    rw [TwoTermHom.H1map_mk]
    change Submodule.Quotient.mk (p1 x) = _
    rw [hp1', hx]

end Existence

/-! ### Canonical comparison and model independence (C9) -/

namespace FiniteFreeModel

variable {δ} (M M' M'' : FiniteFreeModel δ)

/-- **The comparison map** between two finite free models of `δ`: a chain map `u : M → M'`
with `toC' ∘ u ≃ toC` (unique up to homotopy). -/
def comparison : TwoTermHom M.d M'.d :=
  (exists_lift_of_quasiIso M.toC M'.toC M'.quasiIso).choose

lemma comparison_spec : Nonempty (TwoTermHomotopy (M'.toC.comp (comparison M M')) M.toC) :=
  (exists_lift_of_quasiIso M.toC M'.toC M'.quasiIso).choose_spec

theorem comparison_isQuasiIso : IsQuasiIso (comparison M M') :=
  isQuasiIso_of_comp_homotopy M.quasiIso M'.quasiIso _ (comparison_spec M M').some

/-- Any chain map over `C` is homotopic to the comparison map. -/
theorem homotopic_comparison (u : TwoTermHom M.d M'.d) (H : TwoTermHomotopy (M'.toC.comp u) M.toC) :
    Nonempty (TwoTermHomotopy u (comparison M M')) :=
  homotopy_of_comp_homotopy M'.quasiIso u (comparison M M')
    (H.trans (comparison_spec M M').some.symm)

/-- **(C9)** `H⁰_cmp(M) ≃ H⁰_cmp(M')`, induced by the comparison quasi-isomorphism. -/
def cmpEquiv0 : H0cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H0cmp (M'.d.restrictScalars ℤ) :=
  compactConeEquiv0 (comparison M M') (comparison_isQuasiIso M M')

/-- **(C9)** `H¹_cmp(M) ≃ H¹_cmp(M')`, induced by the comparison quasi-isomorphism. -/
def cmpEquiv1 : H1cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H1cmp (M'.d.restrictScalars ℤ) :=
  compactConeEquiv1 (comparison M M') (comparison_isQuasiIso M M')

/-- **(C9)** `H²_cmp(M) ≃ H²_cmp(M')`, induced by the comparison quasi-isomorphism. -/
def cmpEquiv2 : H2cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H2cmp (M'.d.restrictScalars ℤ) :=
  compactConeEquiv2 (comparison M M') (comparison_isQuasiIso M M')

/-- **(C9) canonicity.** Every chain map `u : M → M'` over `C` (i.e. `toC' ∘ u ≃ toC`) induces
on `H^i_cmp` exactly the canonical equivalences. -/
theorem cmp_eq_of_over (u : TwoTermHom M.d M'.d) (H : TwoTermHomotopy (M'.toC.comp u) M.toC) :
    u.cmp0 = (cmpEquiv0 M M').toLinearMap ∧ u.cmp1 = (cmpEquiv1 M M').toLinearMap ∧
      u.cmp2 = (cmpEquiv2 M M').toLinearMap := by
  obtain ⟨H'⟩ := homotopic_comparison M M' u H
  exact ⟨TwoTermHom.cmp0_eq_of_homotopy H', TwoTermHom.cmp1_eq_of_homotopy H',
    TwoTermHom.cmp2_eq_of_homotopy H'⟩

/-- In particular a chain map `u` with `toC' ∘ u = toC` on the nose induces the canonical maps. -/
theorem cmp_eq_of_comp_eq (u : TwoTermHom M.d M'.d) (h : M'.toC.comp u = M.toC) :
    u.cmp0 = (cmpEquiv0 M M').toLinearMap ∧ u.cmp1 = (cmpEquiv1 M M').toLinearMap ∧
      u.cmp2 = (cmpEquiv2 M M').toLinearMap :=
  cmp_eq_of_over M M' u (h ▸ TwoTermHomotopy.refl _)

lemma comp_assoc' {A0 A1 B0 B1 D0 D1 E0 E1 : Type*} [AddCommGroup A0] [AddCommGroup A1]
    [AddCommGroup B0] [AddCommGroup B1] [AddCommGroup D0] [AddCommGroup D1] [AddCommGroup E0]
    [AddCommGroup E1] {dA : A0 →ₗ[ℤ] A1} {dB : B0 →ₗ[ℤ] B1} {dD : D0 →ₗ[ℤ] D1} {dE : E0 →ₗ[ℤ] E1}
    (h : TwoTermHom dD dE) (g : TwoTermHom dB dD) (f : TwoTermHom dA dB) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- **Coherence: identity.** The canonical self-equivalence of a model is the identity. -/
theorem cmpEquiv_refl :
    (cmpEquiv0 M M).toLinearMap = LinearMap.id ∧ (cmpEquiv1 M M).toLinearMap = LinearMap.id ∧
      (cmpEquiv2 M M).toLinearMap = LinearMap.id := by
  obtain ⟨h0, h1, h2⟩ := cmp_eq_of_comp_eq M M (TwoTermHom.id M.d) rfl
  exact ⟨h0 ▸ TwoTermHom.cmp0_id _, h1 ▸ TwoTermHom.cmp1_id _, h2 ▸ TwoTermHom.cmp2_id _⟩

/-- **Coherence: composition.** The canonical equivalences compose:
`(M' → M'') ∘ (M → M') = (M → M'')` on `H^i_cmp`. -/
theorem cmpEquiv_trans :
    (cmpEquiv0 M' M'').toLinearMap ∘ₗ (cmpEquiv0 M M').toLinearMap =
        (cmpEquiv0 M M'').toLinearMap ∧
      (cmpEquiv1 M' M'').toLinearMap ∘ₗ (cmpEquiv1 M M').toLinearMap =
        (cmpEquiv1 M M'').toLinearMap ∧
      (cmpEquiv2 M' M'').toLinearMap ∘ₗ (cmpEquiv2 M M').toLinearMap =
        (cmpEquiv2 M M'').toLinearMap := by
  have H : TwoTermHomotopy (M''.toC.comp ((comparison M' M'').comp (comparison M M'))) M.toC := by
    rw [← comp_assoc']
    exact ((comparison_spec M' M'').some.compRight).trans (comparison_spec M M').some
  obtain ⟨h0, h1, h2⟩ := cmp_eq_of_over M M'' _ H
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, TwoTermHom.cmp0_comp]; rfl
  · rw [← h1, TwoTermHom.cmp1_comp]; rfl
  · rw [← h2, TwoTermHom.cmp2_comp]; rfl

end FiniteFreeModel

end ArithCoh

namespace ArithCoh

variable {C0 C1 : Type*} [AddCommGroup C0] [AddCommGroup C1] {δ : C0 →ₗ[ℤ] C1}

/-- A two-term complex with **zero differential** and projective degree-one term, whose terms are
identified with `H⁰` and `H¹` of `δ`, admits a quasi-isomorphism to `δ` inducing the given
identifications. -/
theorem exists_quasiIso_of_zero_differential {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1]
    [Module.Projective ℤ P1] (d : P0 →ₗ[ℤ] P1) (hd : d = 0) (e0 : P0 ≃ₗ[ℤ] TwoTermH0 δ)
    (e1 : P1 ≃ₗ[ℤ] TwoTermH1 δ) : ∃ f : TwoTermHom d δ, IsQuasiIso f := by
  subst hd
  obtain ⟨f1, hf1⟩ := Module.projective_lifting_property (LinearMap.range δ).mkQ e1.toLinearMap
    (Submodule.mkQ_surjective _)
  have hf1' : ∀ x, (Submodule.Quotient.mk (f1 x) : C1 ⧸ LinearMap.range δ) = e1 x :=
    fun x => congrArg (fun k => k x) hf1
  refine ⟨{ f0 := (LinearMap.ker δ).subtype ∘ₗ e0.toLinearMap, f1 := f1, comm := ?_ }, ⟨?_, ?_⟩⟩
  · ext x; simp
  · constructor
    · intro x y hxy
      have : e0 x.1 = e0 y.1 := Subtype.ext (congrArg Subtype.val hxy)
      exact Subtype.ext (e0.injective this)
    · intro y
      exact ⟨⟨e0.symm y, by simp⟩, Subtype.ext (by simp)⟩
  · constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Submodule.Quotient.induction_on with | _ x =>
      rw [TwoTermHom.H1map_mk] at hx
      change Submodule.Quotient.mk (f1 x) = 0 at hx
      rw [hf1', LinearEquiv.map_eq_zero_iff] at hx
      rw [hx, Submodule.Quotient.mk_zero]
    · intro y
      refine ⟨Submodule.Quotient.mk (e1.symm y), ?_⟩
      rw [TwoTermHom.H1map_mk]
      change Submodule.Quotient.mk (f1 _) = y
      rw [hf1', LinearEquiv.apply_symm_apply]

end ArithCoh
