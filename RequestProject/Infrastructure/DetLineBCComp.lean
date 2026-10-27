import RequestProject.Infrastructure.DetLineBC

/-!
# Composing split inclusions with split inclusions over a change of rings

General infrastructure. `DetLine.lean` composes two split inclusions over the same ring
(`Complement.comp`, `iota_comp`). Here one of the two factors is over a change of rings
`B → B'` (`DetLineBC.lean`):

* `Complement.compBC`: a complement over `B`, followed by a complement over `B → B'`;
* `ComplementBC.compRight`: a complement over `B → B'`, followed by a complement over `B'`.

Both give a complement of the composite over `B → B'`. The adapted bases compose
(`Split.top_compBC`, `SplitBC.top_compRight`), so

* `iotaBC_compLeft`: `iotaBC (composite) = iotaBC ∘ iota`;
* `iotaBC_compRight`: `iotaBC (composite) = iota ∘ iotaBC`.

These are the transitivity statements used for the naturality of the cotangent determinant under
localisation and base change (`CotangentNaturality.lean`).
-/

noncomputable section

open Module

namespace ArithCoh.Infrastructure

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']

/-! ### Plain, then over the change of rings -/

section CompLeft

variable {N M M' : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B M]
  [AddCommGroup M'] [Module B' M'] [Module B M'] [IsScalarTower B B' M']
  {u₁ : N →ₗ[B] M} {m₁ : ℕ} (s₁ : Split u₁ m₁) {u₂ : M →ₗ[B] M'} {m₂ : ℕ}
  (s₂ : SplitBC B' u₂ m₂)

/-- The middle coordinates: those of `u₂ ∘ ℓ₁` in the adapted basis. -/
def midCoords {a : ℕ} (b : Basis (Fin a) B N) : M' →ₗ[B'] (Fin m₁ → B') :=
  LinearMap.pi fun k => (s₂.basis (s₁.basis b)).coord (Fin.castAdd m₂ (Fin.natAdd a k))

lemma midCoords_u₂ {a : ℕ} (b : Basis (Fin a) B N) (z : M) :
    midCoords s₁ s₂ b (u₂ z) = fun k => algebraMap B B' (s₁.π z k) := by
  funext k
  simp only [midCoords, LinearMap.pi_apply, Basis.coord_apply]
  rw [SplitBC.repr_u_castAdd, Split.repr_natAdd]

lemma midCoords_ℓ₂ {a : ℕ} (b : Basis (Fin a) B N) (j : Fin m₂) :
    midCoords s₁ s₂ b (s₂.ℓ j) = 0 := by
  funext k
  simp only [midCoords, LinearMap.pi_apply, Basis.coord_apply, Pi.zero_apply]
  rw [← SplitBC.basis_natAdd s₂ (s₁.basis b) j, Basis.repr_self, Finsupp.single_apply, if_neg]
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- **Composite splitting**, plain then over `B → B'`. -/
def Split.compBC {a : ℕ} (b : Basis (Fin a) B N) : SplitBC B' (u₂ ∘ₗ u₁) (m₁ + m₂) where
  ℓ := Fin.append (u₂ ∘ s₁.ℓ) s₂.ℓ
  π := appendₗ (midCoords s₁ s₂ b) s₂.π
  π_u x := by
    simp only [appendₗ_apply, LinearMap.coe_comp, Function.comp_apply, midCoords_u₂, s₁.π_u,
      s₂.π_u, Pi.zero_apply, map_zero]
    exact fin_append_zero
  π_ℓ j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [appendₗ_apply, Fin.append_left, Function.comp_apply, midCoords_u₂, s₁.π_ℓ,
        s₂.π_u]
      rw [show (fun k' => algebraMap B B' ((Pi.single k (1 : B) : Fin m₁ → B) k')) =
        (Pi.single k 1 : Fin m₁ → B') from by
          funext k'; by_cases h : k' = k
          · subst h; simp
          · simp [Pi.single_apply, h]]
      exact fin_append_single_left k
    · simp only [appendₗ_apply, Fin.append_right, midCoords_ℓ₂, s₂.π_ℓ]
      exact fin_append_single_right k
  ker x hx := by
    obtain ⟨h1, h2⟩ := fin_append_eq_zero hx
    set bb := s₂.basis (s₁.basis b)
    rw [← bb.sum_repr x, Fin.sum_univ_add, Fin.sum_univ_add]
    have hn : ∀ k, bb.repr x (Fin.natAdd (a + m₁) k) = 0 := fun k => by
      rw [SplitBC.repr_natAdd, h2]; rfl
    have hm : ∀ k, bb.repr x (Fin.castAdd m₂ (Fin.natAdd a k)) = 0 := fun k => by
      have := congrFun h1 k
      simpa [midCoords, Basis.coord_apply] using this
    simp only [hn, hm, zero_smul, Finset.sum_const_zero, add_zero]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b i, ?_⟩)
    simp only [bb, SplitBC.basis_castAdd, Split.basis_castAdd, LinearMap.coe_comp,
      Function.comp_apply]
  indep b' := by
    have h := (s₂.indep (s₁.basis b')).comp (Fin.castAdd m₁) (Fin.castAdd_injective _ _)
    convert h using 1
    funext i
    simp [Split.basis_castAdd]

lemma Split.compBC_ℓ {a : ℕ} (b : Basis (Fin a) B N) :
    (s₁.compBC s₂ b).ℓ = Fin.append (u₂ ∘ s₁.ℓ) s₂.ℓ := rfl

end CompLeft

/-! ### Over the change of rings, then plain over `B'` -/

section CompRight

variable {N M M' : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B' M]
  [Module B M] [IsScalarTower B B' M] [AddCommGroup M'] [Module B' M'] [Module B M']
  [IsScalarTower B B' M']
  {u₁ : N →ₗ[B] M} {m₁ : ℕ} (s₁ : SplitBC B' u₁ m₁) {u₂ : M →ₗ[B'] M'} {m₂ : ℕ}
  (s₂ : Split u₂ m₂)

/-- **Composite splitting**, over `B → B'` then plain over `B'`. -/
def SplitBC.compRight {a : ℕ} (b : Basis (Fin a) B N) :
    SplitBC B' ((u₂.restrictScalars B) ∘ₗ u₁) (m₁ + m₂) where
  ℓ := Fin.append (u₂ ∘ s₁.ℓ) s₂.ℓ
  π := appendₗ (s₁.π ∘ₗ s₂.retr (s₁.basis b)) s₂.π
  π_u x := by
    simp only [appendₗ_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_restrictScalars, s₂.retr_u, s₁.π_u, s₂.π_u]
    exact fin_append_zero
  π_ℓ j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [appendₗ_apply, LinearMap.coe_comp, Function.comp_apply, Fin.append_left,
        s₂.retr_u, s₁.π_ℓ, s₂.π_u]
      exact fin_append_single_left k
    · simp only [appendₗ_apply, LinearMap.coe_comp, Function.comp_apply, Fin.append_right,
        s₂.retr_ℓ, map_zero, s₂.π_ℓ]
      exact fin_append_single_right k
  ker x hx := by
    obtain ⟨h1, h2⟩ := fin_append_eq_zero hx
    obtain ⟨y, rfl⟩ := s₂.ker x h2
    simp only [LinearMap.coe_comp, Function.comp_apply, s₂.retr_u] at h1
    have hy := s₁.ker y h1
    have : Submodule.map u₂ (Submodule.span B' (Set.range u₁)) ≤
        Submodule.span B' (Set.range ((u₂.restrictScalars B) ∘ₗ u₁)) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨z, rfl⟩
      exact Submodule.subset_span ⟨z, rfl⟩
    exact this ⟨y, hy, rfl⟩
  indep b' := by
    have h := (s₁.indep b').map' u₂ (LinearMap.ker_eq_bot.mpr s₂.inj)
    exact h

end CompRight

/-! ### Complements -/

variable {E F : Type*} [AddCommGroup E] [Module B E] [AddCommGroup F] [Module B F]

section ComplementLeft

variable {E' F' : Type*} [AddCommGroup E'] [Module B E'] [AddCommGroup F'] [Module B F']
variable {E'' F'' : Type*} [AddCommGroup E''] [Module B' E''] [AddCommGroup F''] [Module B' F'']
  [Module B E''] [IsScalarTower B B' E''] [Module B F''] [IsScalarTower B B' F'']
  {u₁ : E →ₗ[B] E'} {v₁ : F →ₗ[B] F'} {d₁ : E' →ₗ[B] F'} {m₁ : ℕ}
  {u₂ : E' →ₗ[B] E''} {v₂ : F' →ₗ[B] F''} {d₂ : E'' →ₗ[B'] F''} {m₂ : ℕ}

/-- **Composite complement**, plain then over `B → B'`. -/
def Complement.compBC (C₁ : Complement u₁ v₁ d₁ m₁) (C₂ : ComplementBC u₂ v₂ d₂ m₂)
    (hcomm : ∀ x, d₂ (u₂ x) = v₂ (d₁ x)) {a a' : ℕ} (bE : Basis (Fin a) B E)
    (bF : Basis (Fin a') B F) : ComplementBC (u₂ ∘ₗ u₁) (v₂ ∘ₗ v₁) d₂ (m₁ + m₂) where
  sE := C₁.sE.compBC C₂.sE bE
  sF := C₁.sF.compBC C₂.sF bF
  ℓ_eq j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Split.compBC_ℓ, Fin.append_left, Function.comp_apply, C₁.ℓ_eq, hcomm]
    · simp only [Split.compBC_ℓ, Fin.append_right, C₂.ℓ_eq]
  π_d x := by
    simp only [Split.compBC, appendₗ_apply, C₂.π_d]
    congr 1
    -- `midCoords_F ∘ d₂ = midCoords_E` on the adapted basis of `E''`
    have key : midCoords C₁.sF C₂.sF bF ∘ₗ d₂ = midCoords C₁.sE C₂.sE bE := by
      refine (C₂.sE.basis (C₁.sE.basis bE)).ext fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun k => ?_) i
        · rw [LinearMap.comp_apply, SplitBC.basis_castAdd, Split.basis_castAdd, hcomm,
            midCoords_u₂, midCoords_u₂]
          have h0 : C₁.sF.π (d₁ (u₁ (bE i))) = 0 := by rw [C₁.π_d, C₁.sE.π_u]
          obtain ⟨y, hy⟩ := C₁.sF.ker _ h0
          rw [← hy, C₁.sF.π_u, C₁.sE.π_u]
        · rw [LinearMap.comp_apply, SplitBC.basis_castAdd, Split.basis_natAdd, hcomm,
            ← C₁.ℓ_eq, midCoords_u₂, midCoords_u₂, C₁.sF.π_ℓ, C₁.sE.π_ℓ]
      · rw [LinearMap.comp_apply, SplitBC.basis_natAdd, ← C₂.ℓ_eq, midCoords_ℓ₂, midCoords_ℓ₂]
    exact LinearMap.congr_fun key x

end ComplementLeft

section ComplementRight

variable {E' F' : Type*} [AddCommGroup E'] [Module B' E'] [Module B E'] [IsScalarTower B B' E']
  [AddCommGroup F'] [Module B' F'] [Module B F'] [IsScalarTower B B' F']
variable {E'' F'' : Type*} [AddCommGroup E''] [Module B' E''] [AddCommGroup F''] [Module B' F'']
  [Module B E''] [IsScalarTower B B' E''] [Module B F''] [IsScalarTower B B' F'']
  {u₁ : E →ₗ[B] E'} {v₁ : F →ₗ[B] F'} {d₁ : E' →ₗ[B'] F'} {m₁ : ℕ}
  {u₂ : E' →ₗ[B'] E''} {v₂ : F' →ₗ[B'] F''} {d₂ : E'' →ₗ[B'] F''} {m₂ : ℕ}

/-- **Composite complement**, over `B → B'` then plain over `B'`. -/
def ComplementBC.compRight (C₁ : ComplementBC u₁ v₁ d₁ m₁) (C₂ : Complement u₂ v₂ d₂ m₂)
    (hcomm : ∀ x, d₂ (u₂ x) = v₂ (d₁ x)) {a a' : ℕ} (bE : Basis (Fin a) B E)
    (bF : Basis (Fin a') B F) :
    ComplementBC ((u₂.restrictScalars B) ∘ₗ u₁) ((v₂.restrictScalars B) ∘ₗ v₁) d₂ (m₁ + m₂) where
  sE := C₁.sE.compRight C₂.sE bE
  sF := C₁.sF.compRight C₂.sF bF
  ℓ_eq j := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [SplitBC.compRight, Fin.append_left, Function.comp_apply, C₁.ℓ_eq, hcomm]
    · simp only [SplitBC.compRight, Fin.append_right, C₂.ℓ_eq]
  π_d x := by
    simp only [SplitBC.compRight, appendₗ_apply, LinearMap.coe_comp, Function.comp_apply,
      C₂.π_d]
    congr 1
    obtain ⟨y, hy⟩ := C₂.sE.decomp x
    have hE : C₂.sE.retr (C₁.sE.basis bE) x = y := C₂.sE.retr_eq _ x y hy
    have hdx : d₂ x = v₂ (d₁ y) + ∑ k, C₂.sF.π (d₂ x) k • C₂.sF.ℓ k := by
      conv_lhs => rw [hy]
      simp only [map_add, map_sum, map_smul, hcomm, C₂.π_d, C₂.ℓ_eq]
    rw [hE, C₂.sF.retr_eq _ _ _ hdx, C₁.π_d]

end ComplementRight

/-! ### Adapted bases and transitivity -/

variable [Nontrivial B] [Nontrivial B']

section TopLeft

variable {N M M' : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B M]
  [AddCommGroup M'] [Module B' M'] [Module B M'] [IsScalarTower B B' M']
  {u₁ : N →ₗ[B] M} {m₁ : ℕ} (s₁ : Split u₁ m₁) {u₂ : M →ₗ[B] M'} {m₂ : ℕ}
  (s₂ : SplitBC B' u₂ m₂)

lemma Split.top_compBC {a : ℕ} (b' : Basis (Fin a) B N) (b : Basis (Fin (finrank B N)) B N) :
    (s₁.compBC s₂ b').top b = s₂.top (s₁.top b) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [SplitBC.top_apply, SplitBC.top_apply]
  have hfun : (⇑u₂ ∘ ⇑(s₁.top b)) =
      Fin.append (⇑u₂ ∘ ⇑u₁ ∘ ⇑b) (⇑u₂ ∘ s₁.ℓ) ∘ Fin.cast (s₁.finrank_eq b) := by
    funext j
    simp only [Function.comp_apply, Split.top_apply]
    rw [← Function.comp_apply (f := ⇑u₂), comp_fin_append]
  rw [hfun, fin_append_append_cast _ _ _ _ _ ((s₁.compBC s₂ b').finrank_eq b)]
  rfl

end TopLeft

section TopRight

variable {N M M' : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M] [Module B' M]
  [Module B M] [IsScalarTower B B' M] [AddCommGroup M'] [Module B' M'] [Module B M']
  [IsScalarTower B B' M']
  {u₁ : N →ₗ[B] M} {m₁ : ℕ} (s₁ : SplitBC B' u₁ m₁) {u₂ : M →ₗ[B'] M'} {m₂ : ℕ}
  (s₂ : Split u₂ m₂)

lemma SplitBC.top_compRight {a : ℕ} (b' : Basis (Fin a) B N)
    (b : Basis (Fin (finrank B N)) B N) :
    (s₁.compRight s₂ b').top b = s₂.top (s₁.top b) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  rw [SplitBC.top_apply, Split.top_apply]
  have hfun : (⇑u₂ ∘ ⇑(s₁.top b)) =
      Fin.append (⇑u₂ ∘ ⇑u₁ ∘ ⇑b) (⇑u₂ ∘ s₁.ℓ) ∘ Fin.cast (s₁.finrank_eq b) := by
    funext j
    simp only [Function.comp_apply, SplitBC.top_apply]
    rw [← Function.comp_apply (f := ⇑u₂), comp_fin_append]
  rw [hfun, fin_append_append_cast _ _ _ _ _ ((s₁.compRight s₂ b').finrank_eq b)]
  rfl

end TopRight

section Iota

variable {E' F' : Type*} [AddCommGroup E'] [Module B E'] [AddCommGroup F'] [Module B F']
variable {E'' F'' : Type*} [AddCommGroup E''] [Module B' E''] [AddCommGroup F''] [Module B' F'']
  [Module B E''] [IsScalarTower B B' E''] [Module B F''] [IsScalarTower B B' F'']
  {u₁ : E →ₗ[B] E'} {v₁ : F →ₗ[B] F'} {d₁ : E' →ₗ[B] F'}
  {u₂ : E' →ₗ[B] E''} {v₂ : F' →ₗ[B] F''} {d₂ : E'' →ₗ[B'] F''}
  [Module.Free B E] [Module.Finite B E] [Module.Free B F] [Module.Finite B F]
  [Module.Free B E'] [Module.Finite B E'] [Module.Free B F'] [Module.Finite B F']

/-- **Transitivity, plain then over `B → B'`.** -/
theorem iotaBC_compLeft (h₁ : HasComplement u₁ v₁ d₁) (h₂ : HasComplementBC u₂ v₂ d₂)
    (hcomm : ∀ x, d₂ (u₂ x) = v₂ (d₁ x)) (h₁₂ : HasComplementBC (u₂ ∘ₗ u₁) (v₂ ∘ₗ v₁) d₂)
    (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    iotaBC h₁₂ (gen eb fb) = iotaBC h₂ (iota h₁ (gen eb fb)) := by
  obtain ⟨m₁, ⟨C₁⟩⟩ := id h₁
  obtain ⟨m₂, ⟨C₂⟩⟩ := id h₂
  rw [iota_gen h₁ C₁, iotaBC_gen h₂ C₂, iotaBC_gen h₁₂ (C₁.compBC C₂ hcomm eb fb)]
  simp only [Complement.compBC]
  rw [Split.top_compBC, Split.top_compBC]

end Iota

section IotaRight

variable {E' F' : Type*} [AddCommGroup E'] [Module B' E'] [Module B E'] [IsScalarTower B B' E']
  [AddCommGroup F'] [Module B' F'] [Module B F'] [IsScalarTower B B' F']
variable {E'' F'' : Type*} [AddCommGroup E''] [Module B' E''] [AddCommGroup F''] [Module B' F'']
  [Module B E''] [IsScalarTower B B' E''] [Module B F''] [IsScalarTower B B' F'']
  {u₁ : E →ₗ[B] E'} {v₁ : F →ₗ[B] F'} {d₁ : E' →ₗ[B'] F'}
  {u₂ : E' →ₗ[B'] E''} {v₂ : F' →ₗ[B'] F''} {d₂ : E'' →ₗ[B'] F''}
  [Module.Free B E] [Module.Finite B E] [Module.Free B F] [Module.Finite B F]
  [Module.Free B' E'] [Module.Finite B' E'] [Module.Free B' F'] [Module.Finite B' F']

/-- **Transitivity, over `B → B'` then plain over `B'`.** -/
theorem iotaBC_compRight (h₁ : HasComplementBC u₁ v₁ d₁) (h₂ : HasComplement u₂ v₂ d₂)
    (hcomm : ∀ x, d₂ (u₂ x) = v₂ (d₁ x))
    (h₁₂ : HasComplementBC ((u₂.restrictScalars B) ∘ₗ u₁) ((v₂.restrictScalars B) ∘ₗ v₁) d₂)
    (eb : Basis (Fin (finrank B E)) B E) (fb : Basis (Fin (finrank B F)) B F) :
    iotaBC h₁₂ (gen eb fb) = iota h₂ (iotaBC h₁ (gen eb fb)) := by
  obtain ⟨m₁, ⟨C₁⟩⟩ := id h₁
  obtain ⟨m₂, ⟨C₂⟩⟩ := id h₂
  rw [iotaBC_gen h₁ C₁, iota_gen h₂ C₂, iotaBC_gen h₁₂ (C₁.compRight C₂ hcomm eb fb)]
  simp only [ComplementBC.compRight]
  rw [SplitBC.top_compRight, SplitBC.top_compRight]

end IotaRight

end ArithCoh.Infrastructure
