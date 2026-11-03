import RequestProject.Infrastructure.CotangentDet

/-!
# The canonical isomorphism is induced by morphisms of presentations

General infrastructure. Let `φ : P → P'` be a morphism of presentations of the same `R`-algebra
`S`. Suppose the induced maps `I/I² → I'/I'²` and `Ω_P ⊗ S → Ω_{P'} ⊗ S` are isomorphisms (for
example, an isomorphism of polynomial rings, or a localisation-type substitution with invertible
Jacobian).

**`canonicalIso_map`**: `canonicalIso P P'` sends `gen eb fb` to `gen (φ eb) (φ fb)`. So the
presentation-independent determinant of the cotangent complex is computed by any such `φ`.

The proof compares, inside the joint presentation `J`, two complements of `P ↪ J`.
Both use the classes `ℓ'_i = [X_i − φ(X_i)]`. Mathlib's homotopy formulas (`Hom.sub`,
`Cotangent.map_sub_map`, `CotangentSpace.map_sub_map`) show that the two adapted bases differ by
unitriangular matrices.
-/

noncomputable section

open Module MvPolynomial Algebra

namespace ArithCoh.Infrastructure

/-! ### A unitriangular determinant -/

section Abstract

variable {B : Type*} [CommRing B] {N M : Type*} [AddCommGroup N] [Module B N] [AddCommGroup M]
  [Module B M] {u : N →ₗ[B] M} {m : ℕ} (s : Split u m)

/-- Shifting the first block of an adapted basis by the complement does not change the
determinant. -/
theorem Split.det_append_add {a : ℕ} (b : Basis (Fin a) B N) (c : Fin a → Fin m → B) :
    (s.basis b).det (Fin.append (fun j => u (b j) + ∑ k, c j k • s.ℓ k) s.ℓ) = 1 := by
  rw [Basis.det_apply, ← Matrix.det_reindex_self finSumFinEquiv.symm]
  have hrepr : ∀ j, (s.basis b).repr (u (b j) + ∑ k, c j k • s.ℓ k) =
      Finsupp.single (Fin.castAdd m j) 1 + ∑ k, c j k • Finsupp.single (Fin.natAdd a k) 1 := by
    intro j
    rw [map_add, map_sum, ← s.basis_castAdd b j, Basis.repr_self]
    simp only [map_smul, ← s.basis_natAdd b, Basis.repr_self]
  have : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      ((s.basis b).toMatrix (Fin.append (fun j => u (b j) + ∑ k, c j k • s.ℓ k) s.ℓ)) =
      Matrix.fromBlocks 1 0 (Matrix.of fun k j => c j k) 1 := by
    ext (i | k) (j | j)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply,
        Matrix.fromBlocks_apply₁₁, finSumFinEquiv_symm_apply_castAdd, Equiv.symm_symm,
        finSumFinEquiv_apply_left, Fin.append_left, hrepr, Finsupp.add_apply,
        Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
        Fin.castAdd_inj, smul_eq_mul, Matrix.one_apply]
      simp [Fin.ext_iff, eq_comm]
      exact (Finset.sum_eq_zero fun x _ => if_neg (by have := i.isLt; omega)).symm
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply,
        Matrix.fromBlocks_apply₁₂, Equiv.symm_symm, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.append_right, ← s.basis_natAdd b, Basis.repr_self,
        Finsupp.single_apply, Matrix.zero_apply]
      rw [if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply,
        Matrix.fromBlocks_apply₂₁, Equiv.symm_symm, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.append_left, hrepr, Finsupp.add_apply,
        Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul, Matrix.of_apply, Fin.natAdd_inj]
      rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this; omega), zero_add]
      simp [eq_comm]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply,
        Matrix.fromBlocks_apply₂₂, Equiv.symm_symm, finSumFinEquiv_apply_right,
        Fin.append_right, ← s.basis_natAdd b, Basis.repr_self, Finsupp.single_apply,
        Fin.natAdd_inj, Matrix.one_apply]
      simp [eq_comm]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

end Abstract

/-! ### The joint presentation of a morphism -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {ι ι' : Type*} [Finite ι] [Finite ι'] (P : Generators R S ι) (P' : Generators R S ι')
  (φ : P.Hom P')

/-- `I/I² → I'/I'²`. -/
abbrev mapU := Extension.Cotangent.map φ.toExtensionHom
/-- `Ω_P ⊗ S → Ω_{P'} ⊗ S`. -/
abbrev mapV := Extension.CotangentSpace.map φ.toExtensionHom

/-- The enumeration of the variables of `P`. -/
abbrev varEquiv : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι

/-- The datum of new variables of `P' ↪ J` given by `φ`: the variables of `P`, lifted by `φ`. -/
abbrev mapNewVars : NewVars P' (joint P P') (e := Sum.inr) where
  m := Nat.card ι
  idx j := Sum.inl ((varEquiv (ι := ι)).symm j)
  out j := by rintro ⟨i, h⟩; exact Sum.inr_ne_inl h
  inj a b h := (varEquiv (ι := ι)).symm.injective (Sum.inl_injective h)
  surj t ht := by
    rcases t with i | i
    · exact ⟨varEquiv (ι := ι) i, by simp⟩
    · exact absurd ⟨i, rfl⟩ ht
  lift j := φ.val ((varEquiv (ι := ι)).symm j)
  lift_val j := by rw [φ.aeval_val]; rfl

/-- The complement of `P' ↪ J` attached to `φ`. -/
abbrev C₂ := inclComplementOf P' (joint P P') (e := Sum.inr) (fun _ => rfl) Sum.inr_injective
  (mapNewVars P P' φ)

/-- The two morphisms `P → J`: the inclusion, and `φ` followed by the inclusion of `P'`. -/
abbrev homF := (inclHom P (joint P P') (e := Sum.inl) (fun _ => rfl)).toExtensionHom
abbrev homG :=
  ((inclHom P' (joint P P') (e := Sum.inr) (fun _ => rfl)).comp φ).toExtensionHom

lemma sub_basis (i : ι) :
    (homF P P').sub (homG P P' φ) (P.cotangentSpaceBasis i) =
      newCls P' (joint P P') (fun _ => rfl) (mapNewVars P P' φ) (varEquiv (ι := ι) i) := by
  rw [Generators.cotangentSpaceBasis_apply]
  erw [Extension.Hom.sub_one_tmul]
  rw [newCls]
  congr 1
  apply Subtype.ext
  simp only [Extension.Hom.subToKer_apply_coe, newRel, mapNewVars, Equiv.symm_apply_apply]
  change (inclHom P (joint P P') (e := Sum.inl) (fun _ => rfl)).toAlgHom (X i) -
    ((inclHom P' (joint P P') (e := Sum.inr) (fun _ => rfl)).comp φ).toAlgHom (X i) = _
  rw [Generators.Hom.toAlgHom_X, Generators.Hom.toAlgHom_X, Generators.Hom.comp_val]
  rfl

lemma sub_eq_sum [Fintype ι] (y : P.toExtension.CotangentSpace) :
    (homF P P').sub (homG P P' φ) y = ∑ i, P.cotangentSpaceBasis.repr y i •
      newCls P' (joint P P') (fun _ => rfl) (mapNewVars P P' φ) (varEquiv (ι := ι) i) := by
  conv_lhs => rw [← P.cotangentSpaceBasis.sum_repr y]
  rw [map_sum]
  simp only [map_smul, sub_basis]

lemma inclU_eq_add (x : P.toExtension.Cotangent) :
    inclU P (joint P P') (e := Sum.inl) (fun _ => rfl) x =
      inclU P' (joint P P') (e := Sum.inr) (fun _ => rfl) (mapU P P' φ x) +
        (homF P P').sub (homG P P' φ) (P.toExtension.cotangentComplex x) := by
  have h := LinearMap.congr_fun (Extension.Cotangent.map_sub_map (homF P P') (homG P P' φ)) x
  rw [LinearMap.sub_apply, sub_eq_iff_eq_add'] at h
  have hg : Extension.Cotangent.map (homG P P' φ) x =
      inclU P' (joint P P') (e := Sum.inr) (fun _ => rfl) (mapU P P' φ x) := by
    rw [homG, Generators.Hom.toExtensionHom_comp, Extension.Cotangent.map_comp]
    rfl
  change Extension.Cotangent.map (homF P P') x = _
  rw [h, hg]
  rfl

lemma inclV_eq_add (y : P.toExtension.CotangentSpace) :
    inclV P (joint P P') (e := Sum.inl) (fun _ => rfl) y =
      inclV P' (joint P P') (e := Sum.inr) (fun _ => rfl) (mapV P P' φ y) +
        (joint P P').toExtension.cotangentComplex ((homF P P').sub (homG P P' φ) y) := by
  have h := LinearMap.congr_fun
    (Extension.CotangentSpace.map_sub_map (homF P P') (homG P P' φ)) y
  rw [LinearMap.sub_apply, sub_eq_iff_eq_add'] at h
  have hg : Extension.CotangentSpace.map (homG P P' φ) y =
      inclV P' (joint P P') (e := Sum.inr) (fun _ => rfl) (mapV P P' φ y) := by
    rw [homG, Generators.Hom.toExtensionHom_comp, Extension.CotangentSpace.map_comp]
    rfl
  change Extension.CotangentSpace.map (homF P P') y = _
  rw [h, hg]
  rfl

end Map

lemma fin_append_cast_left {α : Type*} {a a' m : ℕ} (f : Fin a → α) (g : Fin m → α)
    (h1 : a' = a) (h : a' + m = a + m) (i : Fin (a' + m)) :
    Fin.append f g (Fin.cast h i) = Fin.append (f ∘ Fin.cast h1) g i := by
  subst h1
  rfl

/-! ### The second complement of `P ↪ J` -/

section Complement

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [Nontrivial S] {ι ι' : Type*} [Finite ι] [Finite ι'] (P : Generators R S ι)
  (P' : Generators R S ι') (φ : P.Hom P') (hv : Function.Bijective (mapV P P' φ))

/-- The coordinates of `Ω_P ⊗ S` in the enumerated basis. -/
def coordsP : P.toExtension.CotangentSpace →ₗ[S] (Fin (Nat.card ι) → S) :=
  LinearMap.pi fun j => Finsupp.lapply ((varEquiv (ι := ι)).symm j) ∘ₗ
    P.cotangentSpaceBasis.repr.toLinearMap

@[simp] lemma coordsP_apply (y : P.toExtension.CotangentSpace) (j : Fin (Nat.card ι)) :
    coordsP P y j = P.cotangentSpaceBasis.repr y ((varEquiv (ι := ι)).symm j) := rfl

/-- The retraction `Ω_J ⊗ S → Ω_{P'} ⊗ S` killing the classes `d ℓ'`. -/
abbrev retrF := (C₂ P P' φ).sF.retr (Module.finBasis S P'.toExtension.CotangentSpace)

/-- The `F`-coordinates of the second complement. -/
def π₁F : (joint P P').toExtension.CotangentSpace →ₗ[S] (Fin (Nat.card ι) → S) :=
  ((C₂ P P' φ).sF.π : (joint P P').toExtension.CotangentSpace →ₗ[S] (Fin (Nat.card ι) → S)) -
    coordsP P ∘ₗ (LinearEquiv.ofBijective _ hv).symm.toLinearMap ∘ₗ retrF P P' φ

lemma inclV_eq_sum (y : P.toExtension.CotangentSpace) :
    inclV P (joint P P') (e := Sum.inl) (fun _ => rfl) y =
      inclV P' (joint P P') (e := Sum.inr) (fun _ => rfl) (mapV P P' φ y) +
        ∑ k, coordsP P y k • (C₂ P P' φ).sF.ℓ k := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [inclV_eq_add, sub_eq_sum, map_sum]
  congr 1
  rw [← (varEquiv (ι := ι)).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, coordsP_apply, Equiv.symm_apply_apply]
  rfl

lemma π₁F_inclV (y : P.toExtension.CotangentSpace) :
    π₁F P P' φ hv (inclV P (joint P P') (e := Sum.inl) (fun _ => rfl) y) = 0 := by
  rw [inclV_eq_sum]
  simp only [π₁F, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply, map_add,
    map_sum, map_smul, (C₂ P P' φ).sF.π_u, (C₂ P P' φ).sF.π_ℓ, (C₂ P P' φ).sF.retr_u,
    (C₂ P P' φ).sF.retr_ℓ, smul_zero, Finset.sum_const_zero, add_zero, zero_add,
    LinearEquiv.coe_coe]
  rw [show (LinearEquiv.ofBijective _ hv).symm (mapV P P' φ y) = y from
    (LinearEquiv.ofBijective _ hv).symm_apply_apply y]
  have h1 : ∀ x, (C₂ P P' φ).sF.π ((C₂ P P' φ).sF.ℓ x) = Pi.single x 1 := (C₂ P P' φ).sF.π_ℓ
  have h2 : ∀ x, retrF P P' φ ((C₂ P P' φ).sF.ℓ x) = 0 := fun x => (C₂ P P' φ).sF.retr_ℓ _ x
  funext j
  simp [Finset.sum_apply, Pi.single_apply, h1, h2]

lemma π₁F_ℓ (j : Fin (Nat.card ι)) : π₁F P P' φ hv ((C₂ P P' φ).sF.ℓ j) = Pi.single j 1 := by
  simp [π₁F, (C₂ P P' φ).sF.π_ℓ, (C₂ P P' φ).sF.retr_ℓ]

lemma ker_π₁F (y : (joint P P').toExtension.CotangentSpace) (hy : π₁F P P' φ hv y = 0) :
    ∃ z, inclV P (joint P P') (e := Sum.inl) (fun _ => rfl) z = y := by
  obtain ⟨z₂, hz₂⟩ := (C₂ P P' φ).sF.decomp y
  have hr := (C₂ P P' φ).sF.retr_eq (Module.finBasis S P'.toExtension.CotangentSpace) y z₂ hz₂
  set w := (LinearEquiv.ofBijective _ hv).symm z₂
  have hπ : (C₂ P P' φ).sF.π y = coordsP P w := by
    have := hy
    simp only [π₁F, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, sub_eq_zero] at this
    rw [this, retrF, hr]
  refine ⟨w, ?_⟩
  rw [inclV_eq_sum, hz₂, hπ]
  congr 1
  rw [show mapV P P' φ w = z₂ from (LinearEquiv.ofBijective _ hv).apply_symm_apply z₂]

lemma inclU_eq_sum (x : P.toExtension.Cotangent) :
    inclU P (joint P P') (e := Sum.inl) (fun _ => rfl) x =
      inclU P' (joint P P') (e := Sum.inr) (fun _ => rfl) (mapU P P' φ x) +
        ∑ k, coordsP P (P.toExtension.cotangentComplex x) k • (C₂ P P' φ).sE.ℓ k := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [inclU_eq_add, sub_eq_sum]
  congr 1
  rw [← (varEquiv (ι := ι)).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coordsP_apply, Equiv.symm_apply_apply]
  rfl

/-- The `E`-coordinates of the second complement. -/
def π₁E : (joint P P').toExtension.Cotangent →ₗ[S] (Fin (Nat.card ι) → S) :=
  π₁F P P' φ hv ∘ₗ (joint P P').toExtension.cotangentComplex

lemma π₁E_inclU (x : P.toExtension.Cotangent) :
    π₁E P P' φ hv (inclU P (joint P P') (e := Sum.inl) (fun _ => rfl) x) = 0 := by
  simp only [π₁E, LinearMap.coe_comp, Function.comp_apply, inclV_comm, π₁F_inclV]

lemma π₁E_ℓ (j : Fin (Nat.card ι)) :
    π₁E P P' φ hv ((C₂ P P' φ).sE.ℓ j) = Pi.single j 1 := by
  simp only [π₁E, LinearMap.coe_comp, Function.comp_apply]
  rw [← (C₂ P P' φ).ℓ_eq j]
  exact π₁F_ℓ P P' φ hv j

lemma ker_π₁E (hu : Function.Bijective (mapU P P' φ)) (x : (joint P P').toExtension.Cotangent)
    (hx : π₁E P P' φ hv x = 0) :
    ∃ e, inclU P (joint P P') (e := Sum.inl) (fun _ => rfl) e = x := by
  obtain ⟨w, hw⟩ := (C₂ P P' φ).sE.decomp x
  set e₀ := (LinearEquiv.ofBijective _ hu).symm w
  have he₀ : mapU P P' φ e₀ = w := (LinearEquiv.ofBijective _ hu).apply_symm_apply w
  have hdiff : x - inclU P (joint P P') (e := Sum.inl) (fun _ => rfl) e₀ =
      ∑ k, ((C₂ P P' φ).sE.π x k - coordsP P (P.toExtension.cotangentComplex e₀) k) •
        (C₂ P P' φ).sE.ℓ k := by
    rw [inclU_eq_sum, he₀]
    conv_lhs => rw [hw]
    simp only [sub_smul, Finset.sum_sub_distrib]
    abel
  have hz : ∀ k, (C₂ P P' φ).sE.π x k - coordsP P (P.toExtension.cotangentComplex e₀) k = 0 := by
    intro k
    have := congrFun (congrArg (π₁E P P' φ hv) hdiff) k
    simp only [map_sub, hx, π₁E_inclU, sub_zero, map_sum, map_smul, π₁E_ℓ] at this
    simpa [Finset.sum_apply, Pi.single_apply] using this.symm
  refine ⟨e₀, ?_⟩
  have := hdiff
  simp only [hz, zero_smul, Finset.sum_const_zero, sub_eq_zero] at this
  exact this.symm

/-- **The second complement of `P ↪ J`**, with vectors `ℓ'_i = [X_i − φ(X_i)]`. -/
def C₁ (hu : Function.Bijective (mapU P P' φ)) :
    Complement (inclU P (joint P P') (e := Sum.inl) (fun _ => rfl))
      (inclV P (joint P P') (e := Sum.inl) (fun _ => rfl))
      (joint P P').toExtension.cotangentComplex (Nat.card ι) where
  sE :=
    { ℓ := (C₂ P P' φ).sE.ℓ
      π := π₁E P P' φ hv
      π_u := π₁E_inclU P P' φ hv
      π_ℓ := π₁E_ℓ P P' φ hv
      ker := ker_π₁E P P' φ hv hu
      inj := inclU_injective P (joint P P') (fun _ => rfl) Sum.inl_injective }
  sF :=
    { ℓ := (C₂ P P' φ).sF.ℓ
      π := π₁F P P' φ hv
      π_u := π₁F_inclV P P' φ hv
      π_ℓ := π₁F_ℓ P P' φ hv
      ker := ker_π₁F P P' φ hv
      inj := inclV_injective P (joint P P') (fun _ => rfl) Sum.inl_injective }
  ℓ_eq j := (C₂ P P' φ).ℓ_eq j
  π_d _ := rfl

end Complement

/-! ### The main theorem -/

section Main

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Nontrivial S]

/-- The image of a rank-indexed basis under a linear equivalence. -/
def mapBasis {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M ≃ₗ[S] N) (b : Basis (Fin (finrank S M)) S M) : Basis (Fin (finrank S N)) S N :=
  (b.map f).reindex (finCongr f.finrank_eq)

lemma mapBasis_apply {M N : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M ≃ₗ[S] N) (b : Basis (Fin (finrank S M)) S M) (j : Fin (finrank S N)) :
    mapBasis f b j = f (b (Fin.cast f.finrank_eq.symm j)) := by
  simp [mapBasis]

variable {ι ι' : Type*} [Finite ι] [Finite ι'] (P : Generators R S ι) (P' : Generators R S ι')
  (φ : P.Hom P') (hu : Function.Bijective (mapU P P' φ)) (hv : Function.Bijective (mapV P P' φ))

lemma top_comp_cast_F (fb : Basis (Fin (finrank S P.toExtension.CotangentSpace)) S
      P.toExtension.CotangentSpace) :
    ⇑((C₁ P P' φ hv hu).sF.top fb) ∘ finCongr ((C₂ P P' φ).sF.finrank_eq
        (mapBasis (LinearEquiv.ofBijective _ hv) fb)).symm =
      Fin.append (fun j => inclV P' (joint P P') (e := Sum.inr) (fun _ => rfl)
          (mapBasis (LinearEquiv.ofBijective _ hv) fb j) +
          ∑ k, coordsP P (fb (Fin.cast (LinearEquiv.ofBijective _ hv).finrank_eq.symm j)) k •
            (C₂ P P' φ).sF.ℓ k) (C₂ P P' φ).sF.ℓ := by
  funext i
  rw [Function.comp_apply, Split.top_apply, finCongr_apply, Fin.cast_cast,
    fin_append_cast_left _ _ (LinearEquiv.ofBijective _ hv).finrank_eq.symm]
  congr 1
  funext j
  simp only [Function.comp_apply, mapBasis_apply, LinearEquiv.ofBijective_apply]
  exact inclV_eq_sum P P' φ _

lemma top_comp_cast_E (eb : Basis (Fin (finrank S P.toExtension.Cotangent)) S
      P.toExtension.Cotangent) :
    ⇑((C₁ P P' φ hv hu).sE.top eb) ∘ finCongr ((C₂ P P' φ).sE.finrank_eq
        (mapBasis (LinearEquiv.ofBijective _ hu) eb)).symm =
      Fin.append (fun j => inclU P' (joint P P') (e := Sum.inr) (fun _ => rfl)
          (mapBasis (LinearEquiv.ofBijective _ hu) eb j) +
          ∑ k, coordsP P (P.toExtension.cotangentComplex
            (eb (Fin.cast (LinearEquiv.ofBijective _ hu).finrank_eq.symm j))) k •
            (C₂ P P' φ).sE.ℓ k) (C₂ P P' φ).sE.ℓ := by
  funext i
  rw [Function.comp_apply, Split.top_apply, finCongr_apply, Fin.cast_cast,
    fin_append_cast_left _ _ (LinearEquiv.ofBijective _ hu).finrank_eq.symm]
  congr 1
  funext j
  simp only [Function.comp_apply, mapBasis_apply, LinearEquiv.ofBijective_apply]
  exact inclU_eq_sum P P' φ _

/-- **The canonical isomorphism is induced by a morphism of presentations** whose maps on
`I/I²` and on `Ω ⊗ S` are isomorphisms. -/
theorem canonicalIso_map [Module.Free S P.toExtension.Cotangent]
    [Module.Finite S P.toExtension.Cotangent] [Module.Free S P'.toExtension.Cotangent]
    [Module.Finite S P'.toExtension.Cotangent]
    (eb : Basis (Fin (finrank S P.toExtension.Cotangent)) S P.toExtension.Cotangent)
    (fb : Basis (Fin (finrank S P.toExtension.CotangentSpace)) S P.toExtension.CotangentSpace) :
    canonicalIso P P' (gen eb fb) =
      gen (mapBasis (LinearEquiv.ofBijective _ hu) eb) (mapBasis (LinearEquiv.ofBijective _ hv) fb) := by
  set ebM := mapBasis (LinearEquiv.ofBijective _ hu) eb
  set fbM := mapBasis (LinearEquiv.ofBijective _ hv) fb
  have hF : ((C₂ P P' φ).sF.top fbM).det ((C₁ P P' φ hv hu).sF.top fb) = 1 := by
    rw [Split.top, Basis.det_reindex, top_comp_cast_F]
    exact (C₂ P P' φ).sF.det_append_add fbM _
  have hE : ((C₂ P P' φ).sE.top ebM).det ((C₁ P P' φ hv hu).sE.top eb) = 1 := by
    rw [Split.top, Basis.det_reindex, top_comp_cast_E]
    exact (C₂ P P' φ).sE.det_append_add ebM _
  have hE' : ((C₁ P P' φ hv hu).sE.top eb).det ((C₂ P P' φ).sE.top ebM) = 1 := by
    have := Basis_det_mul_det ((C₂ P P' φ).sE.top ebM) ((C₁ P P' φ hv hu).sE.top eb)
    rwa [hE, one_mul] at this
  have key : gen ((C₁ P P' φ hv hu).sE.top eb) ((C₁ P P' φ hv hu).sF.top fb) =
      gen ((C₂ P P' φ).sE.top ebM) ((C₂ P P' φ).sF.top fbM) := by
    rw [gen_change ((C₂ P P' φ).sE.top ebM) ((C₁ P P' φ hv hu).sE.top eb)
      ((C₂ P P' φ).sF.top fbM) ((C₁ P P' φ hv hu).sF.top fb), hF, hE', mul_one, one_smul]
  have h1 := inclIso_gen P (joint P P') (e := Sum.inl) (fun _ => rfl) Sum.inl_injective
    (C₁ P P' φ hv hu) eb fb
  have h2 := inclIso_gen P' (joint P P') (e := Sum.inr) (fun _ => rfl) Sum.inr_injective
    (C₂ P P' φ) ebM fbM
  rw [canonicalIso, LinearEquiv.trans_apply, h1, key, ← h2, LinearEquiv.symm_apply_apply]

end Main

end ArithCoh.Infrastructure
