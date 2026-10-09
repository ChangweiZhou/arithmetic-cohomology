module

public import RequestProject.Mumford.CechTensorTotal
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Actual tensor totals commute with extension from natural to integer cochain degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ComplexShape

namespace ArithCoh.Mumford.NatZTensorComparison

universe u
variable {R : Type u} [CommRing R]

abbrev NatComplex := CochainComplex (ModuleCat.{u} R) ℕ
abbrev ZComplex := CochainComplex (ModuleCat.{u} R) ℤ
abbrev natTotal (C D : NatComplex (R := R)) := HomologicalComplex.tensorObj C D
abbrev zTotal (C D : NatComplex (R := R)) :=
  HomologicalComplex.tensorObj (C.extend embeddingUpNat) (D.extend embeddingUpNat)

/-- Transport each genuine nonnegative tensor summand through the extension units. -/
def componentForward (C D : NatComplex (R := R)) (n : ℕ) :
    (natTotal C D).X n ⟶ (zTotal C D).X (n : ℤ) :=
  HomologicalComplex.mapBifunctorDesc fun p q h =>
    ((C.extendXIso embeddingUpNat (i := p) rfl).inv ⊗ₘ
      (D.extendXIso embeddingUpNat (i := q) rfl).inv) ≫
    HomologicalComplex.ιTensorObj _ _ (p : ℤ) (q : ℤ) (n : ℤ)
      (by change (p : ℤ) + (q : ℤ) = n; exact_mod_cast h)

@[reassoc (attr := simp)] theorem summand_componentForward
    (C D : NatComplex (R := R)) (p q n : ℕ) (h : p + q = n) :
    CechTensorTotal.summand C D p q n h ≫ componentForward C D n =
      ((C.extendXIso embeddingUpNat (i := p) rfl).inv ⊗ₘ
        (D.extendXIso embeddingUpNat (i := q) rfl).inv) ≫
      HomologicalComplex.ιTensorObj _ _ (p : ℤ) (q : ℤ) (n : ℤ)
        (by change (p : ℤ) + (q : ℤ) = n; exact_mod_cast h) := by
  apply HomologicalComplex.ι_mapBifunctorDesc

/-- The actual inverse sends every summand with a negative factor to zero. -/
def componentBackward (C D : NatComplex (R := R)) (n : ℕ) :
    (zTotal C D).X (n : ℤ) ⟶ (natTotal C D).X n :=
  HomologicalComplex.mapBifunctorDesc fun p q h =>
    if hp : 0 ≤ p then if hq : 0 ≤ q then
      ((C.extendXIso embeddingUpNat (i := p.toNat) (Int.toNat_of_nonneg hp)).hom ⊗ₘ
        (D.extendXIso embeddingUpNat (i := q.toNat) (Int.toNat_of_nonneg hq)).hom) ≫
      CechTensorTotal.summand C D p.toNat q.toNat n
        (by change p + q = (n : ℤ) at h; omega)
    else 0 else 0

@[reassoc (attr := simp)] theorem summand_componentBackward
    (C D : NatComplex (R := R)) (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (C.extend embeddingUpNat) (D.extend embeddingUpNat)
      (p : ℤ) (q : ℤ) (n : ℤ) (by change (p : ℤ) + (q : ℤ) = n; exact_mod_cast h) ≫
      componentBackward C D n =
    ((C.extendXIso embeddingUpNat (i := p) rfl).hom ⊗ₘ
      (D.extendXIso embeddingUpNat (i := q) rfl).hom) ≫
      CechTensorTotal.summand C D p q n h := by
  simp only [componentBackward, HomologicalComplex.ι_mapBifunctorDesc,
    Int.natCast_nonneg, dite_true, Int.toNat_natCast]

lemma tensorFactor_isZero_left (C D : NatComplex (R := R)) (p q : ℤ) (hp : p < 0) :
    IsZero ((C.extend embeddingUpNat).X p ⊗ (D.extend embeddingUpNat).X q) :=
  ((curriedTensor (ModuleCat R)).flip.obj ((D.extend embeddingUpNat).X q)).map_isZero
    (C.isZero_extend_X embeddingUpNat p (by intro i; change (i : ℤ) ≠ p; omega))

lemma tensorFactor_isZero_right (C D : NatComplex (R := R)) (p q : ℤ) (hq : q < 0) :
    IsZero ((C.extend embeddingUpNat).X p ⊗ (D.extend embeddingUpNat).X q) :=
  ((curriedTensor (ModuleCat R)).obj ((C.extend embeddingUpNat).X p)).map_isZero
    (D.isZero_extend_X embeddingUpNat q (by intro i; change (i : ℤ) ≠ q; omega))

lemma componentForward_backward (C D : NatComplex (R := R)) (n : ℕ) :
    componentForward C D n ≫ componentBackward C D n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [summand_componentForward_assoc C D p q n h, summand_componentBackward C D p q n h]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp, Category.comp_id]

lemma componentBackward_forward (C D : NatComplex (R := R)) (n : ℕ) :
    componentBackward C D n ≫ componentForward C D n = 𝟙 _ := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  by_cases hp : 0 ≤ p
  · by_cases hq : 0 ≤ q
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp
      obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hq
      have hn : p + q = n := by change (p : ℤ) + (q : ℤ) = n at h; exact_mod_cast h
      rw [summand_componentBackward_assoc C D p q n hn, summand_componentForward C D p q n hn]
      simp only [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
        id_tensorHom_id, Category.comp_id]
      rfl
    · exact (tensorFactor_isZero_right C D p q (by omega)).eq_of_src _ _
  · exact (tensorFactor_isZero_left C D p q (by omega)).eq_of_src _ _

/-- Component isomorphism of the genuine coproduct totals. -/
def componentIso (C D : NatComplex (R := R)) (n : ℕ) :
    (natTotal C D).X n ≅ (zTotal C D).X (n : ℤ) where
  hom := componentForward C D n
  inv := componentBackward C D n
  hom_inv_id := componentForward_backward C D n
  inv_hom_id := componentBackward_forward C D n

lemma zTotal_isZero_negative (C D : NatComplex (R := R)) (n : ℤ) (hn : n < 0) :
    IsZero ((zTotal C D).X n) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n at h
  by_cases hp : p < 0
  · exact (tensorFactor_isZero_left C D p q hp).eq_of_src _ _
  · exact (tensorFactor_isZero_right C D p q (by omega)).eq_of_src _ _

@[simp] lemma integerSign_natCast (p : ℕ) :
    (ComplexShape.up ℤ).ε (p : ℤ) = (-1 : ℤˣ) ^ p := by
  apply Units.ext
  exact Int.coe_negOnePow_natCast p

/-- The integer total has exactly the original signed differential on nonnegative summands. -/
@[reassoc] theorem zSummand_differential
    (C D : NatComplex (R := R)) (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (C.extend embeddingUpNat) (D.extend embeddingUpNat)
      (p : ℤ) (q : ℤ) (n : ℤ) (by change (p : ℤ) + (q : ℤ) = n; exact_mod_cast h) ≫
      (zTotal C D).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
    ((C.extend embeddingUpNat).d (p : ℤ) ((p + 1 : ℕ) : ℤ) ▷
      (D.extend embeddingUpNat).X (q : ℤ)) ≫
      HomologicalComplex.ιTensorObj _ _ ((p + 1 : ℕ) : ℤ) (q : ℤ) ((n + 1 : ℕ) : ℤ)
        (by change ((p + 1 : ℕ) : ℤ) + (q : ℤ) = ((n + 1 : ℕ) : ℤ); omega) +
    ((-1 : ℤˣ) ^ p) •
      (((C.extend embeddingUpNat).X (p : ℤ) ◁
        (D.extend embeddingUpNat).d (q : ℤ) ((q + 1 : ℕ) : ℤ)) ≫
        HomologicalComplex.ιTensorObj _ _ (p : ℤ) ((q + 1 : ℕ) : ℤ) ((n + 1 : ℕ) : ℤ)
          (by change (p : ℤ) + ((q + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ); omega)) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
      (show (p : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) by omega) (q : ℤ) ((n + 1 : ℕ) : ℤ)
      (by change ((p + 1 : ℕ) : ℤ) + (q : ℤ) = ((n + 1 : ℕ) : ℤ); omega),
    HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ (p : ℤ)
      (show (q : ℤ) + 1 = ((q + 1 : ℕ) : ℤ) by omega) ((n + 1 : ℕ) : ℤ)
      (by change (p : ℤ) + ((q + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ); omega)]
  change (1 : ℤˣ) • _ + (ComplexShape.up ℤ).ε (p : ℤ) • _ = _
  rw [one_smul, integerSign_natCast]
  rfl

@[reassoc] lemma transportHorizontal (C D : NatComplex (R := R)) (p q : ℕ) :
    ((C.extendXIso embeddingUpNat (i := p) rfl).inv ⊗ₘ
      (D.extendXIso embeddingUpNat (i := q) rfl).inv) ≫
      ((C.extend embeddingUpNat).d (p : ℤ) ((p + 1 : ℕ) : ℤ) ▷
        (D.extend embeddingUpNat).X (q : ℤ)) =
    (C.d p (p + 1) ▷ D.X q) ≫
      ((C.extendXIso embeddingUpNat (i := p + 1) rfl).inv ⊗ₘ
        (D.extendXIso embeddingUpNat (i := q) rfl).inv) := by
  rw [C.extend_d_eq embeddingUpNat (i := p) (j := p + 1)
    (i' := (p : ℤ)) (j' := ((p + 1 : ℕ) : ℤ)) rfl rfl]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc,
    Category.id_comp]
  rfl

@[reassoc] lemma transportVertical (C D : NatComplex (R := R)) (p q : ℕ) :
    ((C.extendXIso embeddingUpNat (i := p) rfl).inv ⊗ₘ
      (D.extendXIso embeddingUpNat (i := q) rfl).inv) ≫
      ((C.extend embeddingUpNat).X (p : ℤ) ◁
        (D.extend embeddingUpNat).d (q : ℤ) ((q + 1 : ℕ) : ℤ)) =
    (C.X p ◁ D.d q (q + 1)) ≫
      ((C.extendXIso embeddingUpNat (i := p) rfl).inv ⊗ₘ
        (D.extendXIso embeddingUpNat (i := q + 1) rfl).inv) := by
  rw [D.extend_d_eq embeddingUpNat (i := q) (j := q + 1)
    (i' := (q : ℤ)) (j' := ((q + 1 : ℕ) : ℤ)) rfl rfl]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc,
    Category.id_comp]
  rfl

lemma componentForward_comm (C D : NatComplex (R := R)) (n : ℕ) :
    componentForward C D n ≫ (zTotal C D).d (n : ℤ) ((n + 1 : ℕ) : ℤ) =
      (natTotal C D).d n (n + 1) ≫ componentForward C D (n + 1) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [summand_componentForward_assoc C D p q n h, zSummand_differential C D p q n h,
    CechTensorTotal.summand_differential_assoc C D p q n h]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc, summand_componentForward,
    transportHorizontal_assoc, transportVertical_assoc]

/-- The actual natural-degree tensor total is the restriction of the integer tensor total. -/
def restrictionIso (C D : NatComplex (R := R)) :
    natTotal C D ≅ (zTotal C D).restriction embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (fun n => componentIso C D n) (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    exact componentForward_comm C D i)

lemma restrictionInverse_hasLift (C D : NatComplex (R := R)) :
    embeddingUpNat.HasLift (restrictionIso C D).inv := by
  intro j hj i hij
  apply (zTotal_isZero_negative C D i ?_).eq_of_src
  have hi := hj.notMem hij
  by_contra hn
  exact hi i.toNat (Int.toNat_of_nonneg (by omega))

/-- Extend the inverse actual tensor-total comparison through the genuine embedding. -/
def integerToExtended (C D : NatComplex (R := R)) :
    zTotal C D ⟶ (natTotal C D).extend embeddingUpNat :=
  embeddingUpNat.liftExtend (restrictionIso C D).inv (restrictionInverse_hasLift C D)

instance integerToExtended_isIso (C D : NatComplex (R := R)) :
    IsIso (integerToExtended C D) := by
  have : ∀ i : ℤ, IsIso ((integerToExtended C D).f i) := by
    intro i
    by_cases hi : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have : IsIso ((restrictionIso C D).inv.f n) := (componentIso C D n).isIso_inv
      exact (embeddingUpNat.isIso_liftExtend_f_iff (restrictionIso C D).inv
        (restrictionInverse_hasLift C D) (i := n) rfl).2 inferInstance
    · exact isIso_of_source_target_iso_zero _
        (zTotal_isZero_negative C D i (by omega)).isoZero
        ((natTotal C D).isZero_extend_X embeddingUpNat i
          (by intro n; change (n : ℤ) ≠ i; omega)).isoZero
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The genuine signed tensor total commutes with extension from naturals to integers. -/
def tensorExtendIso (C D : NatComplex (R := R)) :
    (natTotal C D).extend embeddingUpNat ≅ zTotal C D :=
  (asIso (integerToExtended C D)).symm

@[reassoc] lemma transportTensorMap
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) (p q : ℕ) :
    ((C.extendXIso embeddingUpNat (i := p) rfl).inv ⊗ₘ
      (D.extendXIso embeddingUpNat (i := q) rfl).inv) ≫
      ((HomologicalComplex.extendMap f embeddingUpNat).f (p : ℤ) ⊗ₘ
        (HomologicalComplex.extendMap g embeddingUpNat).f (q : ℤ)) =
    (f.f p ⊗ₘ g.f q) ≫
      ((E.extendXIso embeddingUpNat (i := p) rfl).inv ⊗ₘ
        (F.extendXIso embeddingUpNat (i := q) rfl).inv) := by
  rw [HomologicalComplex.extendMap_f f embeddingUpNat (i := p) (i' := (p : ℤ)) rfl,
    HomologicalComplex.extendMap_f g embeddingUpNat (i := q) (i' := (q : ℤ)) rfl]
  simp only [tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc]

@[reassoc] theorem zTensorMap_summand
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F)
    (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj (C.extend embeddingUpNat) (D.extend embeddingUpNat)
      (p : ℤ) (q : ℤ) (n : ℤ) (by change (p : ℤ) + (q : ℤ) = n; exact_mod_cast h) ≫
      (HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
        (HomologicalComplex.extendMap g embeddingUpNat)).f (n : ℤ) =
    ((HomologicalComplex.extendMap f embeddingUpNat).f (p : ℤ) ⊗ₘ
      (HomologicalComplex.extendMap g embeddingUpNat).f (q : ℤ)) ≫
      HomologicalComplex.ιTensorObj (E.extend embeddingUpNat) (F.extend embeddingUpNat)
        (p : ℤ) (q : ℤ) (n : ℤ) (by change (p : ℤ) + (q : ℤ) = n; exact_mod_cast h) := by
  rw [HomologicalComplex.ι_mapBifunctorMap]
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  rfl

@[reassoc] theorem componentForward_naturality
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) (n : ℕ) :
    componentForward C D n ≫
      (HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
        (HomologicalComplex.extendMap g embeddingUpNat)).f (n : ℤ) =
    (HomologicalComplex.tensorHom f g).f n ≫ componentForward E F n := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [summand_componentForward_assoc C D p q n h, zTensorMap_summand f g p q n h,
    CechTensorTotal.tensorTotalMap_summand_assoc f g p q n h,
    summand_componentForward E F p q n h, transportTensorMap_assoc]

@[reassoc] theorem restrictionIso_naturality
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) :
    (restrictionIso C D).hom ≫
      HomologicalComplex.restrictionMap
        (HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
          (HomologicalComplex.extendMap g embeddingUpNat)) embeddingUpNat =
    HomologicalComplex.tensorHom f g ≫ (restrictionIso E F).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  exact componentForward_naturality f g n

@[reassoc] theorem restrictionIso_inv_naturality
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) :
    HomologicalComplex.restrictionMap
        (HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
          (HomologicalComplex.extendMap g embeddingUpNat)) embeddingUpNat ≫
        (restrictionIso E F).inv =
    (restrictionIso C D).inv ≫ HomologicalComplex.tensorHom f g := by
  rw [← cancel_epi (restrictionIso C D).hom]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [restrictionIso_naturality]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc] theorem integerToExtended_naturality
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) :
    HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
        (HomologicalComplex.extendMap g embeddingUpNat) ≫ integerToExtended E F =
    integerToExtended C D ≫
      HomologicalComplex.extendMap (HomologicalComplex.tensorHom f g) embeddingUpNat := by
  apply (embeddingUpNat.homEquiv _ _).injective
  apply Subtype.ext
  change embeddingUpNat.homRestrict _ = embeddingUpNat.homRestrict _
  rw [embeddingUpNat.homRestrict_precomp, embeddingUpNat.homRestrict_comp_extendMap]
  simp only [integerToExtended, embeddingUpNat.homRestrict_liftExtend]
  exact restrictionIso_inv_naturality f g

/-- Naturality with respect to the two original cochain maps, with their actual tensor maps. -/
@[reassoc] theorem tensorExtendIso_naturality
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) :
    HomologicalComplex.extendMap (HomologicalComplex.tensorHom f g) embeddingUpNat ≫
        (tensorExtendIso E F).hom =
    (tensorExtendIso C D).hom ≫
      HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
        (HomologicalComplex.extendMap g embeddingUpNat) := by
  have h := (integerToExtended_naturality f g).symm
  change (tensorExtendIso C D).inv ≫
      HomologicalComplex.extendMap (HomologicalComplex.tensorHom f g) embeddingUpNat =
    HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
      (HomologicalComplex.extendMap g embeddingUpNat) ≫ (tensorExtendIso E F).inv at h
  rw [← cancel_epi (tensorExtendIso C D).inv, ← cancel_mono (tensorExtendIso E F).inv]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h

/-- Integer and natural tensor maps are the same genuine map after the displayed natural iso. -/
theorem tensorHom_quasiIso_iff
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) :
    QuasiIso
      (HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
        (HomologicalComplex.extendMap g embeddingUpNat)) ↔
    QuasiIso (HomologicalComplex.tensorHom f g) := by
  have h : QuasiIso
      (HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
        (HomologicalComplex.extendMap g embeddingUpNat)) ↔
      QuasiIso (HomologicalComplex.extendMap
        (HomologicalComplex.tensorHom f g) embeddingUpNat) :=
    quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (tensorExtendIso C D).symm (tensorExtendIso E F).symm (by
        change integerToExtended C D ≫
            HomologicalComplex.extendMap (HomologicalComplex.tensorHom f g) embeddingUpNat =
          HomologicalComplex.tensorHom (HomologicalComplex.extendMap f embeddingUpNat)
            (HomologicalComplex.extendMap g embeddingUpNat) ≫ integerToExtended E F
        exact (integerToExtended_naturality f g).symm))
  exact h.trans (HomologicalComplex.quasiIso_extendMap_iff _ _
    (HomologicalComplex.tensorHom f g) embeddingUpNat)

end ArithCoh.Mumford.NatZTensorComparison
