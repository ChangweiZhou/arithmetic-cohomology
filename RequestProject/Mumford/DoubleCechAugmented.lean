module

public import RequestProject.Mumford.DoubleCechFreeChain
public import RequestProject.PNCohomology.PNH0

/-! The actual signed total of the free rectangle chain complex and its augmentation. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Finset
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNSerre

namespace ArithCoh.Mumford.DoubleCechAugmented
open DoubleCechFreeResolution DoubleCechFreeChain NatBicomplexCoordinates

variable {X : TopCat.{0}} {ι κ : Type}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ)

instance freeHasTotal : (freeBicomplex O V).HasTotal (.down ℕ) := by
  intro n
  haveI : Finite ((ComplexShape.π (.down ℕ) (.down ℕ) (.down ℕ)) ⁻¹' {n}) := by
    change Finite (Diagonal n)
    infer_instance
  infer_instance

abbrev nativeTotal : ChainComplex (CechRes.Sh X) ℕ :=
  (freeBicomplex O V).total (.down ℕ)

def freeTotalIso (n : ℕ) : freeTotal O V n ≅ (nativeTotal O V).X n where
  hom := biproduct.desc fun pq =>
    (freeBicomplex O V).ιTotal (.down ℕ) pq.val.1 pq.val.2 n pq.property
  inv := (freeBicomplex O V).totalDesc fun p q h =>
    biproduct.ι (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2) ⟨(p, q), h⟩
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro pq
    simp only [biproduct.ι_desc_assoc, HomologicalComplex₂.ι_totalDesc,
      Category.comp_id]
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    simp only [HomologicalComplex₂.ι_totalDesc_assoc, biproduct.ι_desc,
      Category.comp_id]

/-- Transport the genuine signed total differential to the actual finite free terms. -/
def totalBoundary (n : ℕ) : freeTotal O V (n + 1) ⟶ freeTotal O V n :=
  (freeTotalIso O V (n + 1)).hom ≫ (nativeTotal O V).d (n + 1) n ≫
    (freeTotalIso O V n).inv

theorem totalBoundary_squared (n : ℕ) :
    totalBoundary O V (n + 1) ≫ totalBoundary O V n = 0 := by
  simp only [totalBoundary, Category.assoc, Iso.inv_hom_id_assoc,
    HomologicalComplex.d_comp_d_assoc, zero_comp, comp_zero]

def totalChain : ChainComplex (CechRes.Sh X) ℕ :=
  ChainComplex.of (freeTotal O V) (totalBoundary O V) (totalBoundary_squared O V)

/-- The original rectangle inclusions in degree `(0,0)`. -/
def augmentationTerm : freeTerm O V 0 0 ⟶ CechRes.fy (rectangle O V ∅ ∅) :=
  biproduct.desc fun t => CechRes.fyMap
    (inf_le_inf (O.anti (empty_subset _)) (V.anti (empty_subset _)))

@[simp] theorem augmentationTerm_coordinates (F : CechRes.Sh X)
    (g : CechRes.fy (rectangle O V ∅ ∅) ⟶ F)
    (J : CechRes.Idx κ 1) (I : CechRes.Idx ι 1) :
    freeToCoordinates O V F 0 0 (augmentationTerm O V ≫ g) J I =
      sres F (inf_le_inf (O.anti (empty_subset _)) (V.anti (empty_subset _)))
        (CechRes.sec _ F g) := by
  rw [freeToCoordinates_apply, augmentationTerm, biproduct.ι_desc_assoc,
    CechRes.sec_fyMap]
  rfl

/-- The only total-degree-zero component is the genuine degree `(0,0)` term. -/
def totalZeroIso : freeTotal O V 0 ≅ freeTerm O V 0 0 where
  hom := biproduct.desc fun pq => eqToHom (by
    have h := pq.property
    have hp : pq.val.1 = 0 := by omega
    have hq : pq.val.2 = 0 := by omega
    rw [hp, hq])
  inv := biproduct.ι (fun pq : Diagonal 0 => freeTerm O V pq.val.1 pq.val.2) ⟨(0,0), rfl⟩
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro pq
    have h : pq = ⟨(0,0), rfl⟩ := by
      apply Subtype.ext
      apply Prod.ext
      · change pq.val.1 = 0
        have := pq.property
        omega
      · change pq.val.2 = 0
        have := pq.property
        omega
    subst pq
    simp
  inv_hom_id := by simp

/-- The actual augmented degree-zero map. -/
def augmentation : freeTotal O V 0 ⟶ CechRes.fy (rectangle O V ∅ ∅) :=
  (totalZeroIso O V).hom ≫ augmentationTerm O V

theorem augmentation_row (F : CechRes.Sh X)
    (g : CechRes.fy (rectangle O V ∅ ∅) ⟶ F) (J : CechRes.Idx κ 1) :
    ((freeToCoch O V F 0 0 (augmentationTerm O V ≫ g)).val J.val).val =
      (sys F (horizontalOpens O V J.val)).d
        (at0 F (horizontalOpens O V J.val)
          (sres F (inf_le_inf le_rfl (V.anti (empty_subset _))) (CechRes.sec _ F g))) := by
  funext I
  by_cases hI : I.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hI
    rw [freeToCoch_evaluate O V F 0 0 _ J ⟨{i}, by simp⟩,
      augmentationTerm_coordinates, d_at0_singleton]
    exact (sres_sres F
      (inf_le_inf le_rfl (V.anti (empty_subset J.val)))
      (inf_le_inf (O.anti (empty_subset {i})) le_rfl) (CechRes.sec _ F g)).symm
  · rw [((freeToCoch O V F 0 0 _).val J.val).property I hI,
      System.Conc.d (at0_conc F (horizontalOpens O V J.val) _) I hI]

theorem augmentation_column (F : CechRes.Sh X)
    (g : CechRes.fy (rectangle O V ∅ ∅) ⟶ F) (I : CechRes.Idx ι 1) :
    (fun J => ((freeToCoch O V F 0 0 (augmentationTerm O V ≫ g)).val J).val I.val) =
      (sys F (verticalOpens O V I.val)).d
        (at0 F (verticalOpens O V I.val)
          (sres F (inf_le_inf (O.anti (empty_subset _)) le_rfl) (CechRes.sec _ F g))) := by
  funext J
  by_cases hJ : J.card = 1
  · obtain ⟨j, rfl⟩ := card_eq_one.mp hJ
    rw [freeToCoch_evaluate O V F 0 0 _ ⟨{j}, by simp⟩ I,
      augmentationTerm_coordinates, d_at0_singleton]
    exact (sres_sres F
      (inf_le_inf (O.anti (empty_subset I.val)) le_rfl)
      (inf_le_inf le_rfl (V.anti (empty_subset {j}))) (CechRes.sec _ F g)).symm
  · have h := (freeToCoch O V F 0 0 (augmentationTerm O V ≫ g)).property J hJ
    have hz := congrFun (congrArg Subtype.val h) I.val
    rw [hz, System.Conc.d (at0_conc F (verticalOpens O V I.val) _) J hJ]
    rfl

theorem horizontalBoundary_augmentation :
    horizontalBoundary O V 0 0 ≫ augmentationTerm O V = 0 := by
  let F := CechRes.fy (rectangle O V ∅ ∅)
  apply (freeToCoch O V F 1 0).injective
  rw [map_zero, freeToCoch_horizontal]
  apply (doubleCoordinates O V F 1 0).injective
  funext J I
  change (horizontalSystem O V F J.val).d
    ((freeToCoch O V F 0 0 (augmentationTerm O V)).val J.val).val I.val = 0
  have h := augmentation_row O V F (𝟙 _) J
  rw [Category.comp_id] at h
  rw [h]
  exact congrFun ((sys F (horizontalOpens O V J.val)).d_d _) I.val

theorem verticalBoundary_augmentation :
    verticalBoundary O V 0 0 ≫ augmentationTerm O V = 0 := by
  let F := CechRes.fy (rectangle O V ∅ ∅)
  apply (freeToCoordinates O V F 0 1).injective
  rw [map_zero]
  funext J I
  rw [verticalBoundary_coordinates]
  have h := augmentation_column O V F (𝟙 _) I
  rw [Category.comp_id] at h
  have hd := congrFun ((sys F (verticalOpens O V I.val)).d_d
    (at0 F (verticalOpens O V I.val)
      (sres F (inf_le_inf (O.anti (empty_subset _)) le_rfl) (CechRes.sec _ F (𝟙 _))))) J.val
  simp only [rectangle] at h hd
  rw [← h, System.d_apply, ← Finset.sum_attach J.val] at hd
  change (∑ j ∈ J.val.attach, sgn j.val (J.val.erase j.val) •
    sres F (inf_le_inf le_rfl (V.anti (erase_subset j.val J.val)))
      (freeToCoordinates O V F 0 0 (augmentationTerm O V)
        ⟨_, CechRes.card_erase_idx J j⟩ I)) = 0
  convert hd using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← freeToCoch_evaluate O V F 0 0 (augmentationTerm O V)
    ⟨_, CechRes.card_erase_idx J j⟩ I]
  rfl

def nativeZeroIso : (nativeTotal O V).X 0 ≅ freeTerm O V 0 0 :=
  (freeTotalIso O V 0).symm ≪≫ totalZeroIso O V

theorem nativeZeroIso_inv : (nativeZeroIso O V).inv =
    (freeBicomplex O V).ιTotal (.down ℕ) 0 0 0 rfl := by
  simp only [nativeZeroIso, Iso.trans_inv, Iso.symm_inv, totalZeroIso, freeTotalIso,
    biproduct.ι_desc]

@[reassoc] theorem native_zero_inclusion :
    (freeBicomplex O V).ιTotal (.down ℕ) 0 0 0 rfl ≫ (nativeZeroIso O V).hom = 𝟙 _ := by
  rw [← nativeZeroIso_inv, Iso.inv_hom_id]

theorem native_horizontal_one :
    (freeBicomplex O V).ιTotal (.down ℕ) 1 0 1 rfl ≫ (nativeTotal O V).d 1 0 =
      horizontalBoundary O V 0 0 ≫
        (freeBicomplex O V).ιTotal (.down ℕ) 0 0 0 rfl := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show 0 + 1 = 1 from rfl) 0 0 rfl,
    HomologicalComplex₂.d₂_eq_zero _ _ 1 0 0 (by change ¬ _ + 1 = 0; omega)]
  rw [show ComplexShape.ε₁ (.down ℕ) (.down ℕ) (.down ℕ) (1, 0) = (1 : ℤˣ) from rfl,
    one_smul, add_zero]
  congr 1

theorem native_vertical_one :
    (freeBicomplex O V).ιTotal (.down ℕ) 0 1 1 rfl ≫ (nativeTotal O V).d 1 0 =
      verticalBoundary O V 0 0 ≫
        (freeBicomplex O V).ιTotal (.down ℕ) 0 0 0 rfl := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq_zero _ _ 0 1 0 (by change ¬ _ + 1 = 0; omega),
    HomologicalComplex₂.d₂_eq _ _ 0 (show 0 + 1 = 1 from rfl) 0 rfl]
  rw [show ComplexShape.ε₂ (.down ℕ) (.down ℕ) (.down ℕ) (0, 1) = (1 : ℤˣ) from rfl,
    one_smul, zero_add]
  congr 1

theorem native_augmentation_condition :
    (nativeTotal O V).d 1 0 ≫ (nativeZeroIso O V).hom ≫ augmentationTerm O V = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change p + q = 1 at hpq
  by_cases hp : p = 0
  · subst p
    have hq : q = 1 := by omega
    subst q
    rw [← Category.assoc, native_vertical_one, Category.assoc,
      native_zero_inclusion_assoc, verticalBoundary_augmentation]
    simp
  · have hp' : p = 1 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    rw [← Category.assoc, native_horizontal_one, Category.assoc,
      native_zero_inclusion_assoc, horizontalBoundary_augmentation]
    simp

/-- The actual total boundary is compatible with the actual rectangle augmentation. -/
theorem augmentation_condition : totalBoundary O V 0 ≫ augmentation O V = 0 := by
  have h := congrArg (fun k => (freeTotalIso O V 1).hom ≫ k)
    (native_augmentation_condition O V)
  simpa only [totalBoundary, augmentation, nativeZeroIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, comp_zero] using h

/-- The augmented actual free-sheaf terms. -/
def K : ℕ → CechRes.Sh X
  | 0 => CechRes.fy (rectangle O V ∅ ∅)
  | n + 1 => freeTotal O V n

def d : ∀ n, K O V (n + 1) ⟶ K O V n
  | 0 => augmentation O V
  | n + 1 => totalBoundary O V n

theorem d_d (n : ℕ) : d O V (n + 1) ≫ d O V n = 0 := by
  cases n with
  | zero => exact augmentation_condition O V
  | succ n => exact totalBoundary_squared O V n

/-- A genuine augmented chain complex, before proving its exactness. -/
def augmentedChain : ChainComplex (CechRes.Sh X) ℕ :=
  ChainComplex.of (K O V) (d O V) (d_d O V)

theorem rectangles_cover
    (hO : O.O ∅ ≤ ⨆ i, O.O {i}) (hV : V.O ∅ ≤ ⨆ j, V.O {j}) :
    rectangle O V ∅ ∅ ≤ ⨆ t : ι × κ, rectangle O V {t.1} {t.2} := by
  have h : O.O ∅ ⊓ V.O ∅ ≤ (⨆ i, O.O {i}) ⊓ (⨆ j, V.O {j}) := inf_le_inf hO hV
  rw [iSup_inf_eq] at h
  simp_rw [inf_iSup_eq] at h
  simpa only [rectangle, iSup_prod] using h

/-- Degree-zero injectivity is actual sheaf locality on the rectangle cover. -/
theorem augmentation_hom_injective
    (hO : O.O ∅ ≤ ⨆ i, O.O {i}) (hV : V.O ∅ ≤ ⨆ j, V.O {j})
    (F : CechRes.Sh X) (g : CechRes.fy (rectangle O V ∅ ∅) ⟶ F)
    (hg : augmentation O V ≫ g = 0) : g = 0 := by
  have ht : augmentationTerm O V ≫ g = 0 := by
    have h := congrArg (fun k => (totalZeroIso O V).inv ≫ k) hg
    simpa only [augmentation, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      comp_zero] using h
  apply (CechRes.sec _ F).injective
  rw [map_zero]
  refine (show TopCat.Sheaf AddCommGrpCat X from F).eq_of_locally_eq'
    (fun t : ι × κ => rectangle O V {t.1} {t.2}) _
    (fun t => homOfLE (inf_le_inf (O.anti (empty_subset _)) (V.anti (empty_subset _))))
    (rectangles_cover O V hO hV) _ _ (fun t => ?_)
  have h := congrArg (fun k => freeToCoordinates O V F 0 0 k
    ⟨{t.2}, by simp⟩ ⟨{t.1}, by simp⟩) ht
  change freeToCoordinates O V F 0 0 (augmentationTerm O V ≫ g)
    ⟨{t.2}, by simp⟩ ⟨{t.1}, by simp⟩ =
    freeToCoordinates O V F 0 0 0 ⟨{t.2}, by simp⟩ ⟨{t.1}, by simp⟩ at h
  rw [augmentationTerm_coordinates, map_zero] at h
  simpa only [Pi.zero_apply, map_zero] using h

end ArithCoh.Mumford.DoubleCechAugmented
