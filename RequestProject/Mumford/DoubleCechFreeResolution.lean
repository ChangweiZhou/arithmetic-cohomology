module

public import RequestProject.PNCohomology.CechResolution
public import RequestProject.Mumford.ProductCechComparison
public import RequestProject.Mumford.NatBicomplexCoordinates

/-!
# Free abelian sheaves on genuine double Čech rectangles

The terms use the free sheaf on the actual intersection of the two opens.
The horizontal and vertical maps are the alternating sums of their genuine
open inclusions.  The coefficient equivalence is valid for every abelian
sheaf, before imposing acyclicity or constructing a derived comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Finset
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNSerre

namespace ArithCoh.Mumford.DoubleCechFreeResolution

universe u

variable {X : TopCat.{u}} {ι κ : Type u}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ)

/-- The actual intersection of the two original open systems. -/
def rectangle (I : Finset ι) (J : Finset κ) : Opens X := O.O I ⊓ V.O J

def horizontalOpens (J : Finset κ) : OpenSys X ι where
  O I := rectangle O V I J
  union I I' := by simp only [rectangle, O.union]; ac_rfl

def verticalOpens (I : Finset ι) : OpenSys X κ where
  O J := rectangle O V I J
  union J J' := by simp only [rectangle, V.union]; ac_rfl

abbrev Index (p q : ℕ) := CechRes.Idx κ (q + 1) × CechRes.Idx ι (p + 1)

/-- Each summand is one genuine rectangle free sheaf. -/
abbrev freeSummand (p q : ℕ) (t : Index (ι := ι) (κ := κ) p q) : CechRes.Sh X :=
  CechRes.fy (rectangle O V t.2.val t.1.val)

/-- No tensor product of free sheaves enters this construction. -/
abbrev freeTerm (p q : ℕ) : CechRes.Sh X := ⨁ freeSummand O V p q

variable (F : CechRes.Sh X)

abbrev Coefficients (p q : ℕ) :=
  ∀ J : CechRes.Idx κ (q + 1), ∀ I : CechRes.Idx ι (p + 1),
    F.val.obj (op (rectangle O V I.val J.val))

/-- Free-Yoneda evaluation in every actual rectangle component. -/
def freeToCoordinates (p q : ℕ) : (freeTerm O V p q ⟶ F) ≃+ Coefficients O V F p q where
  toFun g J I := CechRes.sec _ F (biproduct.ι (freeSummand O V p q) (J, I) ≫ g)
  invFun c := biproduct.desc fun t => (CechRes.sec _ F).symm (c t.1 t.2)
  left_inv g := by
    apply biproduct.hom_ext'
    intro t
    simp only [biproduct.ι_desc, AddEquiv.symm_apply_apply]
  right_inv c := by
    funext J I
    simp only [biproduct.ι_desc, AddEquiv.apply_symm_apply]
  map_add' g h := by
    funext J I
    rw [Preadditive.comp_add, map_add]
    rfl

@[simp] theorem freeToCoordinates_apply (p q : ℕ) (g : freeTerm O V p q ⟶ F)
    (J : CechRes.Idx κ (q + 1)) (I : CechRes.Idx ι (p + 1)) :
    freeToCoordinates O V F p q g J I =
      CechRes.sec _ F (biproduct.ι (freeSummand O V p q) (J, I) ≫ g) := rfl

def horizontalSystem (J : Finset κ) : System ι ℤ := sys F (horizontalOpens O V J)

def horizontalRestriction {J J' : Finset κ} (h : J ⊆ J') :
    CechSystemMap (horizontalSystem O V F J) (horizontalSystem O V F J') where
  app I := (sres F (inf_le_inf le_rfl (V.anti h))).toIntLinearMap
  naturality hI x := by
    change sres F _ (sres F _ x) = sres F _ (sres F _ x)
    rw [sres_sres, sres_sres]

def verticalSystem (p : ℕ) : System κ ℤ where
  M J := concentratedCochains (horizontalSystem O V F J) (p + 1)
  ρ h := (horizontalRestriction O V F h).concentrated (p + 1)
  ρ_id J x := by
    apply Subtype.ext
    funext I
    exact sres_refl F _ _
  ρ_comp h h' x := by
    apply Subtype.ext
    funext I
    exact sres_sres F _ _ _

/-- The actual iterated concentrated cochain term. -/
abbrev doubleCochains (p q : ℕ) := concentratedCochains (verticalSystem O V F p) (q + 1)

def doubleCoordinates (p q : ℕ) : doubleCochains O V F p q ≃ₗ[ℤ] Coefficients O V F p q :=
  (concentratedCochainsEquiv (verticalSystem O V F p) (q + 1)).trans
    (LinearEquiv.piCongrRight fun J =>
      concentratedCochainsEquiv (horizontalSystem O V F J.val) (p + 1))

def horizontalEvaluation (p : ℕ) (J : Finset κ) (I : Finset ι) :
    concentratedCochains (horizontalSystem O V F J) (p + 1) →+
      F.val.obj (op (rectangle O V I J)) where
  toFun c := c.val I
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The actual coefficient identification, including both off-degree zero conditions. -/
def freeToCoch (p q : ℕ) : (freeTerm O V p q ⟶ F) ≃+ doubleCochains O V F p q :=
  (freeToCoordinates O V F p q).trans (doubleCoordinates O V F p q).toAddEquiv.symm

variable {F}

/-- The actual horizontal free-sheaf Čech boundary. -/
def horizontalBoundary (p q : ℕ) : freeTerm O V (p + 1) q ⟶ freeTerm O V p q :=
  biproduct.desc fun t => ∑ i ∈ t.2.val.attach,
    sgn i.val (t.2.val.erase i.val) •
      (CechRes.fyMap (inf_le_inf (O.anti (erase_subset i.val t.2.val)) le_rfl) ≫
        biproduct.ι (freeSummand O V p q)
          (t.1, ⟨_, CechRes.card_erase_idx t.2 i⟩))

/-- The actual vertical free-sheaf Čech boundary. -/
def verticalBoundary (p q : ℕ) : freeTerm O V p (q + 1) ⟶ freeTerm O V p q :=
  biproduct.desc fun t => ∑ j ∈ t.1.val.attach,
    sgn j.val (t.1.val.erase j.val) •
      (CechRes.fyMap (inf_le_inf le_rfl (V.anti (erase_subset j.val t.1.val))) ≫
        biproduct.ι (freeSummand O V p q)
          (⟨_, CechRes.card_erase_idx t.1 j⟩, t.2))

/-- Precomposition with the horizontal boundary is the genuine signed restriction sum. -/
theorem horizontalBoundary_coordinates (p q : ℕ) (g : freeTerm O V p q ⟶ F)
    (J : CechRes.Idx κ (q + 1)) (I : CechRes.Idx ι (p + 2)) :
    freeToCoordinates O V F (p + 1) q (horizontalBoundary O V p q ≫ g) J I =
      ∑ i ∈ I.val.attach, sgn i.val (I.val.erase i.val) •
        sres F (inf_le_inf (O.anti (erase_subset i.val I.val)) le_rfl)
          (freeToCoordinates O V F p q g J ⟨_, CechRes.card_erase_idx I i⟩) := by
  simp only [freeToCoordinates_apply, horizontalBoundary, biproduct.ι_desc_assoc,
    Preadditive.sum_comp, map_sum, Preadditive.zsmul_comp, map_zsmul,
    Category.assoc, CechRes.sec_fyMap]
  rfl

/-- Precomposition with the vertical boundary is the other genuine signed restriction sum. -/
theorem verticalBoundary_coordinates (p q : ℕ) (g : freeTerm O V p q ⟶ F)
    (J : CechRes.Idx κ (q + 2)) (I : CechRes.Idx ι (p + 1)) :
    freeToCoordinates O V F p (q + 1) (verticalBoundary O V p q ≫ g) J I =
      ∑ j ∈ J.val.attach, sgn j.val (J.val.erase j.val) •
        sres F (inf_le_inf le_rfl (V.anti (erase_subset j.val J.val)))
          (freeToCoordinates O V F p q g ⟨_, CechRes.card_erase_idx J j⟩ I) := by
  simp only [freeToCoordinates_apply, verticalBoundary, biproduct.ι_desc_assoc,
    Preadditive.sum_comp, map_sum, Preadditive.zsmul_comp, map_zsmul,
    Category.assoc, CechRes.sec_fyMap]
  rfl

variable (F)

def horizontalDifferentialSystemMap (p : ℕ) :
    CechSystemMap (verticalSystem O V F p) (verticalSystem O V F (p + 1)) where
  app J := concentratedDifferential (horizontalSystem O V F J) (p + 1)
  naturality h x := by
    apply Subtype.ext
    exact ((horizontalRestriction O V F h).comm_d x.val).symm

def horizontalComplexMap (p : ℕ) :
    systemCechComplex (verticalSystem O V F p) ⟶
      systemCechComplex (verticalSystem O V F (p + 1)) :=
  (horizontalDifferentialSystemMap O V F p).complexMap

/-- The original double rectangle cochains, retaining every degree. -/
def doubleBicomplex : HomologicalComplex₂ (ModuleCat ℤ) (.up ℕ) (.up ℕ) :=
  CochainComplex.of
    (fun p => systemCechComplex (verticalSystem O V F p))
    (horizontalComplexMap O V F)
    (fun p => by
      ext q x
      apply Subtype.ext
      funext J
      apply Subtype.ext
      exact (horizontalSystem O V F J).d_d (x.val J).val)

abbrev doubleTotal := (doubleBicomplex O V F).total (.up ℕ)

@[simp] theorem freeToCoch_evaluate (p q : ℕ) (g : freeTerm O V p q ⟶ F)
    (J : CechRes.Idx κ (q + 1)) (I : CechRes.Idx ι (p + 1)) :
    ((freeToCoch O V F p q g).val J.val).val I.val =
      freeToCoordinates O V F p q g J I := by
  exact congrFun (congrFun
    ((doubleCoordinates O V F p q).apply_symm_apply
      (freeToCoordinates O V F p q g)) J) I

/-- The free horizontal boundary gives exactly the original horizontal differential. -/
theorem freeToCoch_horizontal (p q : ℕ) (g : freeTerm O V p q ⟶ F) :
    freeToCoch O V F (p + 1) q (horizontalBoundary O V p q ≫ g) =
      (horizontalDifferentialSystemMap O V F p).concentrated (q + 1)
        (freeToCoch O V F p q g) := by
  apply (doubleCoordinates O V F (p + 1) q).injective
  funext J I
  change ((freeToCoch O V F (p + 1) q (_ ≫ g)).val J.val).val I.val =
    (horizontalSystem O V F J.val).d ((freeToCoch O V F p q g).val J.val).val I.val
  rw [freeToCoch_evaluate, horizontalBoundary_coordinates, System.d_apply,
    ← Finset.sum_attach I.val]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← freeToCoch_evaluate O V F p q g J ⟨_, CechRes.card_erase_idx I i⟩]
  rfl

/-- The free vertical boundary gives exactly the original vertical differential. -/
theorem freeToCoch_vertical (p q : ℕ) (g : freeTerm O V p q ⟶ F) :
    freeToCoch O V F p (q + 1) (verticalBoundary O V p q ≫ g) =
      concentratedDifferential (verticalSystem O V F p) (q + 1)
        (freeToCoch O V F p q g) := by
  apply (doubleCoordinates O V F p (q + 1)).injective
  funext J I
  change ((freeToCoch O V F p (q + 1) (_ ≫ g)).val J.val).val I.val =
    ((verticalSystem O V F p).d (freeToCoch O V F p q g).val J.val).val I.val
  rw [freeToCoch_evaluate, verticalBoundary_coordinates, System.d_apply]
  change _ = horizontalEvaluation O V F p J.val I.val
    (∑ j ∈ J.val, sgn j (J.val.erase j) •
      (verticalSystem O V F p).ρ (erase_subset j J.val)
        ((freeToCoch O V F p q g).val (J.val.erase j)))
  simp only [map_sum, map_zsmul]
  rw [← Finset.sum_attach J.val]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← freeToCoch_evaluate O V F p q g ⟨_, CechRes.card_erase_idx J j⟩ I]
  rfl

open NatBicomplexCoordinates

/-- The free double Čech term in total degree `n`. -/
abbrev freeTotal (n : ℕ) : CechRes.Sh X :=
  ⨁ fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2

/-- Morphisms out of the actual finite biproduct are their original components. -/
def freeTotalComponents (n : ℕ) :
    (freeTotal O V n ⟶ F) ≃+ (∀ pq : Diagonal n, freeTerm O V pq.val.1 pq.val.2 ⟶ F) where
  toFun g pq := biproduct.ι (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2) pq ≫ g
  invFun c := biproduct.desc c
  left_inv g := by
    apply biproduct.hom_ext'
    intro pq
    simp only [biproduct.ι_desc]
  right_inv c := by
    funext pq
    simp only [biproduct.ι_desc]
  map_add' g h := by
    funext pq
    rw [Preadditive.comp_add]
    rfl

/-- The actual free-sheaf coefficient term is Mathlib's genuine double total term. -/
def doubleFreeToCoch (n : ℕ) :
    (freeTotal O V n ⟶ F) ≃+ (doubleTotal O V F).X n :=
  (freeTotalComponents O V F n).trans
    ((AddEquiv.piCongrRight fun pq : Diagonal n =>
      freeToCoch O V F pq.val.1 pq.val.2).trans
      (totalCoordinates (doubleBicomplex O V F) n).toAddEquiv.symm)

end ArithCoh.Mumford.DoubleCechFreeResolution
