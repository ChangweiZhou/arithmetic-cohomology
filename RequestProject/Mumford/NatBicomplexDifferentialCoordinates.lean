module

public import RequestProject.Mumford.NatBicomplexCoordinates

/-! The actual signed total differential in finite natural-degree coordinates. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace ArithCoh.Mumford.NatBicomplexDifferentialCoordinates

open NatBicomplexCoordinates
universe v
variable {R : Type} [CommRing R]
  (K : HomologicalComplex₂ (ModuleCat.{v} R) (.up ℕ) (.up ℕ))

def projection (n p q : ℕ) (h : p + q = n) :
    (K.total (.up ℕ)).X n ⟶ (K.X p).X q :=
  (totalBiproductIso K n).inv ≫ biproduct.π (component K n) ⟨(p, q), h⟩

@[simp, reassoc] theorem inclusion_projection (n p q : ℕ) (h : p + q = n) :
    K.ιTotal (.up ℕ) p q n h ≫ projection K n p q h = 𝟙 _ := by
  simp only [projection, totalBiproductIso, HomologicalComplex₂.ι_totalDesc_assoc,
    biproduct.ι_π_self]

@[simp, reassoc] theorem inclusion_projection_ne (n p q a b : ℕ)
    (h : p + q = n) (hab : a + b = n) (hne : (p, q) ≠ (a, b)) :
    K.ιTotal (.up ℕ) p q n h ≫ projection K n a b hab = 0 := by
  have hi : (⟨(p, q), h⟩ : Diagonal n) ≠ ⟨(a, b), hab⟩ :=
    fun e => hne (congrArg Subtype.val e)
  simp only [projection, totalBiproductIso, HomologicalComplex₂.ι_totalDesc_assoc,
    biproduct.ι_π_ne _ hi]

@[reassoc] theorem inclusion_differential (n p q : ℕ) (h : p + q = n) :
    K.ιTotal (.up ℕ) p q n h ≫ (K.total (.up ℕ)).d n (n + 1) =
      ((K.d p (p + 1)).f q) ≫
        K.ιTotal (.up ℕ) (p + 1) q (n + 1) (by change p + 1 + q = n + 1; omega) +
      ((-1 : ℤˣ) ^ p) •
        (((K.X p).d q (q + 1)) ≫
          K.ιTotal (.up ℕ) p (q + 1) (n + 1) (by change p + (q + 1) = n + 1; omega)) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show p + 1 = p + 1 from rfl) q (n + 1)
      (by change p + 1 + q = n + 1; omega),
    HomologicalComplex₂.d₂_eq _ _ p (show q + 1 = q + 1 from rfl) (n + 1)
      (by change p + (q + 1) = n + 1; omega)]
  rw [show ComplexShape.ε₁ (.up ℕ) (.up ℕ) (.up ℕ) (p, q) = (1 : ℤˣ) from rfl,
    show ComplexShape.ε₂ (.up ℕ) (.up ℕ) (.up ℕ) (p, q) = (-1 : ℤˣ) ^ p from rfl,
    one_smul]

/-- Actual coordinate evaluation is the genuine total projection. -/
theorem totalCoordinates_apply (n p q : ℕ) (h : p + q = n)
    (x : (K.total (.up ℕ)).X n) :
    totalCoordinates K n x ⟨(p, q), h⟩ = (projection K n p q h).hom x := by
  have he : (ModuleCat.biproductIsoPi (component K n)).hom ≫
      ModuleCat.ofHom (LinearMap.proj (⟨(p, q), h⟩ : Diagonal n)) =
        biproduct.π (component K n) ⟨(p, q), h⟩ := by
    rw [← ModuleCat.biproductIsoPi_inv_comp_π, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp]
  exact congrArg (fun f => f.hom ((totalBiproductIso K n).inv.hom x)) he

@[reassoc] theorem differential_projection_left (q : ℕ) :
    (K.total (.up ℕ)).d q (q + 1) ≫ projection K (q + 1) 0 (q + 1) (by omega) =
      projection K q 0 q (by omega) ≫ (K.X 0).d q (q + 1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b h
  rw [inclusion_differential_assoc, Preadditive.add_comp, Linear.units_smul_comp,
    Category.assoc]
  by_cases ha : a = 0
  · subst a
    have hb : b = q := by change 0 + b = q at h; omega
    subst b
    simp [inclusion_projection_assoc, inclusion_projection_ne_assoc, inclusion_projection_ne, pow_zero]
  · have hh : (a + 1, b) ≠ (0, q + 1) := by intro e; have := congrArg Prod.fst e; omega
    have hv : (a, b + 1) ≠ (0, q + 1) := by intro e; exact ha (congrArg Prod.fst e)
    have hs : (a, b) ≠ (0, q) := by intro e; exact ha (congrArg Prod.fst e)
    simp only [Category.assoc, Linear.units_smul_comp, inclusion_projection_ne _ _ _ _ _ _ _ _ hh,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hh,
      inclusion_projection_ne _ _ _ _ _ _ _ _ hv,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hv,
      inclusion_projection_ne _ _ _ _ _ _ _ _ hs,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hs,
      comp_zero, zero_comp, smul_zero, add_zero]

@[reassoc] theorem differential_projection_bottom (p : ℕ) :
    (K.total (.up ℕ)).d p (p + 1) ≫ projection K (p + 1) (p + 1) 0 (by omega) =
      projection K p p 0 (by omega) ≫ (K.d p (p + 1)).f 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b h
  rw [inclusion_differential_assoc, Preadditive.add_comp, Linear.units_smul_comp,
    Category.assoc]
  by_cases hb : b = 0
  · subst b
    have ha : a = p := by change a + 0 = p at h; omega
    subst a
    simp [inclusion_projection_assoc, inclusion_projection_ne_assoc, inclusion_projection_ne]
  · have hh : (a + 1, b) ≠ (p + 1, 0) := by intro e; exact hb (congrArg Prod.snd e)
    have hv : (a, b + 1) ≠ (p + 1, 0) := by intro e; have := congrArg Prod.snd e; omega
    have hs : (a, b) ≠ (p, 0) := by intro e; exact hb (congrArg Prod.snd e)
    simp only [Category.assoc, Linear.units_smul_comp, inclusion_projection_ne _ _ _ _ _ _ _ _ hh,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hh,
      inclusion_projection_ne _ _ _ _ _ _ _ _ hv,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hv,
      inclusion_projection_ne _ _ _ _ _ _ _ _ hs,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hs,
      comp_zero, zero_comp, smul_zero, zero_add]

@[reassoc] theorem differential_projection_mixed (n p q : ℕ) (h : p + q + 1 = n) :
    (K.total (.up ℕ)).d n (n + 1) ≫
        projection K (n + 1) (p + 1) (q + 1) (by omega) =
      projection K n p (q + 1) (by omega) ≫ (K.d p (p + 1)).f (q + 1) +
      ((-1 : ℤˣ) ^ (p + 1)) •
        (projection K n (p + 1) q (by omega) ≫ (K.X (p + 1)).d q (q + 1)) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  rw [inclusion_differential_assoc, Preadditive.add_comp, Linear.units_smul_comp,
    Preadditive.comp_add, Linear.comp_units_smul]
  by_cases ha : a = p
  · subst a
    have hb : b = q + 1 := by change p + b = n at hab; omega
    subst b
    simp [inclusion_projection_assoc, inclusion_projection_ne_assoc, inclusion_projection_ne]
  · by_cases hb : b = q
    · subst b
      have ha' : a = p + 1 := by change a + q = n at hab; omega
      subst a
      simp [inclusion_projection_assoc, inclusion_projection_ne_assoc, inclusion_projection_ne]
    · have hh : (a + 1, b) ≠ (p + 1, q + 1) := by intro e; have := congrArg Prod.fst e; omega
      have hv : (a, b + 1) ≠ (p + 1, q + 1) := by intro e; have := congrArg Prod.snd e; omega
      have hs : (a, b) ≠ (p, q + 1) := by intro e; exact ha (congrArg Prod.fst e)
      have ht : (a, b) ≠ (p + 1, q) := by intro e; exact hb (congrArg Prod.snd e)
      simp only [Category.assoc,
        inclusion_projection_ne _ _ _ _ _ _ _ _ hh,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hh,
        inclusion_projection_ne _ _ _ _ _ _ _ _ hv,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hv,
        inclusion_projection_ne _ _ _ _ _ _ _ _ hs,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ hs,
        inclusion_projection_ne _ _ _ _ _ _ _ _ ht,
      inclusion_projection_ne_assoc _ _ _ _ _ _ _ _ ht,
        comp_zero, zero_comp, smul_zero, add_zero]

end ArithCoh.Mumford.NatBicomplexDifferentialCoordinates
