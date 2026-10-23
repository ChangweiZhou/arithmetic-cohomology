module

public import RequestProject.SerreLambda.S3BSerreCechTotal

/-! Finite coordinates on the actual sheaf-Cech total.  The total remains
Mathlib's coproduct total; the finite coordinate family is recovered from its
universal property and the actual Cech vanishing outside `0,...,N`. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves

namespace ArithCoh.SerreLambda

namespace SerreCechTotalCoordinates

variable {R : Type} [CommRing R]
variable (K : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))

/-- The unchanged summand of total degree `k` and Cech degree `p`. -/
def component (k p : ℤ) : ModuleCat R := (K.X p).X (k - p)

/-- The genuine coproduct inclusion into Mathlib's total. -/
def inclusion (k p : ℤ) : component K k p ⟶ (K.total (ComplexShape.up ℤ)).X k :=
  K.ιTotal (ComplexShape.up ℤ) p (k - p) k (by dsimp; omega)

/-- Extract one summand using the genuine coproduct universal property. -/
def projection (k p : ℤ) : (K.total (ComplexShape.up ℤ)).X k ⟶ component K k p :=
  K.totalDesc (fun a b hab =>
    if h : a = p then
      (K.XXIsoOfEq _ _ _ h (by change a + b = k at hab; omega)).hom
    else 0)

@[reassoc (attr := simp)]
theorem inclusion_projection_self (k p : ℤ) :
    inclusion K k p ≫ projection K k p = 𝟙 (component K k p) := by
  simp [inclusion, projection, component]

@[reassoc]
theorem inclusion_projection_ne (k p q : ℤ) (hpq : p ≠ q) :
    inclusion K k p ≫ projection K k q = 0 := by
  simp [inclusion, projection, hpq]

/-- Finite reconstruction follows from vanishing of the actual omitted summands. -/
theorem finite_reconstruction (N : ℕ)
    (hzero : ∀ p m : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero ((K.X p).X m)) (k : ℤ) :
    (∑ p : Fin (N + 1), projection K k (p : ℤ) ≫ inclusion K k (p : ℤ)) =
      𝟙 ((K.total (ComplexShape.up ℤ)).X k) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  have hb : b = k - a := by
    change a + b = k at hab
    omega
  subst b
  change inclusion K k a ≫ _ = inclusion K k a ≫ _
  by_cases ha : 0 ≤ a ∧ a ≤ (N : ℤ)
  · let q : Fin (N + 1) := ⟨a.toNat, by omega⟩
    have hq : (q : ℤ) = a := by
      change (a.toNat : ℤ) = a
      exact Int.toNat_of_nonneg ha.1
    rw [← hq, Preadditive.comp_sum, Finset.sum_eq_single q]
    · simp
    · intro j hj hjq
      have hqj : (q : ℤ) ≠ (j : ℤ) := by
        intro h
        apply hjq
        apply Fin.ext
        omega
      rw [← Category.assoc, inclusion_projection_ne K k _ _ hqj, zero_comp]
    · simp
  · exact (hzero a (k - a) (by omega)).eq_of_src _ _

/-- An extension by zero retains the upper bound of the original complex. -/
theorem extend_isZero (C : CochainComplex (ModuleCat R) ℕ) (N : ℕ)
    (hC : ∀ q : ℕ, N < q → IsZero (C.X q)) (p : ℤ)
    (hp : p < 0 ∨ (N : ℤ) < p) :
    IsZero ((C.extend ComplexShape.embeddingUpNat).X p) := by
  rcases hp with hp | hp
  · exact C.isZero_extend_X ComplexShape.embeddingUpNat p (by
      intro q
      change (q : ℤ) ≠ p
      omega)
  · have hnonneg : 0 ≤ p := by omega
    have hcast : ComplexShape.embeddingUpNat.f p.toNat = p := by
      exact Int.toNat_of_nonneg hnonneg
    exact (hC p.toNat (by omega)).of_iso
      (C.extendXIso ComplexShape.embeddingUpNat hcast)

end SerreCechTotalCoordinates

variable (R : Type) [CommRing R] (N : ℕ)

/-- Actual finite-cover vanishing before extension to integer degrees. -/
theorem serreSheafCechFunctor_obj_isZero (F : (space R N).Modules)
    (q : ℕ) (hq : N < q) :
    IsZero (((serreSheafCechFunctor R N).obj F).X q) := by
  change IsZero ((systemCechComplex
    (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N))).X q)
  apply systemCechComplex_isZero
  simpa only [Fintype.card_fin] using Nat.succ_le_of_lt hq

/-- Every omitted integer Cech degree is an actual zero object. -/
theorem serreCechBicomplex_isZero (J : CochainComplex (space R N).Modules ℤ)
    (p m : ℤ) (hp : p < 0 ∨ (N : ℤ) < p) :
    IsZero ((((serreCechBicomplexFunctor R N).obj J).X p).X m) := by
  exact SerreCechTotalCoordinates.extend_isZero
    ((serreSheafCechFunctor R N).obj (J.X m)) N
    (serreSheafCechFunctor_obj_isZero R N (J.X m)) p hp

/-- The original natural-degree Cech cochains of the original sheaf column. -/
def serreCechComponent (J : CochainComplex (space R N).Modules ℤ)
    (k : ℤ) (p : Fin (N + 1)) : ModuleCat R :=
  ((serreSheafCechFunctor R N).obj (J.X (k - (p : ℤ)))).X p.val

/-- The existing extension isomorphism identifies the summand with those cochains. -/
def serreCechComponentIso (J : CochainComplex (space R N).Modules ℤ)
    (k : ℤ) (p : Fin (N + 1)) :
    SerreCechTotalCoordinates.component ((serreCechBicomplexFunctor R N).obj J)
      k (p : ℤ) ≅ serreCechComponent R N J k p :=
  ((serreSheafCechFunctor R N).obj (J.X (k - (p : ℤ)))).extendXIso
    ComplexShape.embeddingUpNat rfl

/-- Insert actual natural-degree Cech cochains into the genuine total. -/
def serreCechComponentInclusion (J : CochainComplex (space R N).Modules ℤ)
    (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponent R N J k p ⟶ (serreCechTotal R N J).X k :=
  (serreCechComponentIso R N J k p).inv ≫
    SerreCechTotalCoordinates.inclusion ((serreCechBicomplexFunctor R N).obj J) k (p : ℤ)

/-- Extract actual natural-degree Cech cochains from the genuine total. -/
def serreCechComponentProjection (J : CochainComplex (space R N).Modules ℤ)
    (k : ℤ) (p : Fin (N + 1)) :
    (serreCechTotal R N J).X k ⟶ serreCechComponent R N J k p :=
  SerreCechTotalCoordinates.projection ((serreCechBicomplexFunctor R N).obj J) k (p : ℤ) ≫
    (serreCechComponentIso R N J k p).hom

@[reassoc (attr := simp)]
theorem serreCechComponentInclusion_projection_self
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) (p : Fin (N + 1)) :
    serreCechComponentInclusion R N J k p ≫ serreCechComponentProjection R N J k p =
      𝟙 (serreCechComponent R N J k p) := by
  simp only [serreCechComponentInclusion, serreCechComponentProjection, Category.assoc,
    SerreCechTotalCoordinates.inclusion_projection_self_assoc, Iso.inv_hom_id]

@[reassoc]
theorem serreCechComponentInclusion_projection_ne
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ)
    (p q : Fin (N + 1)) (hpq : p ≠ q) :
    serreCechComponentInclusion R N J k p ≫ serreCechComponentProjection R N J k q = 0 := by
  have hpq' : (p : ℤ) ≠ (q : ℤ) := by
    intro h
    apply hpq
    apply Fin.ext
    omega
  simp only [serreCechComponentInclusion, serreCechComponentProjection, Category.assoc,
    SerreCechTotalCoordinates.inclusion_projection_ne_assoc _ _ _ _ hpq',
    comp_zero, zero_comp]

/-- No total degree has any additional coordinates beyond the original finite cover. -/
theorem serreCechComponent_finite_reconstruction
    (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) :
    (∑ p : Fin (N + 1),
      serreCechComponentProjection R N J k p ≫ serreCechComponentInclusion R N J k p) =
      𝟙 ((serreCechTotal R N J).X k) := by
  calc
    _ = ∑ p : Fin (N + 1),
        SerreCechTotalCoordinates.projection ((serreCechBicomplexFunctor R N).obj J)
          k (p : ℤ) ≫
        SerreCechTotalCoordinates.inclusion ((serreCechBicomplexFunctor R N).obj J)
          k (p : ℤ) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [serreCechComponentProjection, serreCechComponentInclusion,
        Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := SerreCechTotalCoordinates.finite_reconstruction
      ((serreCechBicomplexFunctor R N).obj J) N (serreCechBicomplex_isZero R N J) k

/-- Finite coordinates on the actual total, with inverse given by actual insertion. -/
def serreCechTotalComponentsEquiv (J : CochainComplex (space R N).Modules ℤ) (k : ℤ) :
    (serreCechTotal R N J).X k ≃ₗ[R] ∀ p : Fin (N + 1), serreCechComponent R N J k p where
  toFun x p := (serreCechComponentProjection R N J k p).hom x
  invFun c := ∑ p, (serreCechComponentInclusion R N J k p).hom (c p)
  left_inv x := by
    have h := congrArg (fun f : (serreCechTotal R N J).X k ⟶
      (serreCechTotal R N J).X k => f.hom x)
        (serreCechComponent_finite_reconstruction R N J k)
    simpa only [ModuleCat.hom_sum, ModuleCat.hom_comp, LinearMap.sum_apply,
      LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using h
  right_inv c := by
    funext p
    change (serreCechComponentProjection R N J k p).hom
      (∑ q, (serreCechComponentInclusion R N J k q).hom (c q)) = c p
    rw [map_sum, Finset.sum_eq_single p]
    · change (serreCechComponentInclusion R N J k p ≫
        serreCechComponentProjection R N J k p).hom (c p) = c p
      rw [serreCechComponentInclusion_projection_self, ModuleCat.hom_id]
      rfl
    · intro q hq hqp
      change (serreCechComponentInclusion R N J k q ≫
        serreCechComponentProjection R N J k p).hom (c q) = 0
      rw [serreCechComponentInclusion_projection_ne R N J k q p hqp, ModuleCat.hom_zero]
      rfl
    · simp
  map_add' x y := by
    funext p
    exact map_add (serreCechComponentProjection R N J k p).hom x y
  map_smul' r x := by
    funext p
    exact map_smul (serreCechComponentProjection R N J k p).hom r x

end ArithCoh.SerreLambda
