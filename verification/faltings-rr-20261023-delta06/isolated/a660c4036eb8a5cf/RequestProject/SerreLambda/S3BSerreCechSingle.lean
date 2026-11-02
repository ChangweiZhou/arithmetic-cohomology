module

public import RequestProject.SerreLambda.S3BSerreCechComponents
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.Single

/-! The genuine total of a sheaf in degree `c` is its original Cech complex
extended along `q ↦ c+q`.  The original differential and single-object
normalization are retained; no formal-shift differential is introduced. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves

namespace ArithCoh.SerreLambda
namespace SerreCechSingleAux

open SerreCechTotalCoordinates
variable {R : Type} [CommRing R]

section Row

variable (K : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
variable (c : ℤ) (hrow : ∀ p m : ℤ, m ≠ c → IsZero ((K.X p).X m))
include hrow

/-- Only the genuine summand in sheaf degree `c` is needed for reconstruction. -/
theorem row_reconstruction (k p : ℤ) (hpk : p + c = k) :
    projection K k p ≫ SerreCechTotalCoordinates.inclusion K k p =
      𝟙 ((K.total (ComplexShape.up ℤ)).X k) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  by_cases hb : b = c
  · subst b
    have ha : a = p := by
      change a + c = k at hab
      omega
    subst a
    have hc : c = k - p := by omega
    subst c
    change SerreCechTotalCoordinates.inclusion K k p ≫ _ =
      SerreCechTotalCoordinates.inclusion K k p ≫ _
    simp
  · exact (hrow a b hb).eq_of_src _ _

/-- The actual total term in degree `c+p` identifies with its unchanged row object. -/
def rowXIso (p : ℤ) : (K.total (ComplexShape.up ℤ)).X (c + p) ≅ (K.X p).X c where
  hom := projection K (c + p) p ≫ (K.XXIsoOfEq _ _ _ rfl (by omega)).hom
  inv := (K.XXIsoOfEq _ _ _ rfl (by omega)).inv ≫
    SerreCechTotalCoordinates.inclusion K (c + p) p
  hom_inv_id := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact row_reconstruction K c hrow (c + p) p (by omega)
  inv_hom_id := by
    simp only [Category.assoc, inclusion_projection_self_assoc, Iso.inv_hom_id]

/-- The inverse remains the original total-complex coproduct inclusion. -/
theorem rowXIso_inv (p : ℤ) :
    (rowXIso K c hrow p).inv =
      K.ιTotal (ComplexShape.up ℤ) p c (c + p) (by dsimp; omega) := by
  simp only [rowXIso, SerreCechTotalCoordinates.inclusion,
    HomologicalComplex₂.XXIsoOfEq_inv_ιTotal]

/-- Single-row support removes only the inner contribution; the outer differential is unchanged. -/
theorem rowXIso_inv_d (p : ℤ) :
    (rowXIso K c hrow p).inv ≫
      (K.total (ComplexShape.up ℤ)).d (c + p) (c + (p + 1)) =
    (K.d p (p + 1)).f c ≫ (rowXIso K c hrow (p + 1)).inv := by
  simp only [rowXIso_inv, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  rw [K.d₁_eq (ComplexShape.up ℤ) (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl)
    c (c + (p + 1)) (by dsimp; omega)]
  rw [K.d₂_eq (ComplexShape.up ℤ) p
    (show (ComplexShape.up ℤ).Rel c (c + 1) from rfl)
    (c + (p + 1)) (by dsimp; omega)]
  have hd : (K.X p).d c (c + 1) = 0 :=
    (hrow p (c + 1) (by omega)).eq_of_tgt _ _
  change (1 : ℤˣ) • ((K.d p (p + 1)).f c ≫ _) +
    p.negOnePow • ((K.X p).d c (c + 1) ≫ _) = _
  rw [hd, zero_comp, smul_zero, one_smul, add_zero]

/-- Restriction to `c+q` gives the literal row complex in natural Cech degrees. -/
def rowRestrictionIso :
    (K.total (ComplexShape.up ℤ)).restriction (ComplexShape.embeddingUpIntGE c) ≅
      (K.flip.X c).restriction ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents (fun q => rowXIso K c hrow (q : ℤ)) (by
    intro i j hij
    change i + 1 = j at hij
    subst j
    have hd : (rowXIso K c hrow (i : ℤ)).inv ≫
        (K.total (ComplexShape.up ℤ)).d (c + (i : ℤ)) (c + ((i + 1 : ℕ) : ℤ)) =
      (K.d (i : ℤ) ((i + 1 : ℕ) : ℤ)).f c ≫
        (rowXIso K c hrow ((i + 1 : ℕ) : ℤ)).inv := by
      simpa only [Nat.cast_add, Nat.cast_one] using rowXIso_inv_d K c hrow (i : ℤ)
    change (rowXIso K c hrow (i : ℤ)).hom ≫ (K.d (i : ℤ) ((i + 1 : ℕ) : ℤ)).f c =
      (K.total (ComplexShape.up ℤ)).d (c + (i : ℤ)) (c + ((i + 1 : ℕ) : ℤ)) ≫
        (rowXIso K c hrow ((i + 1 : ℕ) : ℤ)).hom
    apply (cancel_epi (rowXIso K c hrow (i : ℤ)).inv).1
    rw [Iso.inv_hom_id_assoc, ← Category.assoc, hd]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- Negative Cech-degree vanishing gives actual total vanishing below `c`. -/
theorem total_isZero_lt
    (hneg : ∀ p m : ℤ, p < 0 → IsZero ((K.X p).X m)) (k : ℤ) (hk : k < c) :
    IsZero ((K.total (ComplexShape.up ℤ)).X k) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro p m hpm
  by_cases hm : m = c
  · subst m
    have hp : p < 0 := by
      change p + c = k at hpm
      omega
    exact (hneg p c hp).eq_of_src _ _
  · exact (hrow p m hm).eq_of_src _ _

end Row

/-- The original extension by zero restricts to the original natural-degree complex. -/
def extendNatRestrictionIso (C : CochainComplex (ModuleCat R) ℕ) :
    (C.extend ComplexShape.embeddingUpNat).restriction ComplexShape.embeddingUpNat ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => C.extendXIso ComplexShape.embeddingUpNat (i := q) rfl) (by
      intro i j hij
      change (C.extendXIso ComplexShape.embeddingUpNat (i := i) rfl).hom ≫ C.d i j =
        (C.extend ComplexShape.embeddingUpNat).d (i : ℤ) (j : ℤ) ≫
          (C.extendXIso ComplexShape.embeddingUpNat (i := j) rfl).hom
      rw [C.extend_d_eq ComplexShape.embeddingUpNat
        (show ComplexShape.embeddingUpNat.f i = (i : ℤ) from rfl)
        (show ComplexShape.embeddingUpNat.f j = (j : ℤ) from rfl)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

section Lift

variable (c : ℤ) (T : CochainComplex (ModuleCat R) ℤ) (C : CochainComplex (ModuleCat R) ℕ)
variable (hT : ∀ k : ℤ, k < c → IsZero (T.X k))
variable (e : T.restriction (ComplexShape.embeddingUpIntGE c) ≅ C)
include hT

/-- The sole extension boundary lies in the genuine zero range. -/
theorem restrictionIso_hasLift : (ComplexShape.embeddingUpIntGE c).HasLift e.hom := by
  intro q hq k hk
  have hq0 : q = 0 := (ComplexShape.boundaryGE_embeddingUpIntGE_iff c q).1 hq
  subst q
  have hkc : k < c := by
    change k + 1 = c + (0 : ℤ) at hk
    omega
  exact (hT k hkc).eq_of_src _ _

/-- Lift the actual restriction map into the literal translated extension. -/
def restrictionIsoLift : T ⟶ C.extend (ComplexShape.embeddingUpIntGE c) :=
  (ComplexShape.embeddingUpIntGE c).liftExtend e.hom
    (restrictionIso_hasLift c T C hT e)

instance restrictionIsoLift_isIso : IsIso (restrictionIsoLift c T C hT e) := by
  haveI : ∀ k, IsIso ((restrictionIsoLift c T C hT e).f k) := by
    intro k
    by_cases hk : c ≤ k
    · have hq : (ComplexShape.embeddingUpIntGE c).f (k - c).toNat = k := by
        dsimp
        omega
      change IsIso (((ComplexShape.embeddingUpIntGE c).liftExtend e.hom
        (restrictionIso_hasLift c T C hT e)).f k)
      exact (ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ hq).2
        (HomologicalComplex.Hom.isoApp e (k - c).toNat).isIso_hom
    · have hsource := hT k (by omega)
      have htarget := C.isZero_extend_X (ComplexShape.embeddingUpIntGE c) k (by
        intro q
        dsimp
        omega)
      have heq : (restrictionIsoLift c T C hT e).f k = (hsource.iso htarget).hom :=
        hsource.eq_of_src _ _
      rw [heq]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The full chain isomorphism retains the original extension differential. -/
def restrictionIsoExtend : T ≅ C.extend (ComplexShape.embeddingUpIntGE c) :=
  asIso (restrictionIsoLift c T C hT e)

/-- The map in degree `c+q` is normalized by the original extension isomorphism. -/
theorem restrictionIsoExtend_hom_f (q : ℕ) :
    (restrictionIsoExtend c T C hT e).hom.f (c + (q : ℤ)) =
      (T.restrictionXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).inv ≫
      e.hom.f q ≫ (C.extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).inv := by
  exact (ComplexShape.embeddingUpIntGE c).liftExtend_f e.hom
    (restrictionIso_hasLift c T C hT e)
    (show (ComplexShape.embeddingUpIntGE c).f q = c + (q : ℤ) from rfl)

end Lift
end SerreCechSingleAux

variable (R : Type) [CommRing R] (N : ℕ) (H : (space R N).Modules) (c : ℤ)

/-- The original sheaf complex concentrated in degree `c`. -/
def serreCechSingleSheaf : CochainComplex (space R N).Modules ℤ :=
  (HomologicalComplex.single (space R N).Modules (ComplexShape.up ℤ) c).obj H

/-- Single-object support gives zero actual Cech summands in every other sheaf degree. -/
theorem serreCechSingle_bidegree_isZero (p m : ℤ) (hm : m ≠ c) :
    IsZero ((((serreCechBicomplexFunctor R N).obj (serreCechSingleSheaf R N H c)).X p).X m) := by
  exact (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) p).map_isZero
    ((serreSheafCechFunctorZ R N).map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) c H m hm))

/-- The actual total restricted to degrees `c+q` is the original Cech complex of `H`. -/
def serreCechSingleRestrictionIso :
    (serreCechTotal R N (serreCechSingleSheaf R N H c)).restriction
      (ComplexShape.embeddingUpIntGE c) ≅
      sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N) :=
  SerreCechSingleAux.rowRestrictionIso
    ((serreCechBicomplexFunctor R N).obj (serreCechSingleSheaf R N H c)) c
    (serreCechSingle_bidegree_isZero R N H c) ≪≫
  SerreCechSingleAux.extendNatRestrictionIso
    ((serreSheafCechFunctor R N).obj ((serreCechSingleSheaf R N H c).X c)) ≪≫
  (serreSheafCechFunctor R N).mapIso
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H)

/-- The actual total is zero below the translated Cech range. -/
theorem serreCechSingle_total_isZero_lt (k : ℤ) (hk : k < c) :
    IsZero ((serreCechTotal R N (serreCechSingleSheaf R N H c)).X k) := by
  exact SerreCechSingleAux.total_isZero_lt
    ((serreCechBicomplexFunctor R N).obj (serreCechSingleSheaf R N H c)) c
    (serreCechSingle_bidegree_isZero R N H c)
    (fun p m hp => serreCechBicomplex_isZero R N (serreCechSingleSheaf R N H c)
      p m (Or.inl hp)) k hk

/-- The genuine single-row total is the literal translated original Cech extension. -/
def serreCechSingleIso :
    serreCechTotal R N (serreCechSingleSheaf R N H c) ≅
      (sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N)).extend
        (ComplexShape.embeddingUpIntGE c) :=
  SerreCechSingleAux.restrictionIsoExtend c
    (serreCechTotal R N (serreCechSingleSheaf R N H c))
    (sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N))
    (serreCechSingle_total_isZero_lt R N H c)
    (serreCechSingleRestrictionIso R N H c)

/-- The restriction map uses the original single-object isomorphism, with no added sign. -/
theorem serreCechSingleRestrictionIso_hom_f (q : ℕ) :
    (serreCechSingleRestrictionIso R N H c).hom.f q =
      (SerreCechSingleAux.rowXIso
        ((serreCechBicomplexFunctor R N).obj (serreCechSingleSheaf R N H c)) c
        (serreCechSingle_bidegree_isZero R N H c) (q : ℤ)).hom ≫
      (((serreSheafCechFunctor R N).obj ((serreCechSingleSheaf R N H c).X c)).extendXIso
        ComplexShape.embeddingUpNat (i := q) rfl).hom ≫
      ((serreSheafCechFunctor R N).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H).hom).f q := rfl

/-- The full map preserves the literal degree `c+q` extension normalization. -/
theorem serreCechSingleIso_hom_f (q : ℕ) :
    (serreCechSingleIso R N H c).hom.f (c + (q : ℤ)) =
      ((serreCechTotal R N (serreCechSingleSheaf R N H c)).restrictionXIso
        (ComplexShape.embeddingUpIntGE c) (i := q) rfl).inv ≫
      (serreCechSingleRestrictionIso R N H c).hom.f q ≫
      ((sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N)).extendXIso
        (ComplexShape.embeddingUpIntGE c) (i := q) rfl).inv :=
  SerreCechSingleAux.restrictionIsoExtend_hom_f _ _ _ _ _ q

end ArithCoh.SerreLambda
