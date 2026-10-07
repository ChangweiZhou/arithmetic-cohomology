module

public import RequestProject.SerreLambda.S3BSerreCechDifferential
public import RequestProject.SerreLambda.S3BSerreFiniteFiltration
public import RequestProject.SerreLambda.S3BSerreTruncationAffine
public import RequestProject.PNSerreDuality.ConcentratedTerms
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-! The finite coordinate filtration on the genuine Cech total. The diagonal
complex in Cech degree p is the original section row shifted by -p, so its
differential retains exactly the factor (-1)^p. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh
  ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.CechSys

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ)

/-- Original natural-degree Cech cochains, as a functor on module sheaves. -/
def serreCechRowFunctor (p : ℕ) : (space R N).Modules ⥤ ModuleCat R :=
  serreSheafCechFunctor R N ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) p

instance (p : ℕ) : (serreCechRowFunctor R N p).Additive := by
  dsimp only [serreCechRowFunctor]
  infer_instance

/-- The original sheaf-complex row in one fixed Cech degree. -/
def serreCechRow (J : CochainComplex (space R N).Modules ℤ) (p : ℕ) :
    CochainComplex (ModuleCat R) ℤ :=
  ((serreCechRowFunctor R N p).mapHomologicalComplex (ComplexShape.up ℤ)).obj J

/-- The diagonal row has total degree m+p and precisely the Cech sign. -/
def serreCechDiagonalRow (J : CochainComplex (space R N).Modules ℤ)
    (p : Fin (N + 1)) : CochainComplex (ModuleCat R) ℤ :=
  (CochainComplex.shiftFunctor (ModuleCat R) (-(p : ℤ))).obj
    (serreCechRow R N J p.val)

theorem serreCechDiagonalRow_X (J : CochainComplex (space R N).Modules ℤ)
    (p : Fin (N + 1)) (k : ℤ) :
    (serreCechDiagonalRow R N J p).X k = serreCechComponent R N J k p := rfl

theorem serreCechDiagonalRow_d (J : CochainComplex (space R N).Modules ℤ)
    (p : Fin (N + 1)) (k : ℤ) :
    (serreCechDiagonalRow R N J p).d k (k + 1) =
      (p : ℤ).negOnePow • serreCechComponentSheafDifferential R N J k p := by
  change (-(p : ℤ)).negOnePow • _ = (p : ℤ).negOnePow • _
  rw [Int.negOnePow_neg]
  rfl

theorem serreCechDiagonalRow_d_apply (J : CochainComplex (space R N).Modules ℤ)
    (p : Fin (N + 1)) (k : ℤ) (x : serreCechComponent R N J k p) :
    ((serreCechDiagonalRow R N J p).d k (k + 1)).hom x =
      (p : ℤ).negOnePow • (serreCechComponentSheafDifferential R N J k p).hom x := by
  have h := congrArg (fun g => g.hom x) (serreCechDiagonalRow_d R N J p k)
  simpa only [ModuleCat.hom_smul, LinearMap.smul_apply] using h

/-- Shift preserves actual acyclicity through the existing homology comparison. -/
theorem serreShift_acyclic (K : CochainComplex (ModuleCat R) ℤ)
    (hK : K.Acyclic) (n : ℤ) :
    ((CochainComplex.shiftFunctor (ModuleCat R) n).obj K).Acyclic := by
  intro k
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
  exact (hK (n + k)).isZero_homology.of_iso
    ((CochainComplex.ShiftSequence.shiftIso (ModuleCat R) n k (n + k) rfl).app K)

/-- Row acyclicity implies acyclicity of this actual finite-cover total, using
the original differential and the concrete lower-coordinate filtration. -/
theorem serreCechTotal_acyclic_of_rows
    (J : CochainComplex (space R N).Modules ℤ)
    (hrows : ∀ p : Fin (N + 1), (serreCechRow R N J p.val).Acyclic) :
    (serreCechTotal R N J).Acyclic := by
  apply serreFiniteCech_acyclic (serreCechTotal R N J) N
    (serreCechDiagonalRow R N J)
    (fun p k => (serreCechComponentProjection R N J k p).hom)
    (fun p k => (serreCechComponentInclusion R N J k p).hom)
  · intro p k x
    have h := congrArg (fun g => g.hom x)
      (serreCechComponentInclusion_projection_self R N J k p)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using h
  · intro p q hpq k x
    have h := congrArg (fun g => g.hom x)
      (serreCechComponentInclusion_projection_ne R N J k q p hpq.symm)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using h
  · intro k x hx
    apply (serreCechTotalComponentsEquiv R N J k).injective
    funext p
    change (serreCechComponentProjection R N J k p).hom x =
      (serreCechComponentProjection R N J k p).hom 0
    exact (hx p).trans ((serreCechComponentProjection R N J k p).hom.map_zero).symm
  · intro p k l x hx
    by_cases hkl : k + 1 = l
    · subst l
      rw [serreCechDiagonalRow_d]
      exact serreCechTotal_d_projection_of_lower_zero R N J k p x hx
    · rw [(serreCechTotal R N J).shape k l hkl,
        (serreCechDiagonalRow R N J p).shape k l hkl]
      simp
  · intro p
    exact serreShift_acyclic R (serreCechRow R N J p.val) (hrows p) (-(p : ℤ))

/-- The original fixed-Cech-degree row is exact by choosing section lifts on
the actual standard intersections. No scalar-extension or splitting is chosen. -/
theorem serreCechRow_acyclic_of_sections
    (J : CochainComplex (space R N).Modules ℤ) (p : ℕ)
    (hsections : ∀ (I : Finset (Fin (N + 1))), I.Nonempty → ∀ (k : ℤ)
      (x : Γ(J.X k, stdInter R N I)),
      (J.d k (k + 1)).app (stdInter R N I) x = 0 →
      ∃ y : Γ(J.X (k - 1), stdInter R N I),
        (J.d (k - 1) k).app (stdInter R N I) y = x) :
    (serreCechRow R N J p).Acyclic := by
  classical
  intro k
  rw [(serreCechRow R N J p).exactAt_iff' (k - 1) k (k + 1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro x hx
  change moduleCechLinearMap (J.d k (k + 1)) p x = 0 at hx
  let S := baseCechSystem (baseAction (pnBase R N) (J.X (k - 1))) (pnSys R N)
  let T := baseCechSystem (baseAction (pnBase R N) (J.X k)) (pnSys R N)
  have hlift : ∀ I : {I : Finset (Fin (N + 1)) // I.card = p + 1},
      ∃ y : S.M I.val, (J.d (k - 1) k).app (stdInter R N I.val) y = x.val I.val := by
    intro I
    apply hsections I.val
    · apply Finset.card_pos.mp
      rw [I.property]
      omega
    · exact congrFun (congrArg Subtype.val hx) I.val
  choose y hy using hlift
  let c := (concentratedCochainsEquiv S (p + 1)).symm y
  refine ⟨c, ?_⟩
  apply (concentratedCochainsEquiv T (p + 1)).injective
  funext I
  change (J.d (k - 1) k).app (stdInter R N I.val) (c.val I.val) = x.val I.val
  have hc : c.val I.val = y I :=
    congrFun ((concentratedCochainsEquiv S (p + 1)).apply_symm_apply y) I
  rw [hc]
  exact hy I

/-- Actual section-level exactness on all nonempty standard intersections gives
acyclicity of the original total, including every sheaf-complex column. -/
theorem serreCechTotal_acyclic_of_sections
    (J : CochainComplex (space R N).Modules ℤ)
    (hsections : ∀ (I : Finset (Fin (N + 1))), I.Nonempty → ∀ (k : ℤ)
      (x : Γ(J.X k, stdInter R N I)),
      (J.d k (k + 1)).app (stdInter R N I) x = 0 →
      ∃ y : Γ(J.X (k - 1), stdInter R N I),
        (J.d (k - 1) k).app (stdInter R N I) y = x) :
    (serreCechTotal R N J).Acyclic :=
  serreCechTotal_acyclic_of_rows R N J
    (fun p => serreCechRow_acyclic_of_sections R N J p.val hsections)

end ArithCoh.SerreLambda

/-! The actual mapping cone of the Cech-total map, with its finite Cech
filtration. Its diagonal row is the mapping cone of the original row map
shifted by -p; thus the off-diagonal coefficient is exactly the original map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open Opposite
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh

namespace ArithCoh.SerreLambda

section ConeCoordinates

variable {R : Type} [CommRing R]
variable {K L : CochainComplex (ModuleCat R) ℤ} (f : K ⟶ L)

/-- The two actual biproduct coordinates of the ordinary mapping cone. -/
def serreConeCoordinates (k : ℤ) :
    (CochainComplex.mappingCone f).X k ≃ₗ[R] K.X (k + 1) × L.X k where
  toFun x := ((homotopyCofiber.fstX f k (k + 1) rfl).hom x,
    (homotopyCofiber.sndX f k).hom x)
  invFun x := (homotopyCofiber.inlX f (k + 1) k rfl).hom x.1 +
    (homotopyCofiber.inrX f k).hom x.2
  left_inv x := by
    have hid : homotopyCofiber.fstX f k (k + 1) rfl ≫
        homotopyCofiber.inlX f (k + 1) k rfl +
        homotopyCofiber.sndX f k ≫ homotopyCofiber.inrX f k =
        𝟙 ((CochainComplex.mappingCone f).X k) := by
      apply homotopyCofiber.ext_to_X f k (k + 1) rfl
      · simp only [Preadditive.add_comp, Category.assoc,
          homotopyCofiber.inlX_fstX, homotopyCofiber.inrX_fstX,
          Category.comp_id, comp_zero, add_zero, Category.id_comp]
        rfl
      · simp only [Preadditive.add_comp, Category.assoc,
          homotopyCofiber.inlX_sndX, homotopyCofiber.inrX_sndX,
          Category.comp_id, comp_zero, zero_add, Category.id_comp]
        rfl
    exact congrArg (fun g => g.hom x) hid
  right_inv x := by
    apply Prod.ext
    · have h₁ := congrArg (fun g => g.hom x.1)
        (homotopyCofiber.inlX_fstX f (k + 1) k rfl)
      have h₂ := congrArg (fun g => g.hom x.2)
        (homotopyCofiber.inrX_fstX f k (k + 1) rfl)
      dsimp only
      rw [map_add]
      exact congrArg₂ (· + ·) h₁ h₂ |>.trans (add_zero _)
    · have h₁ := congrArg (fun g => g.hom x.1)
        (homotopyCofiber.inlX_sndX f (k + 1) k rfl)
      have h₂ := congrArg (fun g => g.hom x.2)
        (homotopyCofiber.inrX_sndX f k)
      dsimp only
      rw [map_add]
      exact congrArg₂ (· + ·) h₁ h₂ |>.trans (zero_add _)
  map_add' x y := by simp only [map_add, Prod.mk_add_mk]
  map_smul' r x := by simp only [map_smul, Prod.smul_mk, RingHom.id_apply]

theorem serreConeCoordinates_d_fst (k : ℤ)
    (x : (CochainComplex.mappingCone f).X k) :
    (serreConeCoordinates f (k + 1)
      (((CochainComplex.mappingCone f).d k (k + 1)).hom x)).1 =
      -(K.d (k + 1) (k + 1 + 1)).hom (serreConeCoordinates f k x).1 := by
  have h := congrArg (fun g => g.hom x)
    (homotopyCofiber.d_fstX f k (k + 1) (k + 1 + 1) rfl rfl)
  simpa only [serreConeCoordinates, ModuleCat.hom_comp, ModuleCat.hom_neg,
    LinearMap.comp_apply, LinearMap.neg_apply, map_neg] using h

theorem serreConeCoordinates_d_snd (k : ℤ)
    (x : (CochainComplex.mappingCone f).X k) :
    (serreConeCoordinates f (k + 1)
      (((CochainComplex.mappingCone f).d k (k + 1)).hom x)).2 =
      (f.f (k + 1)).hom (serreConeCoordinates f k x).1 +
        (L.d k (k + 1)).hom (serreConeCoordinates f k x).2 := by
  have h := congrArg (fun g => g.hom x)
    (homotopyCofiber.d_sndX f k (k + 1) rfl)
  simpa only [serreConeCoordinates, ModuleCat.hom_comp, ModuleCat.hom_add,
    LinearMap.comp_apply, LinearMap.add_apply] using h

end ConeCoordinates

/-- The existing distinguished mapping-cone triangle detects quasi-isomorphisms. -/
theorem serreMappingCone_acyclic_iff_quasiIso
    {A : Type*} [Category* A] [Abelian A]
    {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (CochainComplex.mappingCone f).Acyclic ↔ QuasiIso f := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
  change (HomotopyCategory.subcategoryAcyclic A)
    (CochainComplex.mappingCone.triangleh f).obj₃ ↔ QuasiIso f
  rw [← (HomotopyCategory.subcategoryAcyclic A).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)]
  rw [← HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
  change HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f) ↔ QuasiIso f
  rw [HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomologicalComplex.mem_quasiIso_iff]

variable (R : Type) [CommRing R] (N : ℕ)

/-- The actual row map, prior to its total-degree shift. -/
def serreCechRowMap {J J' : CochainComplex (space R N).Modules ℤ}
    (f : J ⟶ J') (p : ℕ) : serreCechRow R N J p ⟶ serreCechRow R N J' p :=
  ((serreCechRowFunctor R N p).mapHomologicalComplex (ComplexShape.up ℤ)).map f

/-- The row shifted to total degree m+p, with the original coefficient map. -/
def serreCechDiagonalRowMap {J J' : CochainComplex (space R N).Modules ℤ}
    (f : J ⟶ J') (p : Fin (N + 1)) :
    serreCechDiagonalRow R N J p ⟶ serreCechDiagonalRow R N J' p :=
  (CochainComplex.shiftFunctor (ModuleCat R) (-(p : ℤ))).map
    (serreCechRowMap R N f p.val)

/-- The actual diagonal cone contains the signed row differentials and the
unchanged row map. -/
def serreCechDiagonalCone {J J' : CochainComplex (space R N).Modules ℤ}
    (f : J ⟶ J') (p : Fin (N + 1)) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.mappingCone (serreCechDiagonalRowMap R N f p)

/-- Extract one Cech coordinate of the actual mapping cone of Tot(f). -/
def serreCechConeProjection {J J' : CochainComplex (space R N).Modules ℤ}
    (f : J ⟶ J') (p : Fin (N + 1)) (k : ℤ) :
    (CochainComplex.mappingCone (serreCechTotalMap R N f)).X k →ₗ[R]
      (serreCechDiagonalCone R N f p).X k :=
  (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k).symm.toLinearMap.comp
    ((LinearMap.prodMap (serreCechComponentProjection R N J (k + 1) p).hom
      (serreCechComponentProjection R N J' k p).hom).comp
        (serreConeCoordinates (serreCechTotalMap R N f) k).toLinearMap)

/-- Insert a genuine diagonal cone element into the original total cone. -/
def serreCechConeInclusion {J J' : CochainComplex (space R N).Modules ℤ}
    (f : J ⟶ J') (p : Fin (N + 1)) (k : ℤ) :
    (serreCechDiagonalCone R N f p).X k →ₗ[R]
      (CochainComplex.mappingCone (serreCechTotalMap R N f)).X k :=
  (serreConeCoordinates (serreCechTotalMap R N f) k).symm.toLinearMap.comp
    ((LinearMap.prodMap (serreCechComponentInclusion R N J (k + 1) p).hom
      (serreCechComponentInclusion R N J' k p).hom).comp
        (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k).toLinearMap)

theorem serreCechConeProjection_coordinates
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (p : Fin (N + 1)) (k : ℤ)
    (x : (CochainComplex.mappingCone (serreCechTotalMap R N f)).X k) :
    serreConeCoordinates (serreCechDiagonalRowMap R N f p) k
      (serreCechConeProjection R N f p k x) =
      ((serreCechComponentProjection R N J (k + 1) p).hom
        (serreConeCoordinates (serreCechTotalMap R N f) k x).1,
       (serreCechComponentProjection R N J' k p).hom
        (serreConeCoordinates (serreCechTotalMap R N f) k x).2) :=
  (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k).apply_symm_apply _

theorem serreCechConeInclusion_coordinates
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (p : Fin (N + 1)) (k : ℤ) (x : (serreCechDiagonalCone R N f p).X k) :
    serreConeCoordinates (serreCechTotalMap R N f) k
      (serreCechConeInclusion R N f p k x) =
      ((serreCechComponentInclusion R N J (k + 1) p).hom
        (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k x).1,
       (serreCechComponentInclusion R N J' k p).hom
        (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k x).2) :=
  (serreConeCoordinates (serreCechTotalMap R N f) k).apply_symm_apply _

theorem serreCechConeProjection_inclusion_self
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (p : Fin (N + 1)) (k : ℤ) (x : (serreCechDiagonalCone R N f p).X k) :
    serreCechConeProjection R N f p k (serreCechConeInclusion R N f p k x) = x := by
  apply (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k).injective
  rw [serreCechConeProjection_coordinates, serreCechConeInclusion_coordinates]
  apply Prod.ext
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k x).1)
      (serreCechComponentInclusion_projection_self R N J (k + 1) p)
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k x).2)
      (serreCechComponentInclusion_projection_self R N J' k p)

theorem serreCechConeProjection_inclusion_ne
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (p q : Fin (N + 1)) (hpq : p ≠ q) (k : ℤ)
    (x : (serreCechDiagonalCone R N f q).X k) :
    serreCechConeProjection R N f p k (serreCechConeInclusion R N f q k x) = 0 := by
  apply (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k).injective
  rw [serreCechConeProjection_coordinates, serreCechConeInclusion_coordinates, map_zero]
  apply Prod.ext
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (serreCechDiagonalRowMap R N f q) k x).1)
      (serreCechComponentInclusion_projection_ne R N J (k + 1) q p hpq.symm)
  · exact congrArg (fun g => g.hom
      (serreConeCoordinates (serreCechDiagonalRowMap R N f q) k x).2)
      (serreCechComponentInclusion_projection_ne R N J' k q p hpq.symm)

theorem serreCechConeProjection_eq_zero
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (k : ℤ) (x : (CochainComplex.mappingCone (serreCechTotalMap R N f)).X k)
    (hx : ∀ p, serreCechConeProjection R N f p k x = 0) : x = 0 := by
  apply (serreConeCoordinates (serreCechTotalMap R N f) k).injective
  rw [map_zero]
  have hcoord (p : Fin (N + 1)) := congrArg
    (serreConeCoordinates (serreCechDiagonalRowMap R N f p) k) (hx p)
  simp only [serreCechConeProjection_coordinates, map_zero] at hcoord
  apply Prod.ext
  · apply (serreCechTotalComponentsEquiv R N J (k + 1)).injective
    funext p
    change (serreCechComponentProjection R N J (k + 1) p).hom _ =
      (serreCechComponentProjection R N J (k + 1) p).hom 0
    rw [map_zero]
    exact congrArg Prod.fst (hcoord p)
  · apply (serreCechTotalComponentsEquiv R N J' k).injective
    funext p
    change (serreCechComponentProjection R N J' k p).hom _ =
      (serreCechComponentProjection R N J' k p).hom 0
    rw [map_zero]
    exact congrArg Prod.snd (hcoord p)

/-- Killing lower original Cech coordinates leaves exactly the actual diagonal
cone differential, including its unchanged off-diagonal coefficient map. -/
theorem serreCechConeProjection_d_of_lower_zero
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (p : Fin (N + 1)) (k : ℤ)
    (x : (CochainComplex.mappingCone (serreCechTotalMap R N f)).X k)
    (hx : ∀ j : Fin (N + 1), j.val < p.val →
      serreCechConeProjection R N f j k x = 0) :
    serreCechConeProjection R N f p (k + 1)
      (((CochainComplex.mappingCone (serreCechTotalMap R N f)).d k (k + 1)).hom x) =
      ((serreCechDiagonalCone R N f p).d k (k + 1)).hom
        (serreCechConeProjection R N f p k x) := by
  have hcoordinates (j : Fin (N + 1)) (hj : j.val < p.val) :=
    congrArg (serreConeCoordinates (serreCechDiagonalRowMap R N f j) k) (hx j hj)
  simp only [serreCechConeProjection_coordinates, map_zero] at hcoordinates
  have hleft : ∀ j : Fin (N + 1), j.val < p.val →
      (serreCechComponentProjection R N J (k + 1) j).hom
        (serreConeCoordinates (serreCechTotalMap R N f) k x).1 = 0 :=
    fun j hj => congrArg Prod.fst (hcoordinates j hj)
  have hright : ∀ j : Fin (N + 1), j.val < p.val →
      (serreCechComponentProjection R N J' k j).hom
        (serreConeCoordinates (serreCechTotalMap R N f) k x).2 = 0 :=
    fun j hj => congrArg Prod.snd (hcoordinates j hj)
  have hcoord := serreCechConeProjection_coordinates R N f p k x
  have hcoord₀ := congrArg Prod.fst hcoord
  have hcoord₁ := congrArg Prod.snd hcoord
  apply (serreConeCoordinates (serreCechDiagonalRowMap R N f p) (k + 1)).injective
  rw [serreCechConeProjection_coordinates]
  dsimp only [serreCechDiagonalCone]
  apply Prod.ext
  · change (serreCechComponentProjection R N J ((k + 1) + 1) p).hom
        (serreConeCoordinates (serreCechTotalMap R N f) (k + 1)
          (((CochainComplex.mappingCone (serreCechTotalMap R N f)).d k (k + 1)).hom x)).1 = _
    rw [serreConeCoordinates_d_fst, map_neg, serreConeCoordinates_d_fst]
    have hdiag := (congrArg
      ((serreCechDiagonalRow R N J p).d (k + 1) (k + 1 + 1)).hom hcoord₀).trans
      (serreCechDiagonalRow_d_apply R N J p (k + 1) _)
    exact congrArg Neg.neg
      ((serreCechTotal_d_projection_of_lower_zero R N J (k + 1) p
        (serreConeCoordinates (serreCechTotalMap R N f) k x).1 hleft).trans hdiag.symm)
  · change (serreCechComponentProjection R N J' (k + 1) p).hom
        (serreConeCoordinates (serreCechTotalMap R N f) (k + 1)
          (((CochainComplex.mappingCone (serreCechTotalMap R N f)).d k (k + 1)).hom x)).2 = _
    rw [serreConeCoordinates_d_snd, map_add, serreConeCoordinates_d_snd]
    have hmap := congrArg (fun g => g.hom
      (serreConeCoordinates (serreCechTotalMap R N f) k x).1)
      (serreCechTotalMap_projection R N f (k + 1) p)
    have hmap' : (serreCechComponentProjection R N J' (k + 1) p).hom
        (((serreCechTotalMap R N f).f (k + 1)).hom
          (serreConeCoordinates (serreCechTotalMap R N f) k x).1) =
      ((serreCechDiagonalRowMap R N f p).f (k + 1)).hom
        ((serreCechComponentProjection R N J (k + 1) p).hom
          (serreConeCoordinates (serreCechTotalMap R N f) k x).1) := hmap
    have hdiag := (congrArg ((serreCechDiagonalRow R N J' p).d k (k + 1)).hom
      hcoord₁).trans (serreCechDiagonalRow_d_apply R N J' p k _)
    exact congrArg₂ (· + ·)
      (hmap'.trans (congrArg ((serreCechDiagonalRowMap R N f p).f (k + 1)).hom hcoord₀).symm)
      ((serreCechTotal_d_projection_of_lower_zero R N J' k p
        (serreConeCoordinates (serreCechTotalMap R N f) k x).2 hright).trans hdiag.symm)

/-- Quasi-isomorphisms of the actual Cech rows give a quasi-isomorphism of the
genuine total map, through its actual finite-filtered mapping cone. -/
theorem serreCechTotalMap_quasiIso_of_rows
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (hrows : ∀ p : Fin (N + 1), QuasiIso (serreCechRowMap R N f p.val)) :
    QuasiIso (serreCechTotalMap R N f) := by
  apply (serreMappingCone_acyclic_iff_quasiIso _).1
  apply serreFiniteCech_acyclic
    (CochainComplex.mappingCone (serreCechTotalMap R N f)) N
    (serreCechDiagonalCone R N f)
    (serreCechConeProjection R N f) (serreCechConeInclusion R N f)
  · exact serreCechConeProjection_inclusion_self R N f
  · exact serreCechConeProjection_inclusion_ne R N f
  · exact serreCechConeProjection_eq_zero R N f
  · intro p k l x hx
    by_cases hkl : k + 1 = l
    · subst l
      exact serreCechConeProjection_d_of_lower_zero R N f p k x hx
    · rw [(CochainComplex.mappingCone (serreCechTotalMap R N f)).shape k l hkl,
        (serreCechDiagonalCone R N f p).shape k l hkl]
      simp
  · intro p
    apply (serreMappingCone_acyclic_iff_quasiIso _).2
    exact (CochainComplex.quasiIso_shift_iff (serreCechRowMap R N f p.val)
      (-(p : ℤ))).2 (hrows p)

/-- Additivity gives the existing actual mapping-cone comparison. Only the
specified image map is assumed to be a quasi-isomorphism. -/
theorem serreMappedCone_acyclic_of_quasiIso
    {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (E : A ⥤ B) [E.Additive] {K L : CochainComplex A ℤ} (f : K ⟶ L)
    (hf : QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone f)).Acyclic := by
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso f E
  have hcone := (serreMappingCone_acyclic_iff_quasiIso _).2 hf
  intro k
  exact (quasiIsoAt_iff_exactAt' e.hom k (hcone k)).1
    (by infer_instance)

/-- Literal module-sheaf evaluation is additive; this pins the nominal scheme
category without asserting that evaluation preserves cokernels or homology. -/
local instance {Y : Scheme.{0}} (V : Y.Opens) :
    Functor.Additive (C := Y.Modules)
      (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)) where
  map_add := rfl

local instance {Y : Scheme.{0}} (V : Y.Opens) :
    (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).Additive where
  map_add := rfl

local instance {Y : Scheme.{0}} (V : Y.Opens) :
    Functor.PreservesZeroMorphisms (C := Y.Modules)
      (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)) where
  map_zero _ _ := rfl

local instance {Y : Scheme.{0}} (V : Y.Opens) :
    (SheafOfModules.evaluation.{0} Y.ringCatSheaf (op V)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- Actual quasi-isomorphisms on the nonempty standard intersections give a
quasi-isomorphism in every original Cech row. -/
theorem serreCechRowMap_quasiIso_of_evaluation
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J') (p : ℕ)
    (heval : ∀ (I : Finset (Fin (N + 1))), I.Nonempty →
      QuasiIso (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf
        (op (stdInter R N I))).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    QuasiIso (serreCechRowMap R N f p) := by
  apply (serreMappingCone_acyclic_iff_quasiIso _).1
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso f (serreCechRowFunctor R N p)
  have hrow : (serreCechRow R N (CochainComplex.mappingCone f) p).Acyclic := by
    apply serreCechRow_acyclic_of_sections R N
    intro I hI k x hx
    let E := SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op (stdInter R N I))
    have hE := serreMappedCone_acyclic_of_quasiIso E f (heval I hI)
    have hk := hE k
    rw [(((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone f))).exactAt_iff'
      (k - 1) k (k + 1) (by simp) (by simp)] at hk
    exact (ShortComplex.moduleCat_exact_iff _).1 hk x hx
  intro k
  exact (quasiIsoAt_iff_exactAt e.hom k (hrow k)).1
    (by infer_instance)

/-- The concrete finite-cover total preserves these explicitly evaluated
quasi-isomorphisms. Every original sheaf column and coefficient map remains. -/
theorem serreCechTotalMap_quasiIso_of_evaluation
    {J J' : CochainComplex (space R N).Modules ℤ} (f : J ⟶ J')
    (heval : ∀ (I : Finset (Fin (N + 1))), I.Nonempty →
      QuasiIso (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf
        (op (stdInter R N I))).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    QuasiIso (serreCechTotalMap R N f) :=
  serreCechTotalMap_quasiIso_of_rows R N f
    (fun p => serreCechRowMap_quasiIso_of_evaluation R N f p.val heval)

section Arithmetic

open NumberField ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

section Presented

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

include hL in
/-- The actual totalized canonical inclusion is a quasi-isomorphism. -/
theorem s3bSerreCechTruncationι_quasiIso :
    QuasiIso (serreCechTotalMap (𝓞 K) C.dimension (s3bSerreTruncationι C L)) := by
  have actualResult := serreCechTotalMap_quasiIso_of_evaluation (𝓞 K) C.dimension
    (s3bSerreTruncationι C L)
    (s3bSerreTruncationι_stdInter_quasiIso C L hL)
  exact actualResult

/-- The actual totalized geometric Serre projection is a quasi-isomorphism.
Its coefficient map remains the independently constructed original projection. -/
theorem s3bSerreCechTruncationToSingle_quasiIso :
    QuasiIso (serreCechTotalMap (𝓞 K) C.dimension
      (s3bSerreTruncationToSingle C L hL)) := by
  have actualResult := serreCechTotalMap_quasiIso_of_evaluation (𝓞 K) C.dimension
    (s3bSerreTruncationToSingle C L hL)
    (s3bSerreTruncationToSingle_stdInter_quasiIso C L hL)
  exact actualResult

end Presented

/-- Arithmetic endpoint for the genuine totalized left arrow, deriving finite
presentation from the supplied original line frames. -/
theorem arithmeticS3BSerreCechTruncationι_quasiIso :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    QuasiIso (serreCechTotalMap (𝓞 K) C.dimension
      (arithmeticS3BSerreTruncationι C L hL)) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreCechTruncationι_quasiIso C L hL

/-- Arithmetic endpoint for the original geometric projection, including
codimension zero and all retained resolution columns. -/
theorem arithmeticS3BSerreCechTruncationToSingle_quasiIso :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    QuasiIso (serreCechTotalMap (𝓞 K) C.dimension
      (arithmeticS3BSerreTruncationToSingle C L hL)) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreCechTruncationToSingle_quasiIso C L hL

end Arithmetic

end ArithCoh.SerreLambda
