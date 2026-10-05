module

public import RequestProject.SerreLambda.CommonTwistTotalIso
public import RequestProject.SerreLambda.CommonTwistSheafAugmentation
public import RequestProject.PNSerreDuality.S3BCycleCorrection

/-! The genuine common Laurent augmentation is the actual sheaf-total
augmentation in the explicit original coordinates. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

/-- Translation by zero is the original extension convention. -/
theorem commonTwistTotal_embeddingUpIntGE_zero :
    ComplexShape.embeddingUpIntGE 0 = ComplexShape.embeddingUpNat := by
  unfold ComplexShape.embeddingUpIntGE ComplexShape.embeddingUpNat ComplexShape.Embedding.mk'
  congr 1
  funext n
  exact zero_add (n : ℤ)

/-- Changing an equal extension descriptor leaves the actual retained
coordinate map unchanged. -/
theorem commonTwistTotal_extendTransport {R : Type} [CommRing R]
    (C : CochainComplex (ModuleCat R) ℕ)
    (e e' : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ)) (he : e = e')
    (q : ℕ) (k : ℤ) (hq : e.f q = k) (hq' : e'.f q = k) :
    (eqToIso (congrArg (fun a => C.extend a) he)).hom.f k ≫
      (C.extendXIso e' hq').hom = (C.extendXIso e hq).hom := by
  subst he
  simp

variable (R : Type) [CommRing R] (N : ℕ)

/-- Row coordinates commute with the literal retained-degree restriction map. -/
theorem commonTwistTotal_rowCoordinate
    (K : HomologicalComplex₂ (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (c : ℤ) (hrow : ∀ p m : ℤ, m ≠ c → IsZero ((K.X p).X m))
    (q : ℕ) (k : ℤ) (hk : c + (q : ℤ) = k) :
    ((K.total (ComplexShape.up ℤ)).restrictionXIso
      (ComplexShape.embeddingUpIntGE c) hk).inv ≫
        (SerreCechSingleAux.rowXIso K c hrow (q : ℤ)).hom =
      SerreCechTotalCoordinates.projection K k (q : ℤ) ≫
        (K.XXIsoOfEq _ _ _ (rfl : (q : ℤ) = (q : ℤ))
          (show k - (q : ℤ) = c by omega)).hom := by
  subst k
  simp only [HomologicalComplex.restrictionXIso, eqToIso_refl, Iso.refl_inv,
    SerreCechSingleAux.rowXIso]
  exact CategoryTheory.Category.id_comp _

/-- The original natural-degree Cech coordinates commute with an equal
sheaf index, without unfolding the sheaf or its section construction. -/
theorem commonTwistTotal_CechIndexTransport
    (J : CochainComplex (space R N).Modules ℤ)
    (q : ℕ) (a b : ℤ) (hab : a = b) :
    (((serreCechBicomplexFunctor R N).obj J).XXIsoOfEq _ _ _
      (rfl : (q : ℤ) = (q : ℤ)) hab).hom ≫
      (((serreSheafCechFunctor R N).obj (J.X b)).extendXIso
        ComplexShape.embeddingUpNat (i := q) rfl).hom =
    (((serreSheafCechFunctor R N).obj (J.X a)).extendXIso
      ComplexShape.embeddingUpNat (i := q) rfl).hom ≫
      (((serreSheafCechFunctor R N).map (J.XIsoOfEq hab).hom).f q) := by
  subst b
  simp only [HomologicalComplex₂.XXIsoOfEq_rfl, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom]
  have hid := congrArg
    (fun u : (serreSheafCechFunctor R N).obj (J.X a) ⟶
      (serreSheafCechFunctor R N).obj (J.X a) => u.f q)
    ((serreSheafCechFunctor R N).map_id (J.X a))
  change ((serreSheafCechFunctor R N).map (𝟙 (J.X a))).f q =
    𝟙 (((serreSheafCechFunctor R N).obj (J.X a)).X q) at hid
  exact (CategoryTheory.Category.id_comp _).trans
    ((congrArg (fun u =>
      (((serreSheafCechFunctor R N).obj (J.X a)).extendXIso
        ComplexShape.embeddingUpNat (i := q) rfl).hom ≫ u) hid).trans
      (CategoryTheory.Category.comp_id _)).symm

/-- The accepted single-row total iso, with the zero translation identified
with the original integer-graded sheaf Cech complex. -/
def commonTwistTotalSingleIso (H : (space R N).Modules) :
    serreCechTotal R N (serreCechSingleSheaf R N H 0) ≅
      sheafCechComplexZ (baseAction (pnBase R N) H) (pnSys R N) :=
  serreCechSingleIso R N H 0 ≪≫ eqToIso
    (congrArg (fun e =>
      (sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N)).extend e)
        commonTwistTotal_embeddingUpIntGE_zero)

/-- The single-row total reads the original zero sheaf column with no sign. -/
theorem commonTwistTotalSingleIso_coordinates (H : (space R N).Modules)
    [H.IsFinitePresentation] (q : ℕ) (hq : q < N + 1)
    (x : (serreCechTotal R N (serreCechSingleSheaf R N H 0)).X (q : ℤ)) :
    s3bResolvedCoordinates R N H q q rfl
      (((commonTwistTotalSingleIso R N H).hom.f q).hom x) =
      moduleCechLinearMap
        (((serreCechSingleSheaf R N H 0).XIsoOfEq (show (q : ℤ) - q = 0 by simp)).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 H).hom) q
        ((serreCechComponentProjection R N (serreCechSingleSheaf R N H 0)
          q ⟨q, hq⟩).hom x) := by
  have hq0 : (ComplexShape.embeddingUpIntGE 0).f q = (q : ℤ) := by
    change (0 : ℤ) + (q : ℤ) = (q : ℤ)
    exact zero_add _
  have hs : (serreCechSingleIso R N H 0).hom.f (q : ℤ) =
      ((serreCechTotal R N (serreCechSingleSheaf R N H 0)).restrictionXIso
        (ComplexShape.embeddingUpIntGE 0) hq0).inv ≫
      (serreCechSingleRestrictionIso R N H 0).hom.f q ≫
      ((sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N)).extendXIso
        (ComplexShape.embeddingUpIntGE 0) hq0).inv :=
    (ComplexShape.embeddingUpIntGE 0).liftExtend_f
      (serreCechSingleRestrictionIso R N H 0).hom
      (SerreCechSingleAux.restrictionIso_hasLift 0
        (serreCechTotal R N (serreCechSingleSheaf R N H 0))
        (sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N))
        (serreCechSingle_total_isZero_lt R N H 0)
        (serreCechSingleRestrictionIso R N H 0)) hq0
  have ht := commonTwistTotal_extendTransport
    (sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N))
    (ComplexShape.embeddingUpIntGE 0) ComplexShape.embeddingUpNat
    commonTwistTotal_embeddingUpIntGE_zero q (q : ℤ) hq0 rfl
  change (((commonTwistTotalSingleIso R N H).hom.f q ≫
    ((sheafCechComplex (baseAction (pnBase R N) H) (pnSys R N)).extendXIso
      ComplexShape.embeddingUpNat rfl).hom).hom x) = _
  simp only [commonTwistTotalSingleIso, Iso.trans_hom, HomologicalComplex.comp_f,
    Category.assoc]
  rw [ht, hs]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [serreCechSingleRestrictionIso_hom_f]
  have hr := commonTwistTotal_rowCoordinate R
    ((serreCechBicomplexFunctor R N).obj (serreCechSingleSheaf R N H 0)) 0
    (serreCechSingle_bidegree_isZero R N H 0) q (q : ℤ) (zero_add _)
  change ((serreCechTotal R N (serreCechSingleSheaf R N H 0)).restrictionXIso
    (ComplexShape.embeddingUpIntGE 0) hq0).inv ≫
      (SerreCechSingleAux.rowXIso
        ((serreCechBicomplexFunctor R N).obj (serreCechSingleSheaf R N H 0)) 0
        (serreCechSingle_bidegree_isZero R N H 0) (q : ℤ)).hom = _ at hr
  rw [reassoc_of% hr]
  rw [reassoc_of% commonTwistTotal_CechIndexTransport R N
    (serreCechSingleSheaf R N H 0) q ((q : ℤ) - q) 0 (by simp)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, serreSheafCechFunctor_map_f]
  simpa only [serreCechComponentProjection, serreCechComponentIso,
    ModuleCat.hom_comp, LinearMap.comp_apply] using
    congrArg (fun t : actualModuleCochains
      ((serreCechSingleSheaf R N H 0).X ((q : ℤ) - q)) q →ₗ[R]
        actualModuleCochains H q => t
          ((serreCechComponentProjection R N (serreCechSingleSheaf R N H 0)
            q ⟨q, hq⟩).hom x))
      (moduleCechLinearMap_comp
        ((serreCechSingleSheaf R N H 0).XIsoOfEq (show (q : ℤ) - q = 0 by simp)).hom
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 H).hom q)

variable [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

/-- The actual sheaf augmentation in its original retained zero-column coordinates. -/
theorem commonTwistTotalSheafAugmentation_zero :
    (commonTwistTotalSheafAugmentation R N F G f).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).hom =
      ((commonTwistTotalSheafChain R N F G f).extendXIso
        ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by simp)).hom ≫
        commonTwistAugmentation R N F G f := by
  simp only [commonTwistTotalSheafAugmentation, HomologicalComplex.comp_f,
    HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingDownNat.f 0 = 0 by simp),
    HomologicalComplex.extendSingleIso_hom_f, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [commonTwistTotalSheafAugmentationNat, ChainComplex.toSingle₀Equiv_symm_apply_f_zero,
    ChainComplex.single₀, HomologicalComplex.singleObjXSelf]
  change ((commonTwistTotalSheafChain R N F G f).extendXIso
      ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by simp)).hom ≫
      commonTwistAugmentation R N F G f ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 F).hom =
    ((commonTwistTotalSheafChain R N F G f).extendXIso
      ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by simp)).hom ≫
      commonTwistAugmentation R N F G f
  simp only [ChainComplex.single₀ObjXSelf, Iso.refl_hom]
  exact congrArg (fun u : commonTwistTerm R N F G f 0 ⟶ F =>
    ((commonTwistTotalSheafChain R N F G f).extendXIso
      ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by simp)).hom ≫ u)
    (CategoryTheory.Category.comp_id (commonTwistAugmentation R N F G f))

/-- The integer augmentation induces exactly the original presentation on
actual Cech cochains in the retained sheaf column. -/
theorem commonTwistTotalSheafAugmentation_coordinates (q : ℕ) (j : ℤ) (hj : 0 = j)
    (c : actualModuleCochains ((commonTwistTotalSheafComplex R N F G f).X j) q) :
    moduleCechLinearMap
      (((serreCechSingleSheaf R N F 0).XIsoOfEq hj.symm).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).hom) q
      (moduleCechLinearMap ((commonTwistTotalSheafAugmentation R N F G f).f j) q c) =
      moduleCechLinearMap (commonTwistAugmentation R N F G f) q
        (commonTwistTotalSheafCechEquiv R N F G f 0 q j (by simpa using hj) c) := by
  subst j
  change ((moduleCechLinearMap
      (((serreCechSingleSheaf R N F 0).XIsoOfEq rfl).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F).hom) q).comp
      (moduleCechLinearMap ((commonTwistTotalSheafAugmentation R N F G f).f 0) q)) c = _
  rw [moduleCechLinearMap_comp]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]
  rw [commonTwistTotalSheafAugmentation_zero]
  rw [← moduleCechLinearMap_comp]
  rfl

/-- The actual augmented total chain map, before identification with the
already defined literal Laurent augmentation. -/
def commonTwistTotalGeometricAugmentation :
    commonTwistTotalCech R N F G f hN ⟶
      sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N) :=
  (commonTwistTotalIso R N F G f hN).hom ≫
    commonTwistSheafAugmentationTotal R N F G f ≫
      (commonTwistTotalSingleIso R N F).hom

/-- Exact affine evaluation proves the actual augmented chain map is a qiso. -/
theorem commonTwistTotalGeometricAugmentation_quasiIso :
    QuasiIso (commonTwistTotalGeometricAugmentation R N F G f hN) := by
  haveI := commonTwistSheafAugmentationTotal_quasiIso R N F G f
  unfold commonTwistTotalGeometricAugmentation
  infer_instance

/-- In every retained nonnegative degree the geometric augmentation reads
exactly the originally constructed common presentation, with coefficient +1. -/
theorem commonTwistTotalGeometricAugmentation_coordinates (q : ℕ) (hq : q < N + 1)
    (x : (commonTwistTotalCech R N F G f hN).X (q : ℤ)) :
    s3bResolvedCoordinates R N F q q rfl
      (((commonTwistTotalGeometricAugmentation R N F G f hN).f q).hom x) =
      commonTwistAugmentationNatLinear R N F G f hN q x := by
  change s3bResolvedCoordinates R N F q q rfl
    (((commonTwistTotalSingleIso R N F).hom.f q).hom
      (((commonTwistSheafAugmentationTotal R N F G f).f q).hom
        (((commonTwistTotalIso R N F G f hN).hom.f q).hom x))) = _
  rw [commonTwistTotalSingleIso_coordinates R N F q hq]
  have hp := congrArg (fun g => g.hom
      (((commonTwistTotalIso R N F G f hN).hom.f q).hom x))
    (serreCechTotalMap_projection R N (commonTwistTotalSheafAugmentation R N F G f)
      q ⟨q, hq⟩)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hp
  change moduleCechLinearMap _ q
    ((serreCechComponentProjection R N (serreCechSingleSheaf R N F 0) q ⟨q, hq⟩).hom
      (((serreCechTotalMap R N (commonTwistTotalSheafAugmentation R N F G f)).f q).hom
        (((commonTwistTotalIso R N F G f hN).hom.f q).hom x))) = _
  rw [hp, commonTwistTotalIso_projection]
  change moduleCechLinearMap _ q
    (moduleCechLinearMap ((commonTwistTotalSheafAugmentation R N F G f).f ((q : ℤ) - q)) q
      (commonTwistTotalToComponent R N F G f hN q ⟨q, hq⟩ x)) = _
  rw [commonTwistTotalSheafAugmentation_coordinates R N F G f q ((q : ℤ) - q) (by simp),
    commonTwistTotalSheafCechEquiv_toComponent R N F G f hN 0 q ⟨q, hq⟩ (by simp)]
  simp only [Nat.cast_zero, neg_zero, commonTwistTotalPrimalSign_zero_left,
    Units.val_one, one_smul] <;> rfl

/-- The geometric total augmentation is the frozen literal Laurent augmentation. -/
theorem commonTwistTotalGeometricAugmentation_eq :
    commonTwistTotalGeometricAugmentation R N F G f hN =
      commonTwistAugmentationCech R N F G f hN := by
  apply HomologicalComplex.hom_ext
  intro k
  by_cases hk : k < 0 ∨ (N : ℤ) < k
  · exact (s3bResolvedCech_isZero R N F k hk).eq_of_tgt _ _
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = (q : ℤ) := ⟨k.toNat, by omega⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (s3bResolvedCoordinates R N F q q rfl).injective
    rw [commonTwistTotalGeometricAugmentation_coordinates R N F G f hN q (by omega),
      commonTwistAugmentationCech_coordinates]

/-- The actual common Laurent augmentation is a quasi-isomorphism, with no
replacement map or quasi-isomorphism assumption. -/
theorem commonTwistAugmentationCech_quasiIso :
    QuasiIso (commonTwistAugmentationCech R N F G f hN) := by
  rw [← commonTwistTotalGeometricAugmentation_eq]
  exact commonTwistTotalGeometricAugmentation_quasiIso R N F G f hN

/-- Two-of-three now applies to the actual frozen common-left total map. -/
theorem commonTwistCechLeft_quasiIso : QuasiIso (commonTwistCechLeft R N F G f hN) := by
  haveI := s3bAugmentation_quasiIso R N F hN
  haveI : QuasiIso (commonTwistCechLeft R N F G f hN ≫ s3bAugmentation R N F hN) :=
    commonTwistAugmentationCech_quasiIso R N F G f hN
  exact quasiIso_of_comp_right (commonTwistCechLeft R N F G f hN) (s3bAugmentation R N F hN)

end ArithCoh.SerreLambda
