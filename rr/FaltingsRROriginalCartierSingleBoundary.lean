import FaltingsRRActualCartierConeQuotient03
import FaltingsRRActualSmartTruncationConnecting
import RequestProject.SerreLambda.SerreCechSingleNaturality

/-!
SOURCE ONLY / UNCOMPILED. Readback of the ACTUAL original Cartier dual
single row. The target is translation through embeddingUpIntGE c, NOT a
formal cochain shift. Its Cech differential and its restriction arrow have
coefficient +1. In particular serreCechSingleIso contributes exponent 0,
not c, to the second adjoint identity.

The original ExtRes representative calculation is reused below with the
actual dual Cartier ambient row. No point trace, SecondTraceRow, or final
adjoint assertion is imported. This file does not assert a new comparison
between total(mappingCone f) and mappingCone(total f).
-/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField CochainComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.SheafCoh
open ArithCoh.ClosedImmersion ArithCoh ArithCoh.CechRes CategoryTheory.Abelian

/-- Reintroduce only the standard local sheaf instances used by the reused
ExtRes calculation; its donor deliberately does not export them. -/
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := _root_.Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt Z
local instance (Z : TopCat.{0}) : EnoughInjectives (Z.Sheaf AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives Z
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The total-complex functor on integer bicomplexes of modules is additive:
a total map is determined by its components, which are additive. -/
instance totalFunctor_additive_moduleCat_upInt (R : Type) [CommRing R] :
    (HomologicalComplex₂.totalFunctor (ModuleCat R) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).Additive where
  map_add {K L φ ψ} := by
    ext n : 1
    apply HomologicalComplex₂.total.hom_ext
    intro i₁ i₂ h
    simp [Preadditive.comp_add]

/-- Flipping integer bicomplexes of modules is additive. -/
instance flipFunctor_additive_moduleCat_upInt (R : Type) [CommRing R] :
    (HomologicalComplex₂.flipFunctor (ModuleCat R) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).Additive where
  map_add {K L φ ψ} := by
    ext i j : 2
    simp

instance serreCechTotalFunctor_additive (R : Type) [CommRing R] (N : ℕ) :
    (serreCechTotalFunctor R N).Additive := by
  unfold serreCechTotalFunctor serreCechBicomplexFunctor
  infer_instance

/- This private calculation is only used for the three fixed original row
objects below. It does not replace translation by a formal shift. -/
section RetainedCoordinates
variable {R : Type} [CommRing R] (N : ℕ)
  (H : (space R N).Modules) (c : ℤ)
local notation "T" => serreCechTotal R N (serreCechSingleSheaf R N H c)
local notation "A" => (serreSheafCechFunctor R N).obj H

private def singleBoundaryCoordinates (q : ℕ) : (T).X (c + (q : ℤ)) ⟶ (A).X q :=
  (serreCechSingleIso R N H c).hom.f (c + (q : ℤ)) ≫
    ((A).extendXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).hom

private theorem singleBoundaryCoordinates_eq (q : ℕ) :
    singleBoundaryCoordinates N H c q =
      ((T).restrictionXIso (ComplexShape.embeddingUpIntGE c) (i := q) rfl).inv ≫
        (SerreCechSingleAux.rowXIso
          ((serreCechBicomplexFunctor R N).obj (serreCechSingleSheaf R N H c)) c
          (serreCechSingle_bidegree_isZero R N H c) (q : ℤ)).hom ≫
        (((serreSheafCechFunctor R N).obj ((serreCechSingleSheaf R N H c).X c)).extendXIso
          ComplexShape.embeddingUpNat (i := q) rfl).hom ≫
        ((serreSheafCechFunctor R N).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c H).hom).f q := by
  unfold singleBoundaryCoordinates
  rw [serreCechSingleIso_hom_f, serreCechSingleRestrictionIso_hom_f]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]

private theorem singleBoundaryCoordinates_d (q : ℕ) :
    (T).d (c + (q : ℤ)) (c + ((q + 1 : ℕ) : ℤ)) ≫
        singleBoundaryCoordinates N H c (q + 1) =
      singleBoundaryCoordinates N H c q ≫ (A).d q (q + 1) := by
  unfold singleBoundaryCoordinates
  rw [← Category.assoc, ← (serreCechSingleIso R N H c).hom.comm]
  erw [(A).extend_d_eq (ComplexShape.embeddingUpIntGE c)
    (show (ComplexShape.embeddingUpIntGE c).f q = c + (q : ℤ) from rfl)
    (show (ComplexShape.embeddingUpIntGE c).f (q + 1) = c + ((q + 1 : ℕ) : ℤ) from rfl)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
end RetainedCoordinates

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "R" => 𝓞 K
local notation "c" => (C.codimension : ℤ)
local notation "S" => originalCartierDualAmbientRow C i hI hO
local notation "J" => originalCartierDualSingleRow C i hI hO

/-- The original dual row after the unchanged total functor. -/
def originalCartierDualSingleTotalRow : ShortComplex (CochainComplex (ModuleCat R) ℤ) :=
  (J).map (serreCechTotalFunctor R C.dimension)

/-- The SAME ambient row translated to c+q with its original differential. -/
def originalCartierDualTranslatedRow : ShortComplex (CochainComplex (ModuleCat R) ℤ) :=
  (S).map (serreSheafCechFunctor R C.dimension ⋙
    (ComplexShape.embeddingUpIntGE c).extendFunctor (ModuleCat R))

/-- Both original row arrows commute with the actual unsigned single-row
iso. The connecting map must be read through this iso, not a guessed shift. -/
def originalCartierDualSingleTotalRowIso :
    originalCartierDualSingleTotalRow C i hI hO ≅
      originalCartierDualTranslatedRow C i hI hO :=
  ShortComplex.isoMk
    (serreCechSingleIso R C.dimension (S).X₁ c)
    (serreCechSingleIso R C.dimension (S).X₂ c)
    (serreCechSingleIso R C.dimension (S).X₃ c)
    (by exact (serreCechSingleIso_naturality R C.dimension (S).f c).symm)
    (by exact (serreCechSingleIso_naturality R C.dimension (S).g c).symm)

/-- Original kernel retained coordinates, in every Cech degree. -/
def originalCartierDualKernelCoordinates (q : ℕ) :
    (originalCartierDualSingleTotalRow C i hI hO).X₁.X (c + (q : ℤ)) ⟶
      ((serreSheafCechFunctor R C.dimension).obj (S).X₁).X q :=
  singleBoundaryCoordinates C.dimension (S).X₁ c q

/-- Original supported quotient retained coordinates. -/
def originalCartierDualQuotientCoordinates (q : ℕ) :
    (originalCartierDualSingleTotalRow C i hI hO).X₃.X (c + (q : ℤ)) ⟶
      ((serreSheafCechFunctor R C.dimension).obj (S).X₃).X q :=
  singleBoundaryCoordinates C.dimension (S).X₃ c q

/-- Full original quotient normalization: literal row projection,
extension-coordinate iso, and single-object iso. There is no scalar. -/
theorem originalCartierDualQuotientCoordinates_eq (q : ℕ) :
    originalCartierDualQuotientCoordinates C i hI hO q =
      ((serreCechTotal R C.dimension (serreCechSingleSheaf R C.dimension (S).X₃ c)).restrictionXIso
        (ComplexShape.embeddingUpIntGE c) (i := q) rfl).inv ≫
        (SerreCechSingleAux.rowXIso
          ((serreCechBicomplexFunctor R C.dimension).obj
            (serreCechSingleSheaf R C.dimension (S).X₃ c)) c
          (serreCechSingle_bidegree_isZero R C.dimension (S).X₃ c) (q : ℤ)).hom ≫
        (((serreSheafCechFunctor R C.dimension).obj
          ((serreCechSingleSheaf R C.dimension (S).X₃ c).X c)).extendXIso
            ComplexShape.embeddingUpNat (i := q) rfl).hom ≫
        ((serreSheafCechFunctor R C.dimension).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) c (S).X₃).hom).f q :=
  singleBoundaryCoordinates_eq C.dimension (S).X₃ c q

/-- The actual boundary obstruction in kernel degrees c,c+1 has precisely
the original Cech differential, with coefficient +1, for every codimension. -/
theorem originalCartierDualKernelCoordinates_d (q : ℕ) :
    (originalCartierDualSingleTotalRow C i hI hO).X₁.d
        (c + (q : ℤ)) (c + ((q + 1 : ℕ) : ℤ)) ≫
      originalCartierDualKernelCoordinates C i hI hO (q + 1) =
    originalCartierDualKernelCoordinates C i hI hO q ≫
      ((serreSheafCechFunctor R C.dimension).obj (S).X₁).d q (q + 1) :=
  singleBoundaryCoordinates_d C.dimension (S).X₁ c q

/-- The actual supported quotient projection at translated degree c is
its original degree-zero section map. This is the seqG side of the second
adjoint identity before the already existing HR comparison. -/
theorem originalCartierDualQuotient_zero_square :
    (originalCartierDualSingleTotalRow C i hI hO).g.f (c + (0 : ℤ)) ≫
      originalCartierDualQuotientCoordinates C i hI hO 0 =
    singleBoundaryCoordinates C.dimension (S).X₂ c 0 ≫
      ((serreSheafCechFunctor R C.dimension).map (S).g).f 0 := by
  have hn := serreCechSingleIso_naturality R C.dimension (S).g c
  have hh := congrArg (fun u => u.f (c + (0 : ℤ))) hn
  change (serreCechTotalMap R C.dimension
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) c).map (S).g)).f (c + (0 : ℤ)) ≫
      (serreCechSingleIso R C.dimension (S).X₃ c).hom.f (c + (0 : ℤ)) =
    (serreCechSingleIso R C.dimension (S).X₂ c).hom.f (c + (0 : ℤ)) ≫
      (HomologicalComplex.extendMap ((serreSheafCechFunctor R C.dimension).map (S).g)
        (ComplexShape.embeddingUpIntGE c)).f (c + (0 : ℤ)) at hh
  unfold originalCartierDualQuotientCoordinates singleBoundaryCoordinates
  erw [← Category.assoc, hh,
    HomologicalComplex.extendMap_f _ _
      (show (ComplexShape.embeddingUpIntGE c).f 0 = c + (0 : ℤ) from rfl)]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

/- The next theorem reuses the already written PLUS connecting computation
for this original dual Cartier SES. It does not postulate a connecting sign. -/
local macro "originalPNRepresentative%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSmartTruncationConnecting
    `ArithCoh.Faltings.RiemannRochConstruction.originalPNConnectingRepresentative)

/-- The literal dual Cartier Cech lift represents the ORIGINAL Ext
connecting class with +1. Together with the preceding unsigned row iso,
the single-row translation contributes epsilon = 0. -/
theorem originalCartierDualPNConnectingRepresentative
    (q : ArithCoh.CechRes.K (pnSys R C.dimension) 0 ⟶
      (ArithCoh.TwistGeneration.moduleSheafToAb (space R C.dimension)).obj (S).X₃)
    (b : ArithCoh.CechRes.K (pnSys R C.dimension) 1 ⟶
      (ArithCoh.TwistGeneration.moduleSheafToAb (space R C.dimension)).obj (S).X₂)
    (a : ArithCoh.CechRes.K (pnSys R C.dimension) 2 ⟶
      (ArithCoh.TwistGeneration.moduleSheafToAb (space R C.dimension)).obj (S).X₁)
    (ha : dK (pnSys R C.dimension) 2 ≫ a = 0)
    (hab : a ≫ (ArithCoh.TwistGeneration.moduleSheafToAb (space R C.dimension)).map (S).f =
      dK (pnSys R C.dimension) 1 ≫ b)
    (hbq : b ≫ (ArithCoh.TwistGeneration.moduleSheafToAb (space R C.dimension)).map (S).g =
      dK (pnSys R C.dimension) 0 ≫ q) :
    ExtRes.extMap (ArithCoh.CechRes.K (pnSys R C.dimension))
      (dK (pnSys R C.dimension))
      (dK_dK (pnSys R C.dimension))
      (epi_π (pnSys R C.dimension) pnSys_cov) 0 a ha =
        (CategoryTheory.Abelian.Ext.mk₀ q).comp
          (ArithCoh.DRR.InsertionMaps.ProjectiveCech.abelianSequence_shortExact S
            (originalCartierDualAmbientRow_shortExact C i hI hO)).extClass (zero_add 1) := by
  exact originalPNRepresentative% C.toProjectiveFlatRelativeCurve _
    (ArithCoh.DRR.InsertionMaps.ProjectiveCech.abelianSequence_shortExact S
      (originalCartierDualAmbientRow_shortExact C i hI hO)) q b a ha hab hbq

end ArithCoh.Faltings.RiemannRochConstruction
