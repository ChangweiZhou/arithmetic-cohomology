import RequestProject.SerreLambda.CommonTwistDualAffineTarget
import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
import RequestProject.SerreLambda.CommonTwistDualTotalComparison
import RequestProject.PNSerreDuality.S3BDualColumnSign

/-! SOURCE ONLY / UNCOMPILED. The original common affine target, evaluated
on its original Ext class. This is the literal left-comparison cancellation
already used in the accepted right-square proof. The final two statements
specialize the actual q=0 total column; they do not normalize a point trace. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
local notation "R" => 𝓞 K
local notation "F" => (Scheme.Modules.pushforward C.embedding).obj L
local notation "G" => (Scheme.Modules.pushforward C.embedding).obj L'
local notation "u" => (Scheme.Modules.pushforward C.embedding).map f
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
  [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
local instance : IsClosedImmersion C.embedding := C.closed

/-- The common right roof carries an arbitrary affine homology class to
its prescribed original signed Ext section. No supplied square is used. -/
theorem originalCommonDualAffine_target_ext
    {V : (space R C.dimension).Opens} (d : SerreAffineFrameData C L hL V)
    (z : ((((SheafOfModules.evaluation (space R C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (commonTwistDualSheafComplex R C.dimension F G u)).homology
        C.codimension)) :
    (arithmeticCommonTwistDualAffineHomologyIso C L L' hL hL' f d).hom z =
      serreExtTargetSection C L hL d
        (commonTwistDualSectionExtEquiv R C.dimension F G u V d.affine
          d.index.2.1 d.omega C.codimension z) := by
  let E := SheafOfModules.evaluation (space R C.dimension).ringCatSheaf (op V)
  let l := (E.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (commonTwistDualSheafLeft R C.dimension F G u)
  letI := commonTwistDualSheafLeft_evaluation_quasiIso R C.dimension F G u
    V d.affine d.index.2.1 d.omega
  let e := asIso (homologyMap l C.codimension)
  let y := e.inv z
  have hy : homologyMap l C.codimension y = z :=
    ConcreteCategory.congr_hom e.inv_hom_id z
  have hx := commonTwistDualSheafLeft_homology_ext R C.dimension F G u
    V d.affine d.index.2.1 d.omega C.codimension y
  rw [hy] at hx
  change (s3bSerreAffineHomologyIso C L hL V d.affine).hom y = _
  rw [s3bSerreAffineHomologyIso_ext_normalization C L hL d, ← hx]

/-- The SAME coefficient, in the independently fixed target frame. The
signed equation adapter is already inside atlasLineTopExtCoordinate. -/
theorem originalCommonDualAffine_target_coordinate
    {V : (space R C.dimension).Opens} (d : SerreAffineFrameData C L hL V)
    (z : ((((SheafOfModules.evaluation (space R C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (commonTwistDualSheafComplex R C.dimension F G u)).homology
        C.codimension)) :
    (serreTargetCoordinates C L hL d.index).e (C.embedding ⁻¹ᵁ V) d.preimage_le
      ((arithmeticCommonTwistDualAffineHomologyIso C L L' hL hL' f d).hom z) =
    affineQuotientEquiv (C.embedding.app V) (C.embedding.app_surjective V d.affine)
      (atlasLineTopExtCoordinate C.embedding L C.regularImmersion d.index.1
        (lineInverseOriginalFrame L hL d.index.2.2) d.affine d.equations d.line
        d.index.2.1 d.omega
        (commonTwistDualSectionExtEquiv R C.dimension F G u V d.affine
          d.index.2.1 d.omega C.codimension z)) := by
  rw [originalCommonDualAffine_target_ext C L L' hL hL' f d]
  exact serreExtTargetSection_coordinate C L hL d _

/-- The actual raw Laurent common column at c contributes exactly its
retained s3bDualColumnSign, before singleton evaluation or localization. -/
theorem originalCommonDual_codimension_zeroColumn
    (z : (commonTwistDualTotalCech R C.dimension F G u C.dimension_pos).X
      (C.codimension : ℤ)) :
    commonTwistDualTotalSheafCechEquiv R C.dimension F G u C.codimension 0
      (C.codimension : ℤ) rfl
      ((serreCechComponentProjection R C.dimension
          (commonTwistDualTotalExtended R C.dimension F G u)
          (C.codimension : ℤ) ⟨0, Nat.zero_lt_succ _⟩).hom
        (((commonTwistDualTotalIso R C.dimension F G u C.dimension_pos).hom.f
          (C.codimension : ℤ)).hom z)) =
      (s3bDualColumnSign C.dimension C.codimension : ℤ) •
        commonTwistDualTotalColumnActual R C.dimension F G u C.dimension_pos
          C.codimension 0 (C.codimension : ℤ) (by simp) z := by
  simpa only [Nat.cast_zero, sub_zero, add_zero] using
    commonTwistDualTotalIso_normalization R C.dimension F G u C.dimension_pos
      C.codimension 0 (Nat.zero_lt_succ _) (C.codimension : ℤ) (by simp) z

/-- The relative-curve column exponent is computed, never supplied. -/
theorem originalCommonDual_codimension_sign (B : Type*) [Ring B] :
    ((s3bDualColumnSign C.dimension C.codimension : ℤ) : B) =
      (-1 : B) ^ (C.codimension * (C.codimension - 1) / 2) :=
  s3bDualColumnSign_codimension_cast B C.dimension C.codimension C.codimension_add_one

/-- The first cone summand at N has the opposite sign to the second at c.
This is the exact sign used when subtracting the original local primitive. -/
theorem originalCommonDual_successor_sign :
    (s3bDualColumnSign C.dimension (C.codimension+1) : ℤ) =
      -(s3bDualColumnSign C.dimension C.codimension : ℤ) := by
  rw [s3bDualColumnSign_succ]
  have h : (C.dimension : ℤ) - C.codimension = 1 := by
    have hc := C.codimension_add_one
    omega
  simp only [h, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul]

end ArithCoh.Faltings.RiemannRochConstruction
