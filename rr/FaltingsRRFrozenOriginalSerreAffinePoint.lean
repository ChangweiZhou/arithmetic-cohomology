import FaltingsRRFrozenOriginalSerreAffineFrame
import FaltingsRROriginalCommonStalkTargetPoint
import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRROriginalCommonDualExtCoordinate
import FaltingsRRActualAmbientStalkCoefficientComparison
import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import RequestProject.SerreLambda.CommonTwistDualAffineComparison
import RequestProject.SerreLambda.AffineLineCoefficientFrames
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! PRIVATE SOURCE ONLY / UNCOMPILED. Evaluation of the existing original
signed affine Ext reconstruction at the actual point. Both the section and
its frame are the original Serre target, not a new residue-normalized map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (correction36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (correction36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (correction36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (correction36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))


open ArithCoh.Projective ArithCoh.PNSerre
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "V₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj (immersionIdealSheaf (E).ι)
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (E).cartier
local instance : (GO).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (locallyRankOne_unit C.X)
local notation "QA" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ)
local notation "HQ" => (Q).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl

local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra


open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
local notation "I" => immersionIdealSheaf (E).ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "GS" => (Scheme.Modules.pushforward C.embedding).obj SI
local notation "qπ" => (qj).val ≫ complexFibreι C₀ w.embedding
local notation "qA" => qπ ≫ C.embedding
local notation "Fibre" => GeometricComplexPointFibre (complexLine C₀ w.embedding SI) (qj).val
local notation "εB" => (Scheme.stalkClosedPointTo ((qj).val ≫ iσ)).hom
local notation "εT" => (εB).comp θ
local notation "ε₀" => (εT).comp ι₀
local notation "RS" => ModuleCat.restrictScalars εB
local notation "RT" => ModuleCat.restrictScalars θ
local notation "R₀F" => ModuleCat.restrictScalars ι₀


local notation "V" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk
local notation "d" => actualRRFrozenOriginalSerreAffineFrame C hregular hdim w p hp j k hk
local notation "VC" => C.embedding ⁻¹ᵁ V
local notation "Jᵥ" => RingHom.ker (C.embedding.app V).hom
local notation "eV" => (serreTargetCoordinates C I (E).cartier (d).index).e VC (d).preimage_le
local notation "ExtV" => Ext (ModuleCat.of Γ(P₀,V) Γ(GI,V))
  (ModuleCat.of Γ(P₀,V) Γ(omegaPN (𝓞 K) C.dimension,V)) C.codimension

private theorem frozenAffineTargetPoint_mem : ⊤ ≤ qπ ⁻¹ᵁ VC := by
  intro u hu
  have hu' : u = IsLocalRing.closedPoint (CommRingCat.of ℂ) := Subsingleton.elim _ _
  rw [hu']
  exact actualRRFrozenOriginalSerreAffineOpen_mem C hregular hdim w p hp j k hk

/-- The actual original target-section pullback, retaining pi then point. -/
def actualRRFrozenOriginalSerreAffinePointSection (s : Γ(SI,VC)) : Fibre :=
  (((Scheme.Modules.pullbackComp (qj).val (complexFibreι C₀ w.embedding)).inv.app SI).app ⊤)
    (canonicalPullbackSection qπ SI VC
      (frozenAffineTargetPoint_mem C hregular hdim w p hp j k hk) s)

/-- The arithmetic target's original unit frame, evaluated at the SAME
point. It is independent of a cohomology class or a residue value. -/
def actualRRFrozenOriginalSerreAffinePointFrame : Fibre :=
  actualRRFrozenOriginalSerreAffinePointSection C hregular hdim w p hp j k hk
    ((eV).symm 1)

/-- The scalar is the original quotient coordinate evaluated by the actual
curve point. No identification with the frozen Green generator is used here. -/
def actualRRFrozenOriginalSerreAffinePointCoordinate (x : ExtV) : ℂ :=
  canonicalSectionScalarMap qπ VC
    (frozenAffineTargetPoint_mem C hregular hdim w p hp j k hk)
      (affineQuotientEquiv (C.embedding.app V) (C.embedding.app_surjective V (d).affine)
        (atlasLineTopExtCoordinate C.embedding I C.regularImmersion (d).index.1
          (lineInverseOriginalFrame I (E).cartier (d).index.2.2) (d).affine (d).equations (d).line
          (d).index.2.1 (d).omega x))

/-- Existing signed affine Ext reconstruction, now evaluated on the exact
original point fibre. This is only linearity of the original frame and
canonical pullback unit; it supplies no normalization premise. -/
theorem actualRRFrozenOriginalSerreAffinePointSection_ext (x : ExtV) :
    actualRRFrozenOriginalSerreAffinePointSection C hregular hdim w p hp j k hk
      (serreExtTargetSection C I (E).cartier d x) =
    actualRRFrozenOriginalSerreAffinePointCoordinate C hregular hdim w p hp j k hk x •
      actualRRFrozenOriginalSerreAffinePointFrame C hregular hdim w p hp j k hk := by
  let a := affineQuotientEquiv (C.embedding.app V) (C.embedding.app_surjective V (d).affine)
    (atlasLineTopExtCoordinate C.embedding I C.regularImmersion (d).index.1
      (lineInverseOriginalFrame I (E).cartier (d).index.2.2) (d).affine (d).equations (d).line
      (d).index.2.1 (d).omega x)
  have hs : serreExtTargetSection C I (E).cartier d x = a • (eV).symm 1 := by
    apply (eV).injective
    rw [serreExtTargetSection_coordinate, map_smul, LinearEquiv.apply_symm_apply]
    exact (mul_one a).symm
  rw [hs]
  change (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    ((Scheme.Modules.pullbackComp (qj).val (complexFibreι C₀ w.embedding)).inv.app SI))
      ((canonicalPullbackSectionLinear qπ SI VC
        (frozenAffineTargetPoint_mem C hregular hdim w p hp j k hk))
          (a • (eV).symm 1))) = _
  rw [map_smul, map_smul]
  rfl

/-- The same affine coefficient, without a second signed-adjunction choice,
for the original common affine homology class. -/
theorem actualRRFrozenOriginalSerreAffinePointSection_common
    (z : ((((SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj DQ).homology C.codimension)) :
    actualRRFrozenOriginalSerreAffinePointSection C hregular hdim w p hp j k hk
      ((arithmeticCommonTwistDualAffineHomologyIso C I O (E).cartier
        (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι) d).hom z) =
    actualRRFrozenOriginalSerreAffinePointCoordinate C hregular hdim w p hp j k hk
      (commonTwistDualSectionExtEquiv (𝓞 K) C.dimension GI GO ιI V (d).affine
        (d).index.2.1 (d).omega C.codimension z) •
      actualRRFrozenOriginalSerreAffinePointFrame C hregular hdim w p hp j k hk := by
  rw [originalCommonDualAffine_target_ext C I O (E).cartier
    (locallyRankOne_unit C.X) (immersionIdealInclusion (E).ι) d]
  exact actualRRFrozenOriginalSerreAffinePointSection_ext C hregular hdim w p hp j k hk _

end ArithCoh.Faltings.RiemannRochConstruction
