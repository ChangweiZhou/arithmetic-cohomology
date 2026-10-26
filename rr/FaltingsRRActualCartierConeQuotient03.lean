import FaltingsRRCanonicalDualInsertionRow
import RequestProject.SerreLambda.CommonTwistSerreRoofNaturality
import RequestProject.DRR.Divisor.CurveInsertionSequence
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
SOURCE ONLY, UNCOMPILED. The particular original Cartier dual cone has an
actual quotient map, not a selected equivalence with a supported module.
Its right roof is the accepted strict original Serre projection square.
The quotient is the ORIGINAL restriction of arithmeticSerreTarget(C,I),
and its triangle boundary retains the original mapping-cone sign.

This does not assert point trace one. The point Koszul class still has to
be carried to this cone, and its image under THIS quotient map has to be
identified with the literal normalized df/f representative.
-/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open NumberField CochainComplex HomComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.DRR.Divisor
open ArithCoh.ClosedImmersion

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "I" => immersionIdealSheaf i
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "f" => immersionIdealInclusion i
local notation "c" => (C.codimension : ℤ)
local notation "PN" => space (𝓞 K) C.dimension
local instance : IsClosedImmersion C.embedding := C.closed

/-- The actual normalized dual Cartier row, in the original ambient space. -/
def originalCartierDualAmbientRow : ShortComplex (PN).Modules :=
  (canonicalDualInsertionRow C i hI hO).map (Scheme.Modules.pushforward C.embedding)

theorem originalCartierDualAmbientRow_shortExact :
    (originalCartierDualAmbientRow C i hI hO).ShortExact :=
  closedImmersion_pushforward_shortExact C.embedding _
    (canonicalDualInsertionRow_shortExact C i hI hO)

/-- The original row in its actual codimension, not an arbitrary shifted
dual and not a point specialization of the curve generator theorem. -/
def originalCartierDualSingleRow : ShortComplex (CochainComplex (PN).Modules ℤ) :=
  (originalCartierDualAmbientRow C i hI hO).map
    (HomologicalComplex.single (PN).Modules (ComplexShape.up ℤ) c)

theorem originalCartierDualSingleRow_shortExact :
    (originalCartierDualSingleRow C i hI hO).ShortExact :=
  (originalCartierDualAmbientRow_shortExact C i hI hO).map_of_exact
    (HomologicalComplex.single (PN).Modules (ComplexShape.up ℤ) c)

/-- This is the same truncation arrow as in the accepted original common
roof. Both endpoints still retain their actual sheaf complexes. -/
abbrev originalCartierDualSheafTruncationArrow :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  arithmeticCommonTwistSerreTruncationRight C I O hI hO f

/-- The STRICT original projection square, with the canonical Cartier-row
arrow literally as its receiver. No naturality or scalar is a premise. -/
theorem originalCartierDualSheafTruncation_square :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    originalCartierDualSheafTruncationArrow C i hI hO ≫
      arithmeticCommonTwistSerreToSingle C I O hI hO f =
    s3bSerreTruncationToSingle C O hO ≫
      (originalCartierDualSingleRow C i hI hO).f := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  exact arithmeticCommonTwistSerreToSingle_right C I O hI hO f

/-- The actual right cone roof BEFORE taking Cech totals. -/
def originalCartierDualSheafConeRight :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    mappingCone (originalCartierDualSheafTruncationArrow C i hI hO) ⟶
      mappingCone (originalCartierDualSingleRow C i hI hO).f :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  mappingCone.map (originalCartierDualSheafTruncationArrow C i hI hO)
    (originalCartierDualSingleRow C i hI hO).f
    (s3bSerreTruncationToSingle C O hO)
    (arithmeticCommonTwistSerreToSingle C I O hI hO f)
    (originalCartierDualSheafTruncation_square C i hI hO)

/-- The particular quotient map is the right cone roof followed by the
standard cokernel projection. Its supported target is fixed geometrically. -/
def originalCartierDualSheafConeQuotient :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    mappingCone (originalCartierDualSheafTruncationArrow C i hI hO) ⟶
      (originalCartierDualSingleRow C i hI hO).X₃ :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  originalCartierDualSheafConeRight C i hI hO ≫
    mappingCone.descShortComplex (originalCartierDualSingleRow C i hI hO)

/-- On the second cone summand the quotient is exactly the original
normalized projection followed by the original restriction map. -/
@[reassoc] theorem originalCartierDualSheafConeQuotient_inr :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    mappingCone.inr (originalCartierDualSheafTruncationArrow C i hI hO) ≫
      originalCartierDualSheafConeQuotient C i hI hO =
    arithmeticCommonTwistSerreToSingle C I O hI hO f ≫
      (originalCartierDualSingleRow C i hI hO).g := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  simp only [originalCartierDualSheafConeQuotient,
    originalCartierDualSheafConeRight, mappingCone.map,
    Category.assoc, mappingCone.inr_desc, mappingCone.inr_desc_assoc,
    mappingCone.inr_descShortComplex]

/-- The first summand is killed by the quotient. In particular no free
linear functional on the curve H1 is inserted into the supported map. -/
theorem originalCartierDualSheafConeQuotient_inl (n : ℤ) :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    (mappingCone.inl (originalCartierDualSheafTruncationArrow C i hI hO)).v
        (n + 1) n (by omega) ≫
      (originalCartierDualSheafConeQuotient C i hI hO).f n = 0 := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  simp [originalCartierDualSheafConeQuotient, originalCartierDualSheafConeRight,
    mappingCone.map, Category.assoc, Cochain.zero_cochain_comp_v]

/-- The point-to-curve boundary will be THIS literal triangle arrow.
The strict roof already intertwines it with the original Cartier row;
there is no new choice of connecting map or homotopy scalar. -/
@[reassoc] theorem originalCartierDualSheafConeRight_boundary :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    originalCartierDualSheafConeRight C i hI hO ≫
      (mappingCone.triangle (originalCartierDualSingleRow C i hI hO).f).mor₃ =
    (mappingCone.triangle (originalCartierDualSheafTruncationArrow C i hI hO)).mor₃ ≫
      (s3bSerreTruncationToSingle C O hO)⟦(1 : ℤ)⟧' := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  exact (mappingCone.triangleMap
    (originalCartierDualSheafTruncationArrow C i hI hO)
    (originalCartierDualSingleRow C i hI hO).f
    (s3bSerreTruncationToSingle C O hO)
    (arithmeticCommonTwistSerreToSingle C I O hI hO f)
    (originalCartierDualSheafTruncation_square C i hI hO)).comm₃.symm

/-- The single-row quotient map is an actual quasi-isomorphism, by the
original short exact Cartier row, before any totalization. -/
theorem originalCartierDualSingleConeQuotient_quasiIso :
    QuasiIso (mappingCone.descShortComplex
      (originalCartierDualSingleRow C i hI hO)) :=
  mappingCone.quasiIso_descShortComplex
    (originalCartierDualSingleRow_shortExact C i hI hO)

/-- Apply the unchanged Cech-total functor to the actual quotient map.
The target remains the single-row quotient total; its standard
serreCechSingleIso is the existing translation to original supported H0. -/
def originalCartierDualSheafConeQuotientTotal :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    serreCechTotal (𝓞 K) C.dimension
      (mappingCone (originalCartierDualSheafTruncationArrow C i hI hO)) ⟶
    serreCechTotal (𝓞 K) C.dimension
      (originalCartierDualSingleRow C i hI hO).X₃ :=
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  serreCechTotalMap (𝓞 K) C.dimension
    (originalCartierDualSheafConeQuotient C i hI hO)

/-- The quotient computation survives totalization as a STRICT equality. -/
@[reassoc] theorem originalCartierDualSheafConeQuotientTotal_inr :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    serreCechTotalMap (𝓞 K) C.dimension
      (mappingCone.inr (originalCartierDualSheafTruncationArrow C i hI hO)) ≫
      originalCartierDualSheafConeQuotientTotal C i hI hO =
    serreCechTotalMap (𝓞 K) C.dimension
      (arithmeticCommonTwistSerreToSingle C I O hI hO f) ≫
      serreCechTotalMap (𝓞 K) C.dimension
        (originalCartierDualSingleRow C i hI hO).g := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  change (serreCechTotalFunctor (𝓞 K) C.dimension).map _ ≫
      (serreCechTotalFunctor (𝓞 K) C.dimension).map _ = _
  rw [← Functor.map_comp, originalCartierDualSheafConeQuotient_inr,
    Functor.map_comp]
  rfl


/-- The actual Cartier quotient intertwines the literal cone boundary with
its ORIGINAL derived short-exact-row connecting map. This is the degree-one
attachment, not an appeal to degree-zero Ext source naturality. -/
@[reassoc] theorem originalCartierDualSheafConeQuotient_derived_boundary
    [HasDerivedCategory (PN).Modules] :
    letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
    letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
    DerivedCategory.Q.map (originalCartierDualSheafConeQuotient C i hI hO) ≫
      DerivedCategory.triangleOfSESδ
        (originalCartierDualSingleRow_shortExact C i hI hO) =
    DerivedCategory.Q.map
      (CochainComplex.mappingCone.triangle
        (originalCartierDualSheafTruncationArrow C i hI hO)).mor₃ ≫
      DerivedCategory.Q.map ((s3bSerreTruncationToSingle C O hO)⟦(1 : ℤ)⟧') ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
        (originalCartierDualSingleRow C i hI hO).X₁ := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
  let S := originalCartierDualSingleRow C i hI hO
  haveI : QuasiIso (CochainComplex.mappingCone.descShortComplex S) :=
    originalCartierDualSingleConeQuotient_quasiIso C i hI hO
  unfold originalCartierDualSheafConeQuotient
  rw [Functor.map_comp, DerivedCategory.triangleOfSESδ]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc,
    originalCartierDualSheafConeRight_boundary, Functor.map_comp, Category.assoc]

end ArithCoh.Faltings.RiemannRochConstruction
