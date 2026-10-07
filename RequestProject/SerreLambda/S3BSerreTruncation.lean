module

public import RequestProject.SerreLambda.S3BSerreHomology
public import RequestProject.SerreLambda.S3BSerreTruncationCore

/-! The canonical S3B smart-truncation span. Its right arrow is defined by
the actual geometric Serre cycle map, and its left arrow is the canonical
inclusion into the original all-column complex extended to the integers. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

section Presented

variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- The literal original all-column dual sheaf complex, extended by zero
from the natural numbers to the integers. -/
def s3bSerreExtendedDualComplex : CochainComplex (space (𝓞 K) C.dimension).Modules ℤ :=
  (s3bDualSheafComplex (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)).extend ComplexShape.embeddingUpNat

/-- Canonical smart truncation in the regular-immersion codimension. -/
def s3bSerreTruncation : CochainComplex (space (𝓞 K) C.dimension).Modules ℤ :=
  CochainComplex.truncLE (s3bSerreExtendedDualComplex C L) (C.codimension : ℤ)

/-- The left arrow of the canonical span is the actual truncation inclusion. -/
def s3bSerreTruncationι : s3bSerreTruncation C L ⟶ s3bSerreExtendedDualComplex C L :=
  CochainComplex.ιTruncLE (s3bSerreExtendedDualComplex C L) (C.codimension : ℤ)

/-- The independent geometric Serre target, concentrated in codimension. -/
def s3bSerreSingleComplex : CochainComplex (space (𝓞 K) C.dimension).Modules ℤ :=
  (HomologicalComplex.single (space (𝓞 K) C.dimension).Modules (.up ℤ)
    (C.codimension : ℤ)).obj
      ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL))

/-- The top component of the canonical inclusion, transported to the
literal original term, has zero actual outgoing differential. -/
theorem s3bSerreTruncation_top_comp :
    ((s3bSerreTruncationι C L).f (C.codimension : ℤ) ≫
      ((s3bDualSheafComplex (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)).extendXIso
          ComplexShape.embeddingUpNat (i := C.codimension) rfl).hom) ≫
      s3bDualSheafDifferential (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension = 0 :=
  serreNatTruncationTop_comp
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension (s3bDualSheafDifferential (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualSheafComplex_d (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)

/-- The literal outgoing-kernel lift of the actual canonical inclusion. -/
def s3bSerreTruncationCycleLift :
    (s3bSerreTruncation C L).X (C.codimension : ℤ) ⟶
      s3bDualCycleSheaf (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension :=
  serreNatTruncationCycles
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension (s3bDualSheafDifferential (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualSheafComplex_d (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)

/-- Projection to the original top term recovers the actual inclusion
component and the standard extension coordinate exactly. -/
@[reassoc]
theorem s3bSerreTruncationCycleLift_ι :
    s3bSerreTruncationCycleLift C L ≫
      kernel.ι (s3bDualSheafDifferential (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension) =
    (s3bSerreTruncationι C L).f (C.codimension : ℤ) ≫
      ((s3bDualSheafComplex (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)).extendXIso
          ComplexShape.embeddingUpNat (i := C.codimension) rfl).hom :=
  serreNatTruncationCycles_ι _ _ _ _

/-- The actual prescribed Serre projection annihilates the incoming
truncation differential; the proof retains codimension zero. -/
theorem s3bSerreTruncationCycleLift_incoming (i : ℤ)
    (hi : (ComplexShape.up ℤ).Rel i (C.codimension : ℤ)) :
    (s3bSerreTruncation C L).d i (C.codimension : ℤ) ≫
      (s3bSerreTruncationCycleLift C L ≫ s3bSerreCycleMap C L hL) = 0 :=
  serreNatTruncationCycles_comp_incoming
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension (s3bDualSheafDifferential (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualSheafComplex_d (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualIncomingBoundary_comp (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bSerreCycleMap C L hL) (s3bSerreBoundary_comp C L hL) i hi

/-- The right arrow of the canonical span is made from the original
geometric Serre cycle projection via `mkHomToSingle`. -/
def s3bSerreTruncationToSingle :
    s3bSerreTruncation C L ⟶ s3bSerreSingleComplex C L hL :=
  HomologicalComplex.mkHomToSingle
    (s3bSerreTruncationCycleLift C L ≫ s3bSerreCycleMap C L hL)
    (s3bSerreTruncationCycleLift_incoming C L hL)

/-- The top component is the actual geometric cycle projection after
the literal kernel lift, with only the standard single-object transport. -/
theorem s3bSerreTruncationToSingle_f_top :
    (s3bSerreTruncationToSingle C L hL).f (C.codimension : ℤ) ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) (C.codimension : ℤ)
        ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL))).hom =
      s3bSerreTruncationCycleLift C L ≫ s3bSerreCycleMap C L hL := by
  simp only [s3bSerreTruncationToSingle, HomologicalComplex.mkHomToSingle_f,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Presented

/-- Arithmetic left arrow, deriving finite presentation from the given
line frames rather than imposing an additional arithmetic hypothesis. -/
def arithmeticS3BSerreTruncationι :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    s3bSerreTruncation C L ⟶ s3bSerreExtendedDualComplex C L := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreTruncationι C L

/-- Arithmetic right arrow to the independent geometric target, retaining
the actual original cycle projection and codimension zero. -/
def arithmeticS3BSerreTruncationToSingle :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    s3bSerreTruncation C L ⟶ s3bSerreSingleComplex C L hL := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreTruncationToSingle C L hL

end ArithCoh.SerreLambda
