import FaltingsRROriginalCartierTranslatedCone
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! SOURCE ONLY / UNCOMPILED. Quasi-isomorphism of the unchanged ORIGINAL
translated Cartier cone quotient. Both components are the actual geometric
RIGHT roofs. The quotient is the existing descShortComplex of the actual
short exact translated row. No new receiver or cone comparison is chosen. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "R" => 𝓞 K
local notation "I" => immersionIdealSheaf i
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "f" => immersionIdealInclusion i
local notation "t" => originalCartierDualTotalTruncationArrow C i hI hO
local notation "T" => originalCartierDualTranslatedRow C i hI hO
local notation "r₁" => s3bSerreGeometricRoofRight C O hO
local notation "r₂" => arithmeticCommonTwistSerreRoofRight C I O hI hO f
local instance : IsClosedImmersion C.embedding := C.closed

/-- The original RIGHT cone roof is a quasi-isomorphism because its two
unchanged component right roofs are quasi-isomorphisms. -/
theorem originalCartierDualTranslatedConeRoof_quasiIso :
    QuasiIso (originalCartierDualTranslatedConeRoof C i hI hO) := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation :=
    s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation :=
    s3bArithmeticSource_isFinitePresentation C O hO
  letI := HasDerivedCategory.standard (ModuleCat R)
  letI := s3bSerreGeometricRoofRight_quasiIso C O hO
  letI := arithmeticCommonTwistSerreRoofRight_quasiIso C I O hI hO f
  let Φ := DerivedCategory.Q.mapTriangle.map
    (mappingCone.triangleMap t (T).f r₁ r₂
      (arithmeticCommonTwistSerreRoofRight_right C I O hI hO f))
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂ Φ
    ((DerivedCategory.mem_distTriang_iff _).2 ⟨_, _, t, ⟨Iso.refl _⟩⟩)
    ((DerivedCategory.mem_distTriang_iff _).2 ⟨_, _, (T).f, ⟨Iso.refl _⟩⟩)
    (by dsimp [Φ]; infer_instance) (by dsimp [Φ]; infer_instance)

/-- Quasi-isomorphism of the exact quotient already used by the original
supported H0 receiver, not merely of a separately chosen cone model. The
second factor uses originalCartierDualTranslatedRow_shortExact through the
existing originalCartierDualTranslatedDesc_quasiIso theorem. -/
theorem originalCartierDualTranslatedConeQuotient_quasiIso :
    QuasiIso (originalCartierDualTranslatedConeQuotient C i hI hO) := by
  letI : ((Scheme.Modules.pushforward C.embedding).obj I).IsFinitePresentation :=
    s3bArithmeticSource_isFinitePresentation C I hI
  letI : ((Scheme.Modules.pushforward C.embedding).obj O).IsFinitePresentation :=
    s3bArithmeticSource_isFinitePresentation C O hO
  letI := originalCartierDualTranslatedConeRoof_quasiIso C i hI hO
  letI := originalCartierDualTranslatedDesc_quasiIso C i hI hO
  exact inferInstanceAs (QuasiIso
    (originalCartierDualTranslatedConeRoof C i hI hO ≫ mappingCone.descShortComplex T))

/-- Invertibility at the actual supported degree, before scalar extension
and without changing any original boundary or shift normalization. -/
theorem originalCartierDualTranslatedConeQuotient_homologyMap_isIso :
    IsIso (homologyMap (originalCartierDualTranslatedConeQuotient C i hI hO)
      (C.codimension : ℤ)) := by
  letI := originalCartierDualTranslatedConeQuotient_quasiIso C i hI hO
  infer_instance

end ArithCoh.Faltings.RiemannRochConstruction
