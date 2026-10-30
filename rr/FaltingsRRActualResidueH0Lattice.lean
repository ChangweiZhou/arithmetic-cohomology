import FaltingsRRActualResidueCotangent
import FaltingsRRSupportedTraceCartierH0Finite
import RequestProject.DRR.Divisor.CurveAcyclicInsertionMaps

/-! Reuse of the checked native Cartier-line H0/determinant packet on the SAME
original omegaAdj(E)|E. Immediate consumer: its actual residue lattice and
minimal finite norm in actualRRHorizontalConstant_canonical_restriction.
No incidence/cohomological finiteness model, final Deligne isomorphism or final
RR theorem is a premise. Donor: Mumford340d2a2f9, native Cartier-line H0 receipt. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.SerreLambda ArithCoh.SheafCoh
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- The original residue numerator line is genuinely invertible. -/
theorem actualHorizontalResidueLine_locallyRankOne :
    LocallyRankOne (actualHorizontalResidueLine C E) :=
  arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf E.ι) E.cartier

/-- This is the actual E.ι pullback of the SAME original numerator line. -/
theorem actualHorizontalResidueRestriction_locallyRankOne :
    LocallyRankOne (actualHorizontalResidueRestriction C E) :=
  pullback_locallyRankOne E.ι _ (actualHorizontalResidueLine_locallyRankOne C E)

abbrev actualHorizontalResidueH0 :=
  HR (baseHom (E.ι ≫ C.f)) (actualHorizontalResidueRestriction C E) 0

/-- Finiteness comes from the original finite-flat Cartier support. -/
theorem actualHorizontalResidueH0_finite :
    Module.Finite (𝓞 K) (actualHorizontalResidueH0 C E) :=
  cartierLineH0_finite E _ (actualHorizontalResidueRestriction_locallyRankOne C E)

theorem actualHorizontalResidueH0_projective :
    Module.Projective (𝓞 K) (actualHorizontalResidueH0 C E) :=
  cartierLineH0_projective E _ (actualHorizontalResidueRestriction_locallyRankOne C E)

/-- The literal original supported-line H0 is an invertible module over the
literal original Cartier coordinate algebra, through its actual base map. -/
theorem actualHorizontalResidueSections_invertible :
    letI := (baseHom (E.ι ≫ C.f)).toAlgebra
    Module.Invertible Γ(E.D,⊤)
      (RestrictScalars (𝓞 K) Γ(E.D,⊤) Γ(actualHorizontalResidueRestriction C E,⊤)) :=
  cartierLineSections_invertible E _ (actualHorizontalResidueRestriction_locallyRankOne C E)

/-- The checked native H0-to-actual-global-sections map, with its SAME scalar action. -/
def actualHorizontalResidueH0SectionsEquiv :
    letI := (baseHom (E.ι ≫ C.f)).toAlgebra
    actualHorizontalResidueH0 C E ≃ₗ[𝓞 K]
      RestrictScalars (𝓞 K) Γ(E.D,⊤) Γ(actualHorizontalResidueRestriction C E,⊤) := by
  letI := (baseHom (E.ι ≫ C.f)).toAlgebra
  exact H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) _

/-- The existing canonical determinant-image recipe on the SAME original
residue H0, not an assumed residue/trace determinant isomorphism. -/
def actualHorizontalResidueH0DetData :
    IntegralDeterminantData (𝓞 K) K (actualHorizontalResidueH0 C E) :=
  curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (actualHorizontalResidueLine C E) (actualHorizontalResidueLine_locallyRankOne C E)

end ArithCoh.Faltings.RiemannRochConstruction
