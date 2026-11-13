import FaltingsRRActualSignedDivisorLines
import RequestProject.DRR.Divisor.H0LinearSectionsCore
import FaltingsPrimeHorizontalField
import FaltingsPrimeHorizontalSplit
import Mathlib.LinearAlgebra.TensorProduct.Tower

/- Exact unit-H0 evaluation on the checked actual prime carrier.
Only the byte-identical accepted signed-lines owner is once emitted; all
other imports use existing accepted artifacts. No supplied frame map. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private abbrev actualRRHorizontalUnitH0 (p : (actualLines% actualRRPrime) C) :=
  ArithCoh.Curves.HR (ArithCoh.Curves.baseHom
    ((actualLines% actualRRPrimeImmersion) C p ≫ C.f))
    (SheafOfModules.unit ((actualLines% actualRRPrimeClosure) C p).ringCatSheaf) 0

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

open ArithCoh.DRR.Divisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig

/-- Original unit H0 to the actual coordinate algebra, with precisely the
same baseHom scalar action used by the checked horizontal generic field. -/
private def actualRRHorizontalUnitH0SectionsEquiv
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) :
    let E := (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) := coordinateAlgebra C E
    actualRRHorizontalUnitH0 C p ≃ₗ[𝓞 K] Γ(E.D, ⊤) := by
  let E := (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
  let A := Γ(E.D, ⊤)
  let O := SheafOfModules.unit E.D.ringCatSheaf
  let φ := baseHom (E.ι ≫ C.f)
  letI : Algebra (𝓞 K) A := coordinateAlgebra C E
  exact (H0LinearEquiv φ (fun _ => rfl) O).trans
    (((rsLinearEquiv (𝓞 K) A Γ(O, ⊤)).trans
      ((unitFrame (⊤ : E.D.Opens)).e ⊤ le_rfl)).restrictScalars (𝓞 K))

/-- The original generic H0 is identified with the SAME horizontal generic
field, by base change of the preceding actual linear map. -/
private def actualRRHorizontalUnitGenericFieldEquiv
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) :
    (K ⊗[𝓞 K] actualRRHorizontalUnitH0 C p) ≃ₗ[K]
      primeHorizontalGenericField C
        ((actualLines% actualRRHorizontalCartier) C hregular hdim p hp) := by
  let E := (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) := coordinateAlgebra C E
  exact LinearEquiv.baseChange (𝓞 K) K _ _
    (actualRRHorizontalUnitH0SectionsEquiv C hregular hdim p hp)

/-- Literal original unit evaluation at every actual horizontal complex
point. The coordinate split is the existing algebraic one, not a newly
chosen point evaluation or determinant scalar. -/
private def actualRRHorizontalUnitComplexCoordinates
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) (σ : K →+* ℂ) :
    let E := (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
    letI : IsIntegral E.D := (actualLines% actualRRPrimeClosure_isIntegral) C p
    letI : Algebra K ℂ := σ.toAlgebra
    letI := primeHorizontalGenericField_field C E
    letI := primeHorizontalGenericField_finite C E
    letI := primeHorizontalGenericField_separable C E
    (ℂ ⊗[K] (K ⊗[𝓞 K] actualRRHorizontalUnitH0 C p)) ≃ₗ[ℂ]
      (primeHorizontalPointIndex K (primeHorizontalGenericField C E) → ℂ) := by
  let E := (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (actualLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI := primeHorizontalGenericField_field C E
  letI := primeHorizontalGenericField_finite C E
  letI := primeHorizontalGenericField_separable C E
  exact (LinearEquiv.baseChange K ℂ _ _
    (actualRRHorizontalUnitGenericFieldEquiv C hregular hdim p hp)).trans
      (primeHorizontalCoordinateSplit K (primeHorizontalGenericField C E)).toLinearEquiv

/-- The original embedding evaluation fixes the coordinates of every
base-changed generic H0 element, including the scalar multiplier. -/
private theorem actualRRHorizontalUnitComplexCoordinates_tmul
    (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥) (σ : K →+* ℂ) :
    let E := (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
    letI : IsIntegral E.D := (actualLines% actualRRPrimeClosure_isIntegral) C p
    letI : Algebra K ℂ := σ.toAlgebra
    letI := primeHorizontalGenericField_field C E
    letI := primeHorizontalGenericField_finite C E
    letI := primeHorizontalGenericField_separable C E
    ∀ (z : ℂ) (u : K ⊗[𝓞 K] actualRRHorizontalUnitH0 C p)
      (i : primeHorizontalPointIndex K (primeHorizontalGenericField C E)),
      actualRRHorizontalUnitComplexCoordinates C hregular hdim p hp σ (z ⊗ₜ[K] u) i =
        z * primeHorizontalEmbedding K (primeHorizontalGenericField C E) i
          (actualRRHorizontalUnitGenericFieldEquiv C hregular hdim p hp u) := by
  let E := (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
  letI : IsIntegral E.D := (actualLines% actualRRPrimeClosure_isIntegral) C p
  letI : Algebra K ℂ := σ.toAlgebra
  letI := primeHorizontalGenericField_field C E
  letI := primeHorizontalGenericField_finite C E
  letI := primeHorizontalGenericField_separable C E
  change ∀ (z : ℂ) (u : K ⊗[𝓞 K] actualRRHorizontalUnitH0 C p)
      (i : primeHorizontalPointIndex K (primeHorizontalGenericField C E)),
    actualRRHorizontalUnitComplexCoordinates C hregular hdim p hp σ (z ⊗ₜ[K] u) i =
      z * primeHorizontalEmbedding K (primeHorizontalGenericField C E) i
        (actualRRHorizontalUnitGenericFieldEquiv C hregular hdim p hp u)
  intro z u i
  exact primeHorizontalCoordinateSplit_tmul K (primeHorizontalGenericField C E) z
    (actualRRHorizontalUnitGenericFieldEquiv C hregular hdim p hp u) i

/- This constructs the coordinate map for the unit determinant factor.
It does not yet construct the corresponding O(D)|p evaluation, take the
determinant of that map in the retained bases, or identify its original
product Hermitian norm. Those maps, rather than a freely supplied logScale,
are still required for the norm-line metric and self intersection. -/

#print axioms actualRRHorizontalUnitH0SectionsEquiv
#print axioms actualRRHorizontalUnitGenericFieldEquiv
#print axioms actualRRHorizontalUnitComplexCoordinates
#print axioms actualRRHorizontalUnitComplexCoordinates_tmul

end ArithCoh.Faltings.RiemannRochConstruction
