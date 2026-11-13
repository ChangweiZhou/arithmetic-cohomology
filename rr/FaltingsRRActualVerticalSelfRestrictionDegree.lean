import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import FaltingsRRActualNativeDivisorDegree

/- PRIVATE literal vertical diagonal contribution.
The imported, accepted producer restricts the same actual signed O(D) through
its original native immersion and applies the independent finite-zero-scheme
degree. Specializing D to finitePrime p therefore needs no carrier-changing
iso, no Euler definition, no self-value parameter, and no degree hypothesis.
This is only the numeric diagonal producer, not the intersection evaluation
or vertical RR increment theorem. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus
local macro "verticalSelfLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalSelfRestriction%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalSelfDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The actual O(p)|p geometric degree times the actual finite-place log norm. -/
def actualRRVerticalSelfRestrictionDegree
    (p : (verticalSelfLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥) : ℝ :=
  ((verticalSelfRestriction% actualRRNativeDivisorRestrictionDegree)
      C hregular hdim
      (finitePrime ((verticalSelfLines% actualRRPrime) C) (InfinitePlace K) p)
      p hp : ℝ) *
    Real.log (Ideal.absNorm ((verticalSelfDegree% actualRRVerticalPlace) C p hp).asIdeal : ℝ)

end ArithCoh.Faltings.RiemannRochConstruction
