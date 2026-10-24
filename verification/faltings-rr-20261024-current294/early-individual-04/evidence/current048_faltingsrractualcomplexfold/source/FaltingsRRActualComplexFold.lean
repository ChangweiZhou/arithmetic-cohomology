import FaltingsRRActualSignedDivisorLines
import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.Archimedean.OriginalTensorPullbackNormalization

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
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

open ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.DRR.Divisor

/-- The same actual finite coefficient list, with each original signed
prime-power sheaf pulled back along the original complex fibre map. -/
private def actualRRComplexFiniteSheafList (σ : K →+* ℂ)
    (d : (actualLines% actualRRPrime) C →₀ ℤ) :
    List ((actualLines% actualRRPrime) C) → (complexFibre C σ).Modules
  | [] => SheafOfModules.unit (complexFibre C σ).ringCatSheaf
  | p :: ps => sheafTensor
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj
        ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p)))
      (actualRRComplexFiniteSheafList σ d ps)

/-- No monoidal comparison is reconstructed: each literal fold step uses
its actual common frames in the existing normalized pullback tensor map. -/
private def actualRRFiniteSheafList_complexPullbackIso
    (σ : K →+* ℂ) (d : (actualLines% actualRRPrime) C →₀ ℤ) :
    (ps : List ((actualLines% actualRRPrime) C)) →
      (Scheme.Modules.pullback (complexFibreι C σ)).obj
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps) ≅
      actualRRComplexFiniteSheafList C hregular hdim σ d ps
  | [] => pullbackUnitIso (complexFibreι C σ)
  | p :: ps =>
      let c := commonFrames
        ((actualLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p))
        ((actualLines% actualRRFiniteSheafList) C hregular hdim d ps)
        ((actualLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p (d p))
        ((actualLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
      originalTensorPullbackIso (complexFibreι C σ) c.U c.A c.B c.iSup_eq_top ≪≫
        sheafTensorIso (Iso.refl _)
          (actualRRFiniteSheafList_complexPullbackIso σ d ps)

/-- Literal pullback of the fixed all-divisor O(D), not an independently
chosen presentation of an arbitrary complex line. -/
private def actualRRDivisorSheaf_complexPullbackIso
    (σ : K →+* ℂ) (D : (actualLines% actualRRDivisor) C) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRDivisorSheaf) C hregular hdim D) ≅
      actualRRComplexFiniteSheafList C hregular hdim σ D.1 D.1.support.toList :=
  actualRRFiniteSheafList_complexPullbackIso C hregular hdim σ D.1 D.1.support.toList

/- Still separate: horizontal negative-prime pullback must be identified
with the actual ordered point-ideal product; vertical negative-prime
pullback must be identified with the unit through empty complex support.
Positive factors then use the same evaluation-preserving inverse map.
The donor's originalTensorPullbackIso_unit_tmul fixes the fold map on
actual adjunction-unit pure tensors; this fragment does not invent a
metric normalization from an arbitrary isomorphism. -/

#print axioms actualRRFiniteSheafList_complexPullbackIso
#print axioms actualRRDivisorSheaf_complexPullbackIso

end ArithCoh.Faltings.RiemannRochConstruction
