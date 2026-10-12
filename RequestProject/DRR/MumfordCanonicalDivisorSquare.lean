module

public import RequestProject.DRR.MumfordCanonicalDivisorCrossEffect
public import RequestProject.DRR.HorizontalIteration.TensorCancellation
public import RequestProject.DRR.Divisor.TwistTensor

/-!
# DRR CP1: derive omega²(-D) = omega from ONE geometric canonical divisor

The preceding original S6 cross-effect used two narrow geometric
isomorphisms: omega(-D) ~= O and omega²(-D) ~= omega.
The latter is NOT independent. This file DERIVES it by composing
the accepted ACTUAL sheaf-level isomorphisms:

  omega²(-D)
    ~= O(-D) tensor (omega tensor omega)
    ~= (O(-D) tensor omega) tensor omega
    ~= omega(-D) tensor omega
    ~= O tensor omega
    ~= omega.

Every arrow is a morphism of the ORIGINAL sheaf modules on the
original arithmetic curve: true twistDownTensorIso, genuine
tensorAssocLineIso on a common trivializing cover, actual tensor
functoriality, and the actual unit isomorphism. Neither the Mumford
map, an arbitrary determinant comparison nor any Picard equality
appears as an assumption.

Consequently a SINGLE effective canonical-divisor presentation
  hCanon : omega(-D) ~= O
constructs the real original S6 Cartier cross-effect map. The
remaining comparison with the norm-defined Deligne pairing and
independence of the chosen divisor are substantive CP1 tasks,
not supplied hypotheses of this result.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Mumford.CriticalPath

namespace ArithCoh.DRR.MumfordCanonicalDivisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

/-- A chosen differential with effective relative divisor D on the
ORIGINAL curve. This is genuine scheme geometry and not a Mumford
comparison datum. -/
variable (hCanon :
  twistDown E.ι (omegaLine C).sheaf ≅
    (unitLine C.toProjectiveFlatRelativeCurve).sheaf)

/-- The original O(-D) is locally free of rank one because E is the
actual relative effective Cartier divisor. -/
theorem canonicalDivisorIdeal_locallyRankOne :
    LocallyRankOne
      (twistDown E.ι
        (SheafOfModules.unit C.X.ringCatSheaf)) :=
  locallyRankOne_of_iso (twistDownUnitIso E.ι) E.cartier

/-- A CONSTRUCTED isomorphism on the ORIGINAL curve

    (omega tensor omega)(-D) ~= omega,

derived from just hCanon by the actual sheaf tensor and Cartier
restriction maps. No second canonical-divisor presentation is
requested from the caller. -/
noncomputable def canonicalSquareTwistDownIso :
    twistDown E.ι (omegaSquaredSheaf C) ≅ (omegaLine C).sheaf :=
  (twistDownTensorIso E.ι (omegaSquaredSheaf C)
      (omegaSquared_locallyRankOne C)).symm ≪≫
    (tensorAssocLineIso
      (twistDown E.ι
        (SheafOfModules.unit C.X.ringCatSheaf))
      (omegaLine C).sheaf (omegaLine C).sheaf
      (canonicalDivisorIdeal_locallyRankOne C E)
      (omegaLine C).rankOne (omegaLine C).rankOne).symm ≪≫
    sheafTensorIso
      (twistDownTensorIso E.ι (omegaLine C).sheaf
        (omegaLine C).rankOne) (Iso.refl _) ≪≫
    sheafTensorIso hCanon (Iso.refl _) ≪≫
    sheafTensorLeftUnitIso (omegaLine C).sheaf

/-- The actual S6 positive insertion for omega² is now constructed
from ONE canonical divisor hCanon, with the second twist supplied
by the preceding ACTUAL tensor sheaf isomorphism. -/
noncomputable def canonicalOmegaSquaredInsertion :
    (ArithCoh.Mumford.CriticalPath.dualizingLambdaLine C ⊗[𝓞 K]
      omegaSquaredDivisorQuotient C E) ≃ₗ[𝓞 K]
      omegaSquaredLambdaLine C :=
  insertOmegaSquaredFromCanonicalDivisor C E hCanon
    (canonicalSquareTwistDownIso C E hCanon)

/-- GENUINE DRR CP1 geometric producer from a single effective
canonical-divisor presentation. The target is the ACTUAL inverse
finite-divisor norm cross-effect for omega, computed from the
original arithmetic H0 quotient determinants. -/
noncomputable def actualCanonicalDivisorCrossEffect :
    canonicalDivisorCrossEffectLine C ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K) (omegaSquaredDivisorQuotient C E) ⊗[𝓞 K]
        omegaDivisorQuotient C E) :=
  canonicalDivisorCrossEffect C E hCanon
    (canonicalSquareTwistDownIso C E hCanon)

/-- CP1 original Serre-normalized producer without any
second presentation or abstract comparison-map premise. -/
noncomputable def actualSerreNormalizedCanonicalCrossEffect :
    serreNormalizedCrossEffectLine C ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K) (omegaSquaredDivisorQuotient C E) ⊗[𝓞 K]
        omegaDivisorQuotient C E) :=
  (serreNormalizeCrossEffect C).trans
    (actualCanonicalDivisorCrossEffect C E hCanon)

/-- The normalized map is EXACTLY the one constructed by the
original two Cartier insertions after deriving the square twist.
This fixes the geometric producer; no change of presentation
or hidden normalization is introduced. -/
theorem actualSerreNormalizedCanonicalCrossEffect_eq :
    actualSerreNormalizedCanonicalCrossEffect C E hCanon =
      serreNormalizedCanonicalDivisorCrossEffect C E hCanon
        (canonicalSquareTwistDownIso C E hCanon) :=
  rfl

end ArithCoh.DRR.MumfordCanonicalDivisor
