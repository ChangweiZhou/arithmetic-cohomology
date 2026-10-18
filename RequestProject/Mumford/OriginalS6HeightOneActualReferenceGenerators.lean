module

public import RequestProject.Mumford.OriginalS6HeightOneNormalizedIdealGenerators
public import RequestProject.Mumford.OriginalS6HeightOneNormReferenceScalars
public import RequestProject.Mumford.OriginalS6HeightOneActualDeterminantIdeals

/-!
# G1.8 original geometric Q1, Q2 and B ideals: EXACT local generators

The general normalized generator theorem is now proved at source
level from the actual local integral S-basis, its semilinear
transport through F_v ~= K, and the fixed original S6 generic
reference basis.

This module instantiates the result on precisely the three modules
in the original finite-flat Cartier omega norm square:

  B  = Gamma(E,O_E),
  P  = H0(E,omega|E),
  T  = H0(E,omega²|E).

The actual localized B/P/T modules and their multiplication bases
were constructed previously from the original Cartier divisor E.
The original Q1/Q2 `IntegralDeterminantData` are the native
original S6 data on H0, not new determinant-line objects.

The exact equalities of S=O_(K,v)-SUBMODULES OF THE ORIGINAL K are:

  span_S(Q1) = span_S{delta_P},
  span_S(Q2) = span_S{delta_T},
  span_S(det B) = span_S{delta_B},

where ALL delta factors are the actual nonzero
`determinantScalar` between the derived local geometric basis
and the fixed original reference basis, including the
actual finite-index reindexing permutation sign.

Thus the local normalized positive norm square must have
coordinate coefficient
  delta_P²/(delta_T*delta_B)
and this factor is proved nonzero and to have the correct
positive orientation in OriginalS6HeightOneNormReferenceScalars.

These theorems are about exact ideals, not merely Picard classes,
but do NOT yet prove that the real local norm LINEAR EQUIVALENCE
carries exactly that coefficient. That is the next honest
naturality/comparison obligation before global descent.

No Mumford-13 or Quillen metric endpoint is asserted.
SOURCE-ONLY, no Lean compilation or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
private abbrev S := Localization.AtPrime v.asIdeal

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Exact LOCAL principal generator of the ORIGINAL nonacyclic
S6 Q1 determinant ideal. delta_P is computed from the
actual original omega|E geometric local basis and the
fixed original S6 Q1 K-generic reference basis. -/
theorem originalOmegaQ1LocalIdeal_generator :
    Submodule.span (S v)
      ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K) =
    Submodule.span (S v)
      {originalOmegaQ1LocalScalar v C E a} := by
  have h := originalS6LocalOriginalIdeal_generator v
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
    (originalPOverLocalB C E a v)
    (originalOmegaH0ToLocalAlgebraSections C E a v).symm
    (originalPOverLocalB_basis C E a v)
    (originalQuotientH0Data C E
      (omegaLine C).sheaf (omegaLine C).rankOne)
  simpa only [originalOmegaQ1LocalScalar,
    omegaQuotient_eq_originalS6H0Data] using h

/-- Exact LOCAL principal generator of the ORIGINAL
S6 Q2 determinant ideal, for the genuine omega²
coefficient module and SAME original Cartier E. -/
theorem originalOmegaSquaredQ2LocalIdeal_generator :
    Submodule.span (S v)
      ((omegaSquaredDivisorQuotient C E :
          Submodule (𝓞 K) K) : Set K) =
    Submodule.span (S v)
      {originalOmegaSquaredQ2LocalScalar v C E a} := by
  have h := originalS6LocalOriginalIdeal_generator v
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
    (originalTOverLocalB C E a v)
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm
    (originalTOverLocalB_basis C E a v)
    (originalQuotientH0Data C E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C))
  simpa only [originalOmegaSquaredQ2LocalScalar,
    omegaSquaredQuotient_eq_originalS6H0Data] using h

/-- Exact analogous local principal generator of the
actual finite-flat divisor algebra's integral determinant.
This is the required B term in the positive norm quotient,
not an invented norm correction scalar. -/
theorem originalCartierBLocalIdeal_generator :
    Submodule.span (S v)
      (((originalCartierBGlobalDetData C E).lattice :
        Submodule (𝓞 K) K) : Set K) =
    Submodule.span (S v)
      {originalCartierBLocalScalar v C E a} := by
  have h := originalS6LocalOriginalIdeal_generator v
    Γ(E.D, ⊤)
    (originalBAtPrime C E a v)
    (LinearEquiv.refl (S v) (originalBAtPrime C E a v))
    (originalBAtPrime_basis C E a v)
    (originalCartierBGlobalDetData C E)
  simpa only [originalCartierBLocalScalar] using h

/-- The exact source-localized positive original ratio, expressed
as a genuine tensor product of the original Q2 and inverse-Q1
integral submodules. This has the correct S-linear line type
for G1.8 norm comparison, without postulating its norm map. -/
abbrev originalQ2Q1PositiveLineAtPrime :=
  (Submodule.span (S v)
      ((omegaSquaredDivisorQuotient C E :
        Submodule (𝓞 K) K) : Set K)) ⊗[S v]
    Module.Dual (S v)
      (Submodule.span (S v)
        ((omegaDivisorQuotient C E :
          Submodule (𝓞 K) K) : Set K))

/-- The geometric positive finite-flat norm line in original
S6 determinant-ideal coordinates: Q1 times inverse det(B).
These two original global determinant modules are localized
to the SAME R_v as Q2/Q1. -/
abbrev originalNormPOverBLineAtPrime :=
  (Submodule.span (S v)
      ((omegaDivisorQuotient C E :
        Submodule (𝓞 K) K) : Set K)) ⊗[S v]
    Module.Dual (S v)
      (Submodule.span (S v)
        (((originalCartierBGlobalDetData C E).lattice :
          Submodule (𝓞 K) K) : Set K))

end ArithCoh.Mumford.OriginalS6Divisor
