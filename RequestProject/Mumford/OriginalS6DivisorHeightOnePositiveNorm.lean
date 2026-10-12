module

public import RequestProject.Mumford.OriginalS6DivisorHeightOneMultiplication
public import RequestProject.Mumford.LocalPositiveNormS6DeterminantData
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Instances

/-!
# Original Cartier divisor: the actual positive local S6 determinant map at v

Earlier source-level work constructed, from the genuine original
finite-flat effective Cartier divisor E on the original arithmetic
curve C, its actual localized B_v algebra and omega modules:

    R_v := (O_K)_(v),
    B_v := R_v tensor_(O_K) Gamma(E,O_E),
    P_v := B_v tensor_B Gamma(E,omega|E),
    T_v := B_v tensor_B Gamma(E,omega^2|E),

with their REAL B_v-linear multiplication
    m_v : P_v tensor_(B_v) P_v ~= T_v.

The original global B/P/T were proved finite projective over O_K;
the preceding modules constructed an honest R_v-basis of B_v,
and `FiniteNormSquare.localOriginalPositiveNormRatio` supplies
the positive integral exterior map from m_v.

This module goes one step further: R_v is a genuine local Dedekind
domain (indeed a DVR) and F_v := FractionRing(R_v) is its fraction
field. Because P_v is invertible over the finite local algebra B_v,
the native `invertible_free_of_finite_local` theorem CONSTRUCTS a
B_v-frame P_v ~= B_v. Its tensor-square frame and the already
constructed geometric m_v produce actual R_v bases of P_v and T_v,
all with EXACTLY the same index Fin(rank B_v).

Their base changes furnish genuine F_v reference bases, so the
PREVIOUSLY PROVED `localPositiveNormS6Data` can be instantiated
without ANY supplied local algebra/coefficient frames or arbitrary
determinant comparison:

    detIdeal(T_v) tensor detIdeal(P_v)^dual
        ~= detIdeal(P_v) tensor detIdeal(B_v)^dual,

where the determinant ideals use the native
`SerreLambda.IntegralDeterminantData.ofBasis` construction.
The map has the correct positive Q2/Q1 orientation and the
original Cartier divisor's true multiplication on its nose.

This is still a LOCAL map in F_v-coordinates. Remaining: compare
F_v-reference bases with the localized chosen GLOBAL S6
Q1/Q2 generic bases in K, prove changes of local frames and
refinement maps produce the SAME integral map, then descend
to O_K and identify the intrinsic Deligne norm line. No
general Mumford-13 or metric result follows here.

SOURCE CANDIDATE ONLY; no Lean/Lake/CI or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalHeightOnePrimeForNorm : v.asIdeal.IsPrime := v.isPrime

local instance originalHeightOneCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The true F_v for the original height-one local ring,
not an arbitrary chosen algebraic field extension. -/
abbrev originalLocalFractionField :=
  FractionRing (originalBaseAtPrime C E a v)

/-- The invertible module of actual localized omega sections has
a FREE rank-one frame over the finite local algebra B_v. This
is DERIVED from its geometric invertibility and finite locality. -/
noncomputable def originalPOverLocalB_frame :
    originalPOverLocalB C E a v ≃ₗ[originalBAtPrime C E a v]
      originalBAtPrime C E a v := by
  haveI : Module.Finite (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) :=
    originalBAtPrime_finite C E a v
  haveI : Module.Invertible (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  letI : Module.Free (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
    invertible_free_of_finite_local
      (R := originalBaseAtPrime C E a v)
      (B := originalBAtPrime C E a v)
      (originalPOverLocalB C E a v)
  exact freeInvertibleFrame
    (B := originalBAtPrime C E a v)
    (P := originalPOverLocalB C E a v)

/-- Same-length actual R_v basis of original localized omega
sections, transported from the actual B_v-basis through its
genuine locally constructed rank-one B_v-frame. -/
noncomputable def originalPOverLocalB_basis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalBAtPrime C E a v)))
      (originalBaseAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
  frameBasis (originalBAtPrime_basis C E a v)
    (originalPOverLocalB_frame C E a v)

/-- Same-length actual R_v basis of original omega-squared
sections, obtained by the ORIGINAL B_v-linear multiplication
of the tensor-square of the previous coefficient frame. -/
noncomputable def originalTOverLocalB_basis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalBAtPrime C E a v)))
      (originalBaseAtPrime C E a v)
      (originalTOverLocalB C E a v) :=
  (frameBasis (originalBAtPrime_basis C E a v)
    (tensorFrame (originalPOverLocalB_frame C E a v)
      (originalPOverLocalB_frame C E a v))).map
        ((originalOmegaLocalizedMultiplication C E a v).restrictScalars
          (originalBaseAtPrime C E a v))

/-- A genuine generic basis of the localized original finite
Cartier algebra, derived from its actual local integral basis. -/
noncomputable def originalBAtPrime_genericBasis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalBAtPrime C E a v)))
      (originalLocalFractionField C E a v)
      ((originalLocalFractionField C E a v) ⊗[
        originalBaseAtPrime C E a v] originalBAtPrime C E a v) :=
  (originalBAtPrime_basis C E a v).baseChange
    (originalLocalFractionField C E a v)

/-- The same original local generic determinant coordinates of
the actual omega|E coefficient module P_v. -/
noncomputable def originalPAtPrime_genericBasis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalBAtPrime C E a v)))
      (originalLocalFractionField C E a v)
      ((originalLocalFractionField C E a v) ⊗[
        originalBaseAtPrime C E a v] originalPOverLocalB C E a v) :=
  (originalPOverLocalB_basis C E a v).baseChange
    (originalLocalFractionField C E a v)

/-- The corresponding original omega² local generic reference
basis, with the product orientation inherited from geometric
multiplication rather than an arbitrary free basis. -/
noncomputable def originalTAtPrime_genericBasis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalBAtPrime C E a v)))
      (originalLocalFractionField C E a v)
      ((originalLocalFractionField C E a v) ⊗[
        originalBaseAtPrime C E a v] originalTOverLocalB C E a v) :=
  (originalTOverLocalB_basis C E a v).baseChange
    (originalLocalFractionField C E a v)

/-- The constructed positive local norm comparison in the
NATIVE S6-style determinant-ideal data, now directly for the
actual original curve's finite Cartier divisor at the selected
height-one prime.

This is an R_v-LINEAR equivalence, not a Picard class equation;
every algebra, coefficient module, multiplication, local basis
and generic reference basis comes from earlier geometric producers.

The output type is inferred from the native
`localPositiveNormS6Data` and therefore retains the original
`IntegralDeterminantData.ofBasis` determinant ideal conventions. -/
noncomputable def originalOmegaLocalS6PositiveNorm : 
    let S := originalBaseAtPrime C E a v
    let F := originalLocalFractionField C E a v
    let Bv := originalBAtPrime C E a v
    let Pv := originalPOverLocalB C E a v
    let Tv := originalTOverLocalB C E a v
    let bB := originalBAtPrime_genericBasis C E a v
    let bP := originalPAtPrime_genericBasis C E a v
    let bT := originalTAtPrime_genericBasis C E a v
    (IntegralDeterminantData.ofBasis S F Tv bT).lattice ⊗[S]
        Module.Dual S (IntegralDeterminantData.ofBasis S F Pv bP).lattice
      ≃ₗ[S]
    (IntegralDeterminantData.ofBasis S F Pv bP).lattice ⊗[S]
        Module.Dual S (IntegralDeterminantData.ofBasis S F Bv bB).lattice := by
  haveI : Module.Finite (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) :=
    originalBAtPrime_finite C E a v
  haveI : Module.Invertible (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  haveI : Module.Invertible (originalBAtPrime C E a v)
      (originalTOverLocalB C E a v) :=
    originalTOverLocalB_invertible C E a v
  haveI : Module.Finite (originalBaseAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
    Module.Finite.trans (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v)
  haveI : Module.Finite (originalBaseAtPrime C E a v)
      (originalTOverLocalB C E a v) :=
    Module.Finite.trans (originalBAtPrime C E a v)
      (originalTOverLocalB C E a v)
  exact localPositiveNormS6Data
    (originalBAtPrime_basis C E a v)
    (originalBAtPrime_genericBasis C E a v)
    (originalPAtPrime_genericBasis C E a v)
    (originalTAtPrime_genericBasis C E a v)
    (originalOmegaLocalizedMultiplication C E a v)

end ArithCoh.Mumford.OriginalS6Divisor
