module

public import RequestProject.Mumford.FiniteNormPositivePrincipalConjugacy
public import RequestProject.Mumford.OriginalS6HeightOneActualReferenceGenerators
public import RequestProject.Mumford.OriginalS6HeightOneActualPositiveNormGenerator

/-!
# ACTUAL original S6 positive local norm map in EXACT Q2/Q1 and P/B ideals

This is the concrete specialization of the full positive
LINE-MAP conjugacy theorem to the true original arithmetic
LCI curve C, the actual finite-flat Cartier divisor E, and
its real omega/omega² frame atlas a at a height-one prime v.

Previous proof candidates constructed, without supplying a
norm-line isomorphism:

  (1) the genuine localized finite algebra B_v with true
      coefficient modules P'_v and T'_v;
  (2) the actual geometric B_v-linear multiplication
      m_v : P'_v tensor_Bv P'_v ~= T'_v;
  (3) the normalized positive exterior map of that actual m_v,
      with coefficient ONE on the actual geometric determinant
      and inverse-dual generators;
  (4) the reference scalar delta_B,delta_P,delta_T from genuine
      original Cartier frames transported to the unchanged
      original S6 K-generic determinant bases;
  (5) exact integral S_v-IDEAL equalities
      span_(S_v)(original Q1) = span_(S_v){delta_P},
      span_(S_v)(original Q2) = span_(S_v){delta_T},
      span_(S_v)(det original B) = span_(S_v){delta_B}.

First construct the actual R_v-linear source and target transports
from the local exterior/dual lines to the original localized
S6 Q2/Q1 and P/B tensor-dual ideal modules. Each transport
is a composite of the exact determinant/dual frame coordinates,
the native principal-span equivalences, and the PROVED literal
original-ideal-to-principal-submodule equalities.

**The positive norm map on the original S6 localized integral
ideal lines is now DEFINED BY TRANSPORT OF THE TRUE geometric
map** `originalOmegaLocalPositiveNormExterior`, not by assigning
a scalar or citing a Picard class.

**Main map equality:** by the generic
`positiveMap_principalConjugacy` and the proved unit-generator
identity for the same actual original Cartier multiplication,
this transported genuine positive norm equals the principal
ideal-coordinate map with the actual nonzero
delta_B/delta_P/delta_T. This is an equality of the full
R_v-linear maps, with the contravariant dual normalization.

The already proved original K-coordinate formula
  rho_v = delta_P² / (delta_T delta_B)
is retained rather than set to one; its interpretation in the
generic K-coordinate scalar embedding follows from these exact
frame transports. The *separate* global gluing/naturality under
changes of v, atlas and Cartier divisor remains G1.9–G1.11.

SOURCE-LEVEL CANDIDATE ONLY: no Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private abbrev Rv := originalBaseAtPrime C E a v

/-- The actual ORIGINAL Q2/Q1 local ideal module has a genuine
linear equivalence to the principal module with the derived
delta_T/delta_P generators. Contravariant Q1 dualization is
implemented by `q1.symm.dualMap`, not a copied scalar. -/
noncomputable def originalQ2Q1ToPrincipal :
    originalQ2Q1PositiveLineAtPrime v C E a ≃ₗ[Rv C E a v]
      (principalDetLine (R := Rv C E a v)
        (originalOmegaSquaredQ2LocalScalar v C E a) ⊗[Rv C E a v]
       Module.Dual (Rv C E a v)
        (principalDetLine (R := Rv C E a v)
          (originalOmegaQ1LocalScalar v C E a))) := by
  let q2 := LinearEquiv.ofEq
    (Submodule.span (Rv C E a v)
      ((omegaSquaredDivisorQuotient C E : Submodule (𝓞 K) K) : Set K))
    (Submodule.span (Rv C E a v)
      {originalOmegaSquaredQ2LocalScalar v C E a})
    (originalOmegaSquaredQ2LocalIdeal_generator v C E a)
  let q1 := LinearEquiv.ofEq
    (Submodule.span (Rv C E a v)
      ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K))
    (Submodule.span (Rv C E a v)
      {originalOmegaQ1LocalScalar v C E a})
    (originalOmegaQ1LocalIdeal_generator v C E a)
  exact TensorProduct.congr q2 q1.symm.dualMap

/-- The actual ORIGINAL P/B localized norm target, with the
original Q1 and original finite-divisor B determinant ideals,
is compared to the corresponding derived principal lines. -/
noncomputable def originalPOverBToPrincipal :
    originalNormPOverBLineAtPrime v C E a ≃ₗ[Rv C E a v]
      (principalDetLine (R := Rv C E a v)
        (originalOmegaQ1LocalScalar v C E a) ⊗[Rv C E a v]
       Module.Dual (Rv C E a v)
        (principalDetLine (R := Rv C E a v)
          (originalCartierBLocalScalar v C E a))) := by
  let p := LinearEquiv.ofEq
    (Submodule.span (Rv C E a v)
      ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K))
    (Submodule.span (Rv C E a v)
      {originalOmegaQ1LocalScalar v C E a})
    (originalOmegaQ1LocalIdeal_generator v C E a)
  let b := LinearEquiv.ofEq
    (Submodule.span (Rv C E a v)
      (((originalCartierBGlobalDetData C E).lattice :
        Submodule (𝓞 K) K) : Set K))
    (Submodule.span (Rv C E a v)
      {originalCartierBLocalScalar v C E a})
    (originalCartierBLocalIdeal_generator v C E a)
  exact TensorProduct.congr p b.symm.dualMap

/-- Real geometric exterior/dual determinant line to the exact
LOCALIZATION OF ORIGINAL S6 Q2/Q1, with no norm map used
in the construction of this source change of coordinates. -/
noncomputable def originalPositiveNormS6SourceTransport :
    let S := Rv C E a v
    let Bv := originalBAtPrime C E a v
    let Pv := originalPOverLocalB C E a v
    let Tv := originalTOverLocalB C E a v
    ((⋀[S]^(Module.finrank S Bv) Tv) ⊗[S]
        Module.Dual S (⋀[S]^(Module.finrank S Bv) Pv))
      ≃ₗ[S] originalQ2Q1PositiveLineAtPrime v C E a := by
  exact (positiveFrameToPrincipalSource
    (detCoordinate (originalTOverLocalB_basis C E a v))
    (detCoordinate (originalPOverLocalB_basis C E a v))
    (originalOmegaSquaredQ2LocalScalar v C E a)
    (originalOmegaQ1LocalScalar v C E a)
    (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
    (originalOmegaQ1LocalScalar_ne_zero v C E a)).trans
      (originalQ2Q1ToPrincipal C E a v).symm

/-- The analogous original local P/B target transport,
including the exact inverse-dual finite-algebra determinant. -/
noncomputable def originalPositiveNormS6TargetTransport :
    let S := Rv C E a v
    let Bv := originalBAtPrime C E a v
    let Pv := originalPOverLocalB C E a v
    ((⋀[S]^(Module.finrank S Bv) Pv) ⊗[S]
        Module.Dual S (⋀[S]^(Module.finrank S Bv) Bv))
      ≃ₗ[S] originalNormPOverBLineAtPrime v C E a := by
  exact (positiveFrameToPrincipalTarget
    (detCoordinate (originalPOverLocalB_basis C E a v))
    (detCoordinate (originalBAtPrime_basis C E a v))
    (originalOmegaQ1LocalScalar v C E a)
    (originalCartierBLocalScalar v C E a)
    (originalOmegaQ1LocalScalar_ne_zero v C E a)
    (originalCartierBLocalScalar_ne_zero v C E a)).trans
      (originalPOverBToPrincipal C E a v).symm

/-- The ACTUAL positive original S6 height-one finite norm,
on literal localized ORIGINAL Q2/Q1 and P/B integral
determinant ideal lines.

This map is a conjugate of the ALREADY CONSTRUCTED original
geometric local finite norm, not a new formal comparison
or multiplication by a guessed determinant scalar. -/
noncomputable def originalS6HeightOnePositiveNormOnQuotients :
    originalQ2Q1PositiveLineAtPrime v C E a ≃ₗ[Rv C E a v]
      originalNormPOverBLineAtPrime v C E a :=
  ((originalPositiveNormS6SourceTransport C E a v).symm.trans
    (originalOmegaLocalPositiveNormExterior C E a v)).trans
      (originalPositiveNormS6TargetTransport C E a v)

/-- The independently constructed principal-ideal coordinate
normal form of the actual original height-one positive norm.

The map retains delta_T,delta_P,delta_B and the literal
original Q2/Q1 and P/B module equalities on both ends. -/
noncomputable def originalS6HeightOnePrincipalNormOnQuotients :
    originalQ2Q1PositiveLineAtPrime v C E a ≃ₗ[Rv C E a v]
      originalNormPOverBLineAtPrime v C E a :=
  ((originalQ2Q1ToPrincipal C E a v).trans
    (principalPositiveNormMap (R := Rv C E a v)
      (originalOmegaSquaredQ2LocalScalar v C E a)
      (originalOmegaQ1LocalScalar v C E a)
      (originalCartierBLocalScalar v C E a)
      (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
      (originalOmegaQ1LocalScalar_ne_zero v C E a)
      (originalCartierBLocalScalar_ne_zero v C E a))).trans
    (originalPOverBToPrincipal C E a v).symm

/-- G1.8 MAIN ACTUAL INTEGRAL LINE-MAP EQUALITY at each
height-one prime: after applying the REAL normalized S6
source and target determinant/dual-line transports, the
previously constructed geometric positive finite norm equals
the exact principal ideal norm map in original delta-coordinates.

This is an equality of FULL R_v-linear equivalences, not
equality of classes and not only of one chosen section. -/
theorem originalS6HeightOnePositiveNorm_conjugacy :
    originalS6HeightOnePositiveNormOnQuotients C E a v =
      originalS6HeightOnePrincipalNormOnQuotients C E a v := by
  let S := Rv C E a v
  let bB := originalBAtPrime_basis C E a v
  let bP := originalPOverLocalB_basis C E a v
  let bT := originalTOverLocalB_basis C E a v
  let δT := originalOmegaSquaredQ2LocalScalar v C E a
  let δP := originalOmegaQ1LocalScalar v C E a
  let δB := originalCartierBLocalScalar v C E a
  have hP := originalOmegaQ1LocalScalar_ne_zero v C E a
  have hT := originalOmegaSquaredQ2LocalScalar_ne_zero v C E a
  have hB := originalCartierBLocalScalar_ne_zero v C E a
  have hdualP :
      (detCoordinate bP).dualMap
        (LinearMap.id : Module.Dual S S) =
          (detCoordinate bP).toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have hdualB :
      (detCoordinate bB).dualMap
        (LinearMap.id : Module.Dual S S) =
          (detCoordinate bB).toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have hSource :
      positiveFrameTensor (detCoordinate bT) (detCoordinate bP) =
        detVector bT ⊗ₜ[S] (detCoordinate bP).toLinearMap := by
    simp [positiveFrameTensor, detCoordinate_symm_apply, hdualP]
  have hTarget :
      positiveFrameTensor (detCoordinate bP) (detCoordinate bB) =
        detVector bP ⊗ₜ[S] (detCoordinate bB).toLinearMap := by
    simp [positiveFrameTensor, detCoordinate_symm_apply, hdualB]
  have hGen :
      (originalOmegaLocalPositiveNormExterior C E a v)
        (positiveFrameTensor (detCoordinate bT) (detCoordinate bP)) =
      positiveFrameTensor (detCoordinate bP) (detCoordinate bB) := by
    have h := originalOmegaHeightOnePositiveNorm_generator C E a v
    simpa only [hSource, hTarget] using h
  have hPrincipal :=
    positiveMap_principalConjugacy
      (detCoordinate bT) (detCoordinate bP) (detCoordinate bB)
      δT δP δB hT hP hB
      (originalOmegaLocalPositiveNormExterior C E a v) hGen
  apply LinearEquiv.ext
  intro z
  -- Expand only the *external* original-ideal equalities, preserving
  -- the native geometric multiplication/norm comparison opaque.
  simp only [originalS6HeightOnePositiveNormOnQuotients,
    originalS6HeightOnePrincipalNormOnQuotients,
    originalPositiveNormS6SourceTransport,
    originalPositiveNormS6TargetTransport, LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply]
  have hAt := LinearEquiv.congr_fun hPrincipal
    ((originalQ2Q1ToPrincipal C E a v) z)
  -- Both sides are transported BACK from the same principal
  -- P/B line to the literal original localized S6 P/B ideal.
  have hBack := congrArg
    (fun y => (originalPOverBToPrincipal C E a v).symm y) hAt
  simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_apply_apply] using hBack

end ArithCoh.Mumford.OriginalS6Divisor
