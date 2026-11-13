module

public import RequestProject.Faltings.Calculus.OriginalVerticalCohomologyResidueScalar
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentOriginalSupportedH01
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentSupportedCohomology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Genuine original vertical-component Euler cardinality over κ(v)

The literal component C_v is a proper curve over the ACTUAL finite
residue field κ(v), with map constructed from the original flat
arithmetic curve's fibre. Previous reverse iterations obtained finite
O_K-cohomology of its positive line M|_{C_v}, BOTH H⁰ and H¹.

The base map O_K → Γ(C_v) must be normalized through the pinned
Γ(Spec κ(v)) ≅ κ(v) comparison. The earlier mistaken composition of
two baseHom maps (whose domains/codomains did not match) is corrected
upstream in OriginalVerticalComponentSupportedCohomology:
  φ_OK = φ_κ ∘ ρ, ρ : O_K → κ(v).

Using the independent actual HR-scalar tower bridge, the same true
H^q(C_v,M|_{C_v}) becomes finite dimensional over κ(v), with no
separate finite-dimensionality or cardinal premise. Thus

 # H^q = (# κ(v)) ^ dim_{κ(v)} H^q,  q=0,1,

and the logarithmic Euler count is precisely

 log # H⁰ - log # H¹ =
 (dim H⁰ - dim H¹) log #(O_K/v).

This is a FINITE-FIELD Euler normalization, not finite-field
Riemann--Roch, vertical adjunction or the metrized arithmetic
determinant. In particular H¹ is retained.

Source only, NO compiler/kernel receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Finiteness over the ACTUAL residue field of the ORIGINAL
component, not a chosen finite field or native image surrogate.
The input O_K finite cohomology is produced by the original
closed-immersion exact row, not supplied as an arbitrary premise. -/
theorem originalRegularModel_verticalComponent_Hq_finiteOverResidue
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let i := originalVerticalComponentImmersion C x v hx
    let p := originalVerticalComponentToResidueField C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Module.Finite k
      (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let i := originalVerticalComponentImmersion C x v hx
  let p := originalVerticalComponentToResidueField C x v hx
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let L := (Scheme.Modules.pullback i).obj M
  let rho := originalVerticalComponent_baseResidueRingHom v
  let psi := baseHom p
  have hphi : psi.comp rho = baseHom (i ≫ C.f) :=
    (originalVerticalComponent_baseHom_factorsFiniteResidue C x v hx).symm
  have hfinite : Module.Finite (𝓞 K) (HR (psi.comp rho) L q) := by
    rw [hphi]
    exact originalRegularModel_verticalOriginalComponentHq_finite
      C hregular hdim x v hx N hN q
  exact originalCohomology_residueScalar_finite rho psi L q hfinite

/-- As finite sets, the true original component cohomology groups
have EXACT cardinalities given by the finrank over the exact finite
residue field κ(v). This includes H¹ rather than assuming H¹=0. -/
theorem originalRegularModel_verticalComponent_Hq_card_pow
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let i := originalVerticalComponentImmersion C x v hx
    let p := originalVerticalComponentToResidueField C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Nat.card (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) =
      Nat.card k ^ Module.finrank k
        (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let i := originalVerticalComponentImmersion C x v hx
  let p := originalVerticalComponentToResidueField C x v hx
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Module.Finite k
      (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) :=
    originalRegularModel_verticalComponent_Hq_finiteOverResidue
      C hregular hdim x v hx N hN q
  exact Module.natCard_eq_pow_finrank

/-- The ACTUAL finite-field residue degree normalization for the
logarithmic Euler characteristic, retaining the proper-component
H¹ term. The natural logarithm uses the cardinality of the exact
ideal quotient O_K/v, equal to the original scheme residue field.

This is not a metric RR statement, so no archimedean norm appears. -/
theorem originalRegularModel_verticalComponent_logEuler
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let i := originalVerticalComponentImmersion C x v hx
    let p := originalVerticalComponentToResidueField C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    let H0 := HR (baseHom p) ((Scheme.Modules.pullback i).obj M) 0
    let H1 := HR (baseHom p) ((Scheme.Modules.pullback i).obj M) 1
    Real.log (Nat.card H0) - Real.log (Nat.card H1) =
      ((Module.finrank k H0 : ℝ) - (Module.finrank k H1 : ℝ)) *
        Real.log (Nat.card (𝓞 K ⧸ v.asIdeal)) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let i := originalVerticalComponentImmersion C x v hx
  let p := originalVerticalComponentToResidueField C x v hx
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  let H0 := HR (baseHom p) ((Scheme.Modules.pullback i).obj M) 0
  let H1 := HR (baseHom p) ((Scheme.Modules.pullback i).obj M) 1
  have h0 : Nat.card H0 = Nat.card k ^ Module.finrank k H0 :=
    originalRegularModel_verticalComponent_Hq_card_pow
      C hregular hdim x v hx N hN 0
  have h1 : Nat.card H1 = Nat.card k ^ Module.finrank k H1 :=
    originalRegularModel_verticalComponent_Hq_card_pow
      C hregular hdim x v hx N hN 1
  rw [h0, h1, originalFinitePrime_schemeResidueCard v]
  simp only [Nat.cast_pow, Real.log_pow]
  ring

end ArithCoh.Faltings.Calculus
