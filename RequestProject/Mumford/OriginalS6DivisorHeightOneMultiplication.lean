module

public import RequestProject.Mumford.OriginalS6DivisorHeightOneLocalModules
public import RequestProject.Mumford.AlgebraModuleBaseChange
public import RequestProject.Mumford.FiniteNormOriginalRatio
public import RequestProject.DRR.PairingMaps.BaseChange

/-!
# Genuine original S6 multiplication after localization at a height-one prime

Earlier original-S6 modules constructed the true geometric finite-flat
Cartier-divisor coefficient algebra B = Gamma(E,O_E), actual omega|E
section module P, actual omega^2|E section module T, and true
multiplication m : P tensor_B P ~= T.

OriginalS6DivisorHeightOneLocalModules proves that B_v, P_v, T_v
are finite FREE over R_v = Localization.AtPrime(v.asIdeal). However,
the local positive norm requires the B_v-ALGEBRA module structure
and a genuine B_v-linear multiplication map, not just three
unrelated free R_v modules.

This file builds that exact structure:

  B_v := R_v tensor_R B,
  P'_v := B_v tensor_B P,
  T'_v := B_v tensor_B T.

The B-algebra structure on B_v is the native
`Algebra.TensorProduct.rightAlgebra`. The actual multiplication
is the already proved `DRR.PairingMaps.extendedInsertion B_v m`,

  m_v : P'_v tensor_(B_v) P'_v ~= T'_v,

and retains the exact pure-tensor normalization

  m_v((x tensor p) tensor (y tensor q))
       = (x*y) tensor m(p tensor q).

Invertibility of P'_v over B_v comes from base change of the
ORIGINAL invertible B-module P. The module
`OriginalS6DivisorHeightOneLocalModules.originalPAtPrime`,
which was already identified with the localized original S6 H0,
is compared to P'_v by the true S-linear algebra-module base-change
equivalence from `FiniteNormSquare.algebraModuleBaseChange`.

Finally the native `FiniteNormSquare.localOriginalPositiveNormRatio`
is applied to THIS actual m_v with the DERIVED local finite
algebra basis. Thus its source and target contain the real
original E coefficient modules, not generic comparison lines.

This finishes the geometric B_v-module/multiplication input at
source level, but does NOT identify the resulting exterior lines
with localized original S6 integral determinant ideals, does not
descend local maps globally, and does not prove Mumford-13.

UNCOMPILED SOURCE CANDIDATE; no Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance heightOnePrime : v.asIdeal.IsPrime := v.isPrime

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The ACTUAL algebraic localization of omega|E over the
original base-changed finite Cartier divisor algebra B_v. -/
abbrev originalPOverLocalB :=
  originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
    originalOmegaCoefficientModule C E a

/-- The actual omega^2|E coefficient sections localized as modules
over the same original Cartier divisor algebra B_v. -/
abbrev originalTOverLocalB :=
  originalBAtPrime C E a v ⊗[Γ(E.D, ⊤)]
    originalOmegaSquaredCoefficientModule C E a

/-- The true base extension of the original invertible omega
coefficient module is invertible over the actual local divisor
algebra.  Invertibility was derived globally from geometric
line-sheaf charts, and the native Picard-module base change
instance transports it; no local frame is chosen. -/
theorem originalPOverLocalB_invertible :
    Module.Invertible (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v) := by
  haveI : Module.Invertible Γ(E.D, ⊤)
      (originalOmegaCoefficientModule C E a) :=
    originalOmegaCoefficient_invertible C E a
  infer_instance

/-- The actual omega^2|E coefficient extension is also an
invertible module over the SAME local divisor algebra. -/
theorem originalTOverLocalB_invertible :
    Module.Invertible (originalBAtPrime C E a v)
      (originalTOverLocalB C E a v) := by
  haveI : Module.Invertible Γ(E.D, ⊤)
      (originalOmegaSquaredCoefficientModule C E a) :=
    originalOmegaSquaredCoefficient_invertible C E a
  infer_instance

/-- The genuine B_v-linear multiplication of ORIGINAL localized
omega sections. It is obtained by tensor base change of the
original geometric multiplication, using the repository's
already proved integral `extendedInsertion` construction. -/
noncomputable def originalOmegaLocalizedMultiplication :
    (originalPOverLocalB C E a v ⊗[originalBAtPrime C E a v]
       originalPOverLocalB C E a v)
      ≃ₗ[originalBAtPrime C E a v]
        originalTOverLocalB C E a v :=
  ArithCoh.DRR.PairingMaps.extendedInsertion
    (originalBAtPrime C E a v)
    (originalOmegaCoefficientMultiplication C E a)

/-- The exact normalization of the original localized multiplication
on actual coefficient pure tensors. In particular there is NO
independently chosen generic scalar or artificial product law. -/
@[simp] theorem originalOmegaLocalizedMultiplication_tmul
    (x y : originalBAtPrime C E a v)
    (p q : originalOmegaCoefficientModule C E a) :
    originalOmegaLocalizedMultiplication C E a v
      ((x ⊗ₜ[Γ(E.D, ⊤)] p) ⊗ₜ[originalBAtPrime C E a v]
        (y ⊗ₜ[Γ(E.D, ⊤)] q)) =
    (x*y) ⊗ₜ[Γ(E.D, ⊤)]
      originalOmegaCoefficientMultiplication C E a
        (p ⊗ₜ[Γ(E.D, ⊤)] q) := by
  exact ArithCoh.DRR.PairingMaps.extendedInsertion_tmul
    (originalBAtPrime C E a v)
    (originalOmegaCoefficientMultiplication C E a) x y p q

/-- The original S6 localized omega H0 sections are canonically
S-linearly equivalent to the actual B_v-module base extension.
This uses BOTH the original geometric quotient-H0 comparison and
the native base-change cancellation, so no abstract coefficient
module is substituted for original S6 sections. -/
noncomputable def originalOmegaH0ToLocalAlgebraSections :
    ((originalBaseAtPrime C E a v) ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
      ≃ₗ[originalBaseAtPrime C E a v]
    originalPOverLocalB C E a v :=
  (originalOmegaH0ToLocalSections C E a v).trans
    (algebraModuleBaseChange (R := 𝓞 K)
      (S := originalBaseAtPrime C E a v)
      (B := Γ(E.D, ⊤))
      (P := originalOmegaCoefficientModule C E a)).symm

/-- The same original geometric H0-to-local-algebra identification
for the ACTUAL squared differential quotient sections. -/
noncomputable def originalOmegaSquaredH0ToLocalAlgebraSections :
    ((originalBaseAtPrime C E a v) ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
      ≃ₗ[originalBaseAtPrime C E a v]
    originalTOverLocalB C E a v :=
  (originalOmegaSquaredH0ToLocalSections C E a v).trans
    (algebraModuleBaseChange (R := 𝓞 K)
      (S := originalBaseAtPrime C E a v)
      (B := Γ(E.D, ⊤))
      (P := originalOmegaSquaredCoefficientModule C E a)).symm

/-- The original finite Cartier algebra B_v is finite over its
actual local arithmetic base, with no separate finite-basis
assumption. -/
theorem originalFiniteLocalAlgebra_finite :
    Module.Finite (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) :=
  originalBAtPrime_finite C E a v

/-- The actual LOCAL positive norm quotient on the original
Cartier-divisor coefficient sections, now using the REAL
base-changed B_v-linear multiplication m_v and the genuine
finite free algebra basis constructed from original E.

The target is in the correct orientation `T/P -> P/B`.
This is an equivalence of LOCAL EXTERIOR lines; its subsequent
identification with original S6 determinant ideals is separate. -/
noncomputable def originalOmegaLocalPositiveNormExterior :
    let S := originalBaseAtPrime C E a v
    let Bv := originalBAtPrime C E a v
    let Pv := originalPOverLocalB C E a v
    let Tv := originalTOverLocalB C E a v
    ((⋀[S]^(Module.finrank S Bv) Tv) ⊗[S]
      Module.Dual S (⋀[S]^(Module.finrank S Bv) Pv))
       ≃ₗ[S]
    ((⋀[S]^(Module.finrank S Bv) Pv) ⊗[S]
      Module.Dual S (⋀[S]^(Module.finrank S Bv) Bv)) := by
  haveI : Module.Finite (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) :=
    originalBAtPrime_finite C E a v
  haveI : Module.Invertible (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  exact localOriginalPositiveNormRatio
    (originalBAtPrime_basis C E a v)
    (originalOmegaLocalizedMultiplication C E a v)

end ArithCoh.Mumford.OriginalS6Divisor
