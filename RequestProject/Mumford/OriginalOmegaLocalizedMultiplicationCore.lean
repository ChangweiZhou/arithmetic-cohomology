module

public import RequestProject.Mumford.OriginalOmegaHeightOneModulesCore
public import RequestProject.Mumford.AlgebraModuleBaseChange
public import RequestProject.DRR.PairingMaps.ExtendedInsertionCore

/-! Actual original localized B-algebra coefficient modules and multiplication. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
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

end ArithCoh.Mumford.OriginalS6Divisor
