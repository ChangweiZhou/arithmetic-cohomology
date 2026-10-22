import FaltingsRRActualHorizontalChartAvailability
import FaltingsRRActualHorizontalArithmeticAwayGreen

/-! literal off-support chart selection and original equation
evaluation coordinate. No Green data, metric, or norm is chosen or rebuilt. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange
open scoped Classical TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreenNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreenUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensorChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualAway%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticAwayGreen
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
  (σ : K →+* ℂ)
local notation "Eₚ" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (Eₚ).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C (Eₚ)) :=
  primeHorizontalGenericField_field C (Eₚ)
local instance : FiniteDimensional K (primeHorizontalGenericField C (Eₚ)) :=
  primeHorizontalGenericField_finite C (Eₚ)
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C (Eₚ)) :=
  primeHorizontalGenericField_separable C (Eₚ)

section OriginalChart
variable (U : C.X.Opens) (hU : IsAffineOpen U)
  (e : (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p)).restrict U.ι ≅
    SheafOfModules.unit U.toScheme.ringCatSheaf)
local instance : IsAffine U.toScheme := hU
local instance : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
  (U.ι ≫ C.f).sectionsAlgebra ⊤
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "u" => (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion (u) :=
  (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "s" => (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)
local notation "t" => ((actualGenerator% actualRRHorizontalAffine_originalNativeBasis) C p U e ()).val
local notation "WI[" W "]" => (show (complexFibre C σ).affineOpens from
  ⟨(u) ''ᵁ W.1, W.2.image_of_isOpenImmersion (u)⟩)
local notation "tA[" W "]" => ((u).appIso W.1).inv
  (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
    (homOfLE (le_top : W.1 ≤ ⊤)).op)
    ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t))))

/-- The exact coordinate already used by the accepted off-support prime core.
Only its original arithmetic frame and original equation evaluation occur. -/
private def actualRRHorizontalOriginalPrimeAwayCoordinatesAtChart
    (q : ComplexRationalPoint C σ) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
      (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (Eₚ)),
        (primeHorizontalOriginalPoint C (Eₚ) σ b).val default ∉ (WI[W]).1)
      (hqW : Set.range q.val ⊆ ((WI[W]).1 : Set (complexFibre C σ))),
      GeometricComplexPointFibre
        ((Scheme.Modules.pullback (complexFibreι C σ)).obj
          ((actualLines% actualRRPrimeNegative) C p)) q.val ≃ₗ[ℂ] ℂ := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro W hAway hqW
  let FA : ModuleCat ℂ := GeometricComplexPointFibre
    ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRPrimeNegative) C p)) q.val
  let a : FA ≃ₗ[ℂ] ℂ :=
    (actualAway% actualRRHorizontalAffine_originalArithmeticPointCoordinatesAt)
      (C := C) (p := p) (U := U) (e := e) (hU := hU) (σ := σ) q W hqW
  have hv := (actualAway% actualRRHorizontalAffine_unitEvaluation_ne_zero_receiver)
    (WI[W]) q.val hqW (tA[W])
    ((actualAway% actualRRHorizontalAffine_awayEquation_isUnit)
      (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
      (σ := σ) (hregular := hregular) W hAway)
  exact a.trans (LinearEquiv.smulOfNeZero ℂ ℂ
    (cartierPointEquationEvaluation (WI[W]) q.val hqW (tA[W])) hv)

#print axioms actualRRHorizontalOriginalPrimeAwayCoordinatesAtChart
end OriginalChart

/-- Discharge only local-chart hypotheses at an original off-support point. -/
private def actualRRHorizontalOriginalPrimeAwayCoordinates
    (q : ComplexRationalPoint C σ) :
    letI : Algebra K ℂ := σ.toAlgebra
    (∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (Eₚ)),
      primeHorizontalOriginalPoint C (Eₚ) σ b ≠ q) →
      GeometricComplexPointFibre
        ((Scheme.Modules.pullback (complexFibreι C σ)).obj
          ((actualLines% actualRRPrimeNegative) C p)) q.val ≃ₗ[ℂ] ℂ := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro hq
  have av := actualRRHorizontal_originalChart_available
    C hregular hdim p hp σ q ⊤ (by intro x hx; trivial)
  choose U hU e W hqW hWG hAway using av
  letI : IsAffine U.toScheme := hU
  letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
    (U.ι ≫ C.f).sectionsAlgebra ⊤
  exact actualRRHorizontalOriginalPrimeAwayCoordinatesAtChart
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp) (σ := σ)
    U hU e q W (fun b => hAway b (hq b)) hqW

#print axioms actualRRHorizontalOriginalPrimeAwayCoordinates
end ArithCoh.Faltings.RiemannRochConstruction
