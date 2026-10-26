import FaltingsRRActualHorizontalChartAvailability
import FaltingsRRActualHorizontalGreenUnit

/-! literal selection of a permitted arithmetic chart followed by
existing original arithmetic/Green fibre coordinates. Only charts and proof
witnesses are chosen. No Green data, metric, or norm is chosen or rebuilt. -/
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
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local notation "q[" j "]" => (actualGreen% actualRRHorizontalOrderedPoint)
  C hregular hdim p hp σ j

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
local notation "WI[" W "]" => (show (complexFibre C σ).affineOpens from
  ⟨(u) ''ᵁ W.1, W.2.image_of_isOpenImmersion (u)⟩)
local notation "d[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenData)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
local notation "UG[" j "]" => (show (complexFibre C σ).affineOpens from
  ⟨(complexFibre C σ).basicOpen (d[j]).1,
    (complexFibreChosenChart C σ hSmooth (q[j])).isAffineOpen.basicOpen (d[j]).1⟩)

/-- Only the established two fibre coordinates at an abstract original chart.
The map is fixed before the chart is replaced by its choice expression. -/
private def actualRRHorizontalOriginalPrimeSupportCoordinatesAtChart :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (j : Fin (primeHorizontalOrderedPoints C (Eₚ) σ).length)
      (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
      (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (Eₚ)),
        primeHorizontalOriginalPoint C (Eₚ) σ b ≠ q[j] →
          (primeHorizontalOriginalPoint C (Eₚ) σ b).val default ∉ (WI[W]).1)
      (hWG : (WI[W]).1 ≤ (UG[j]).1)
      (hqW : Set.range (q[j]).val ⊆ ((WI[W]).1 : Set (complexFibre C σ))),
      GeometricComplexPointFibre
        ((Scheme.Modules.pullback (complexFibreι C σ)).obj
          ((actualLines% actualRRPrimeNegative) C p)) (q[j]).val ≃ₗ[ℂ] ℂ := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro j W hAway hWG hqW
  have hg := (actualGreenUnit% actualRRHorizontalAffine_frozenGreen_norm_arithmeticEquation)
    (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := σ) (hregular := hregular) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected) j W hAway hWG hqW
  let htA := Classical.choose (Classical.choose_spec hg)
  let FA : ModuleCat ℂ := GeometricComplexPointFibre
    ((Scheme.Modules.pullback (complexFibreι C σ)).obj
      ((actualLines% actualRRPrimeNegative) C p)) (q[j]).val
  let FJ : ModuleCat ℂ := GeometricComplexPointFibre (q[j]).val.ker.toModules (q[j]).val
  let a : FA ≃ₗ[ℂ] FJ := (actualFibre% actualRRHorizontalAffine_originalArithmeticPointEquiv)
    (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := σ) (hregular := hregular) j W hAway hqW htA
  dbg_trace "LOCAL SUPPORT: ARITHMETIC POINT EQUIVALENCE BOUND"
  let b : FJ ≃ₗ[ℂ] ℂ := (actualGreenNorm% actualRRHorizontalPointOriginalGreenCoordinates)
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
  dbg_trace "LOCAL SUPPORT: FROZEN GREEN COORDINATE BOUND"
  exact a.trans b

#print axioms actualRRHorizontalOriginalPrimeSupportCoordinatesAtChart
end OriginalChart

/-- Same arithmetic negative-prime fibre, same original point, same frozen
Green coordinate. The existence receiver discharges only the local-chart
arguments of the already checked arithmetic frame/equation attachment. -/
private def actualRRHorizontalOriginalPrimeSupportCoordinates
    (j : Fin (primeHorizontalOrderedPoints C (Eₚ) σ).length) :
    GeometricComplexPointFibre
      ((Scheme.Modules.pullback (complexFibreι C σ)).obj
        ((actualLines% actualRRPrimeNegative) C p)) (q[j]).val ≃ₗ[ℂ] ℂ := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  let d := (actualGreenNorm% actualRRHorizontalPointOriginalGreenData)
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
  let UG : (complexFibre C σ).affineOpens :=
    ⟨(complexFibre C σ).basicOpen d.1,
      (complexFibreChosenChart C σ hSmooth (q[j])).isAffineOpen.basicOpen d.1⟩
  have av := actualRRHorizontal_originalChart_available
    C hregular hdim p hp σ (q[j]) UG.1 d.2.2.2.2.2.1
  choose U hU e W hqW hWG hAway using av
  letI : IsAffine U.toScheme := hU
  letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
    (U.ι ≫ C.f).sectionsAlgebra ⊤
  exact actualRRHorizontalOriginalPrimeSupportCoordinatesAtChart
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
    U hU e j W hAway hWG hqW

#print axioms actualRRHorizontalOriginalPrimeSupportCoordinates
end ArithCoh.Faltings.RiemannRochConstruction
