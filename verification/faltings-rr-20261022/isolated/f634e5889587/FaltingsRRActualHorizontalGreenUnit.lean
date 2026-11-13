import FaltingsRRActualHorizontalArithmeticGreenFibre
import FaltingsRRActualHorizontalGreenNormReceiverProbe
import FaltingsRRActualHorizontalPointGreenNorm
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange
import RequestProject.RelativeCanonical.CartierPointInclusion
import RequestProject.Archimedean.ComplexPointInsertion.CoreWeightedHermitian

/-! UNCOMPILED exact consumer of the fixed arithmetic generator and the
already chosen original Green equation. No new equation, Green kernel,
metric, Cartier structure or scalar comparison is assumed or constructed.
The open W is a common affine isolating refinement of those original charts.
This source requires an accepted local-generator cache before checking. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTensorChart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalTensorChart
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalOriginalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualLocalGenerator%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreenNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (U : C.X.Opens)
  (e : (immersionIdealSheaf ((actualLines% actualRRPrimeImmersion) C p)).restrict U.ι ≅
    SheafOfModules.unit U.toScheme.ringCatSheaf)
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hp : (C.f p.1).asIdeal = ⊥) (hU : IsAffineOpen U) (σ : K →+* ℂ)
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
local notation "i" => (actualLines% actualRRPrimeImmersion) C p
local notation "V" => (i ⁻¹ᵁ U)
local notation "S" => U.toScheme.presheaf.obj (Opposite.op ⊤)
local notation "φ" => σ.comp (algebraMap (𝓞 K) K)
local notation "E" => (actualLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsClosedImmersion i :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p
local instance : IsAffine U.toScheme := hU
local instance : IsAffine (V).toScheme := hU.preimage i
local instance : Algebra (𝓞 K) S := (U.ι ≫ C.f).sectionsAlgebra ⊤
local instance : IsIntegral (E).D := (actualLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_field C (E)
local instance : FiniteDimensional K (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_finite C (E)
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C (E)) :=
  primeHorizontalGenericField_separable C (E)
attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "s" => (Algebra.TensorProduct.includeRight.toRingHom : S →+* ℂ ⊗[𝓞 K] S)
local notation "t" => ((actualGenerator% actualRRHorizontalAffine_originalNativeBasis) C p U e ()).val
local notation "u" => (actualTensorChart% actualRRHorizontalAffine_originalTensorChart) C U hU σ
local instance : IsOpenImmersion (u) :=
  (actualTensorChart% actualRRHorizontalAffine_originalTensorChart_open) C U hU σ
local notation "q[" j "]" => (actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j
local notation "WI[" W "]" => (show (complexFibre C σ).affineOpens from
  ⟨(u) ''ᵁ W.1, W.2.image_of_isOpenImmersion (u)⟩)
local notation "tA[" W "]" => ((u).appIso W.1).inv
  (((Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).presheaf.map
    (homOfLE (le_top : W.1 ≤ ⊤)).op)
    ((Scheme.ΓSpecIso (CommRingCat.of (ℂ ⊗[𝓞 K] S))).inv (s (t))))

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance (T : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ T) :=
  affineSectionAlgebra (complexFibreMap C σ) T
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local notation "d[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenData)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
local notation "UG[" j "]" => (show (complexFibre C σ).affineOpens from
  ⟨(complexFibre C σ).basicOpen (d[j]).1,
    (complexFibreChosenChart C σ hSmooth (q[j])).isAffineOpen.basicOpen (d[j]).1⟩)
local notation "tG[" j "," hWG "]" =>
  (complexFibre C σ).presheaf.map (homOfLE hWG).op (d[j]).2.2.1

local macro "actualFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualNormReceiver%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenNormReceiverProbe
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
/-- Typed application of original ideal-section restriction and point-section
naturality. The frozen Green coordinates are unchanged on a smaller chart. -/
private theorem actualRRHorizontalAffine_coordinateRestriction_receiver
    {X : Scheme.{0}} (I : X.IdealSheafData) (UG W : X.affineOpens)
    (hWU : W.1 ≤ UG.1) (tG : Γ(X, UG.1))
    (htG : tG ∈ nonZeroDivisors Γ(X, UG.1))
    (hG : I.ideal UG = Ideal.span {tG})
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (hpG : Set.range p ⊆ (UG.1 : Set X))
    (hpW : Set.range p ⊆ (W.1 : Set X))
    (hW : I.ideal W = Ideal.span {(X.presheaf.map (homOfLE hWU).op) tG})
    (htW : (X.presheaf.map (homOfLE hWU).op) tG ∈ nonZeroDivisors Γ(X, W.1))
    (v : GeometricComplexPointFibre I.toModules p) :
    cartierGeometricPointCoordinates I UG tG htG hG p hpG v =
      cartierGeometricPointCoordinates I W
        ((X.presheaf.map (homOfLE hWU).op) tG) htW hW p hpW v := by
  let sG := I.regularEquationSection UG tG hG
  let sW := I.regularEquationSection W ((X.presheaf.map (homOfLE hWU).op) tG) hW
  have hs : I.toModules.presheaf.map (homOfLE hWU).op sG = sW := by
    apply (I.toModulesSectionsEquiv W).injective
    apply Subtype.ext
    rw [I.toModulesSectionsEquiv_coe, I.toModulesSectionsEquiv_coe]
    calc
      _ = X.presheaf.map (homOfLE hWU).op
          (Scheme.Modules.Hom.app I.toModulesι UG.1 sG) :=
        I.toModulesι_app_restrict hWU sG
      _ = X.presheaf.map (homOfLE hWU).op tG :=
        congrArg (fun r => X.presheaf.map (homOfLE hWU).op r)
          (I.toModulesι_regularEquationSection UG tG hG)
      _ = _ := (I.toModulesι_regularEquationSection W
        ((X.presheaf.map (homOfLE hWU).op) tG) hW).symm
  let z := geometricComplexPointSection I.toModules p W.1 hpW sW
  have hz : z = geometricComplexPointSection I.toModules p UG.1 hpG sG := by
    change geometricComplexPointSection I.toModules p W.1 hpW sW = _
    rw [← hs]
    exact geometricComplexPointSection_restrict I.toModules p UG.1 W.1 hWU hpW sG
  let cG := cartierGeometricPointCoordinates I UG tG htG hG p hpG
  let cW := cartierGeometricPointCoordinates I W
    ((X.presheaf.map (homOfLE hWU).op) tG) htW hW p hpW
  have hGz : cG z = 1 := by
    rw [hz]
    exact cartierGeometricPointCoordinates_section I p UG tG htG hG hpG
  have hWz : cW z = 1 :=
    cartierGeometricPointCoordinates_section I p W
      ((X.presheaf.map (homOfLE hWU).op) tG) htW hW hpW
  have hv : v = cW v • z := by
    apply cW.injective
    rw [map_smul, hWz, smul_eq_mul, mul_one]
  change cG v = cW v
  calc
    cG v = cG (cW v • z) := congrArg cG hv
    _ = cW v := by rw [map_smul, hGz, smul_eq_mul, mul_one]

/-- Small typed receiver for the EXISTING regular equation, coordinate-change,
and norm formula. Concrete arithmetic data are applied only once below. -/
private theorem actualRRHorizontalAffine_greenArithmeticNorm_receiver
    {X : Scheme.{0}} (I : X.IdealSheafData) (UG W : X.affineOpens)
    (hWU : W.1 ≤ UG.1) (tG : Γ(X, UG.1))
    (htG : tG ∈ nonZeroDivisors Γ(X, UG.1))
    (hG : I.ideal UG = Ideal.span {tG})
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (hpG : Set.range p ⊆ (UG.1 : Set X))
    (hpW : Set.range p ⊆ (W.1 : Set X))
    (tA : Γ(X,W.1)) (hA : I.ideal W = Ideal.span {tA})
    (H : ℝ) (ν : GeometricComplexPointFibre I.toModules p → ℝ)
    (hν : ∀ ξ, ν ξ = ‖cartierGeometricPointCoordinates I UG tG htG hG p hpG ξ‖ / H) :
    ∃ (v : Γ(X,W.1)ˣ) (htA : tA ∈ nonZeroDivisors Γ(X,W.1)),
      tA = (v : Γ(X,W.1)) * (X.presheaf.map (homOfLE hWU).op) tG ∧
      ∀ ξ : GeometricComplexPointFibre I.toModules p,
        ν ξ = ‖cartierPointEquationEvaluation W p hpW v *
          cartierGeometricPointCoordinates I W tA htA hA p hpW ξ‖ / H := by
  let tW := (X.presheaf.map (homOfLE hWU).op) tG
  have htW : tW ∈ nonZeroDivisors Γ(X,W.1) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors UG W hWU htG
  have hW : I.ideal W = Ideal.span {tW} :=
    (actualLocalGenerator% actualRRHorizontalAffine_restrictSpan_receiver)
      I W UG hWU tG hG
  obtain ⟨v,hv⟩ := regularCartierEquations_unit_change htW (hW.symm.trans hA)
  have htA : tA ∈ nonZeroDivisors Γ(X,W.1) := by
    rw [hv]
    exact (nonZeroDivisors _).mul_mem v.isUnit.mem_nonZeroDivisors htW
  refine ⟨v,htA,hv,?_⟩
  intro ξ
  have hres := actualRRHorizontalAffine_coordinateRestriction_receiver
    I UG W hWU tG htG hG p hpG hpW hW htW ξ
  have hchange := cartierGeometricPointCoordinates_change
    I W tW tA htW htA hW hA p hpW v hv ξ
  exact (hν ξ).trans (congrArg (fun z : ℂ => ‖z‖ / H) (hres.trans hchange))

local notation "core[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenCore)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
local notation "coef[" j "]" => (actualGreenNorm% actualRRHorizontalPointOriginalGreenCoefficient)
  (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)

/-- The original induced norm/data conversion has already been isolated and
accepted. This application keeps coreNorm explicit throughout: no inferred
norm instance unfolds the Green producer in the arithmetic chart context. -/
private theorem actualRRHorizontalAffine_frozenGreen_norm_arithmeticEquation :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (j : Fin (primeHorizontalOrderedPoints C (E) σ).length)
      (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
      (hAway : ∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
        primeHorizontalOriginalPoint C (E) σ b ≠ q[j] →
          (primeHorizontalOriginalPoint C (E) σ b).val default ∉ (WI[W]).1)
      (hWG : (WI[W]).1 ≤ (UG[j]).1)
      (hqW : Set.range (q[j]).val ⊆ ((WI[W]).1 : Set (complexFibre C σ))),
      ∃ (v : Γ(complexFibre C σ, (WI[W]).1)ˣ)
        (htA : tA[W] ∈ nonZeroDivisors Γ(complexFibre C σ, (WI[W]).1)),
        tA[W] = (v : Γ(complexFibre C σ, (WI[W]).1)) * tG[j,hWG] ∧
        ∀ ξ : GeometricComplexPointFibre (q[j]).val.ker.toModules (q[j]).val,
          ArithCoh.Archimedean.ComplexPointInsertion.coreNorm (core[j]) ξ =
            ‖cartierPointEquationEvaluation (WI[W]) (q[j]).val hqW v *
              cartierGeometricPointCoordinates (q[j]).val.ker (WI[W]) (tA[W]) htA
                ((actualFibre% actualRRHorizontalAffine_originalOrderedPoint_span)
                  (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
                  (σ := σ) (hregular := hregular) j W hAway) (q[j]).val hqW ξ‖ / (coef[j]) := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro j W hAway hWG hqW
  have hν : ∀ ξ : GeometricComplexPointFibre (q[j]).val.ker.toModules (q[j]).val,
      ArithCoh.Archimedean.ComplexPointInsertion.coreNorm (core[j]) ξ =
        ‖cartierGeometricPointCoordinates (q[j]).val.ker (UG[j]) (d[j]).2.2.1
          (d[j]).2.2.2.1 (d[j]).2.2.2.2.1 (q[j]).val (d[j]).2.2.2.2.2.1 ξ‖ / (coef[j]) := by
    intro ξ
    exact ((actualNormReceiver% actualGreenCoreNorm_originalFormula_receiver)
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) j ξ).trans
      (congrArg (fun c : GeometricComplexPointFibre (q[j]).val.ker.toModules (q[j]).val ≃ₗ[ℂ] ℂ =>
        ‖c ξ‖ / (coef[j]))
        ((actualNormReceiver% actualGreenCoordinates_originalData_receiver)
          (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
          (σ := σ) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) j))
  exact actualRRHorizontalAffine_greenArithmeticNorm_receiver
    (q[j]).val.ker (UG[j]) (WI[W]) hWG (d[j]).2.2.1 (d[j]).2.2.2.1
    (d[j]).2.2.2.2.1 (q[j]).val (d[j]).2.2.2.2.2.1 hqW (tA[W])
    ((actualFibre% actualRRHorizontalAffine_originalOrderedPoint_span)
      (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
      (σ := σ) (hregular := hregular) j W hAway)
    (coef[j]) (ArithCoh.Archimedean.ComplexPointInsertion.coreNorm (core[j])) hν

#print axioms actualRRHorizontalAffine_coordinateRestriction_receiver
#print axioms actualRRHorizontalAffine_greenArithmeticNorm_receiver
#print axioms actualRRHorizontalAffine_frozenGreen_norm_arithmeticEquation

end ArithCoh.Faltings.RiemannRochConstruction
