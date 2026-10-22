import FaltingsRRActualHorizontalLocalGenerator
import FaltingsRRActualHorizontalPointGreenNorm
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange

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

/-- The accepted exact generator attachment on the existing ordered point,
not a replacement point. Only the existing List.ofFn enumeration is used. -/
private theorem actualRRHorizontalAffine_originalOrderedPoint_span :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (j : Fin (primeHorizontalOrderedPoints C (E) σ).length)
      (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens),
      (∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
        primeHorizontalOriginalPoint C (E) σ b ≠ q[j] →
          (primeHorizontalOriginalPoint C (E) σ b).val default ∉ (WI[W]).1) →
      (q[j]).val.ker.ideal (WI[W]) = Ideal.span {tA[W]} := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro j W hAway
  let I := primeHorizontalPointIndex K (primeHorizontalGenericField C (E))
  letI : Fintype I := Fintype.ofFinite I
  have hq : q[j] ∈ primeHorizontalOrderedPoints C (E) σ := List.get_mem _ _
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hq
  let a := (Fintype.equivFin I).symm k
  have hpa : primeHorizontalOriginalPoint C (E) σ a = q[j] := hk
  have hA := (actualLocalGenerator% actualRRHorizontalAffine_originalPoint_span)
    C p U e hdim hp hU σ hregular W a (fun b hba => hAway b (by
      intro hbq
      exact hba ((primeHorizontalOriginalPoint_injective C (E) σ)
        (hbq.trans hpa.symm))))
  exact (congrArg (fun z : ComplexRationalPoint C σ => z.val.ker.ideal (WI[W]))
    hpa).symm.trans hA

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

/-- This is the restriction of the SAME frozen Green equation, not another
application of the Green existence theorem or a supplied ideal equation. -/
private theorem actualRRHorizontalAffine_frozenGreen_span :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (j : Fin (primeHorizontalOrderedPoints C (E) σ).length)
      (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens)
      (hWG : (WI[W]).1 ≤ (UG[j]).1),
      (q[j]).val.ker.ideal (WI[W]) = Ideal.span {tG[j,hWG]} := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro j W hWG
  exact (actualLocalGenerator% actualRRHorizontalAffine_restrictSpan_receiver)
    (q[j]).val.ker (WI[W]) (UG[j]) hWG (d[j]).2.2.1 (d[j]).2.2.2.2.1

/-- Literal application of the existing regular Cartier unit-change producer.
Both equations and both spans come from the already fixed original data. -/
private theorem actualRRHorizontalAffine_frozenGreen_unit :
    letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ (j : Fin (primeHorizontalOrderedPoints C (E) σ).length)
      (W : (Spec (CommRingCat.of (ℂ ⊗[𝓞 K] S))).affineOpens),
      (∀ b : primeHorizontalPointIndex K (primeHorizontalGenericField C (E)),
        primeHorizontalOriginalPoint C (E) σ b ≠ q[j] →
          (primeHorizontalOriginalPoint C (E) σ b).val default ∉ (WI[W]).1) →
      ∀ (hWG : (WI[W]).1 ≤ (UG[j]).1),
        ∃ v : Γ(complexFibre C σ, (WI[W]).1)ˣ,
          tA[W] = (v : Γ(complexFibre C σ, (WI[W]).1)) * tG[j,hWG] := by
  letI : Algebra (𝓞 K) ℂ := (φ).toAlgebra
  letI : Algebra K ℂ := σ.toAlgebra
  intro j W hAway hWG
  have hG := actualRRHorizontalAffine_frozenGreen_span
    (C := C) (p := p) (U := U) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := σ) (hregular := hregular) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected) j W hWG
  have hA := actualRRHorizontalAffine_originalOrderedPoint_span
    (C := C) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := σ) (hregular := hregular) j W hAway
  exact regularCartierEquations_unit_change
    (VasiuICM.affineRestriction_mem_nonZeroDivisors (UG[j]) (WI[W]) hWG (d[j]).2.2.2.1)
    (hG.symm.trans hA)

#print axioms actualRRHorizontalAffine_originalOrderedPoint_span
#print axioms actualRRHorizontalAffine_frozenGreen_span
#print axioms actualRRHorizontalAffine_frozenGreen_unit
end ArithCoh.Faltings.RiemannRochConstruction
