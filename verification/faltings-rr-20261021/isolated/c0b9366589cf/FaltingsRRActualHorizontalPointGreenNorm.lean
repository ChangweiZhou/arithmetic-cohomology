import FaltingsRRActualHorizontalPointGreenFrame

/- Source-only literal norm constructor. The frame and pole coefficient are
chosen together from the original Green producer on the same ordered point.
This is not yet a norm on the arithmetic prime fibre or on all O(D). -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Set TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology ContDiff Classical
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualHorizontalPointGreenFrame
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
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))


private def actualRRHorizontalPointOriginalGreenData
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) :
    Σ (a : ComplexFibreChartSectionRing C σ hSmooth ((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)),
      Σ (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a)),
        { t : ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a) //
          let W := (complexFibre C σ).basicOpen a
          let U : (complexFibre C σ).affineOpens :=
            ⟨W, (complexFibreChosenChart C σ hSmooth ((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).isAffineOpen.basicOpen a⟩
          t ∈ nonZeroDivisors (ComplexFibreOpenSectionRing C σ W) ∧
          (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker.ideal U = Ideal.span {t} ∧
          Set.range (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val ⊆ (W : Set (complexFibre C σ)) ∧
          0 < complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
            ((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j) W ((complexFibre C σ).basicOpen_le a) a rfl r t 0 } :=
  Classical.choice (by
    obtain ⟨a, r, t, ht, hI, hq, hH⟩ :=
      (actualGreen% actualRRHorizontalPoint_exists_originalGreenFrame)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
    exact ⟨⟨a, r, t, ht, hI, hq, hH⟩⟩)

private def actualRRHorizontalPointOriginalGreenCoordinates
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) :
    GeometricComplexPointFibre (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker.toModules (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val ≃ₗ[ℂ] ℂ := by
  let d := actualRRHorizontalPointOriginalGreenData
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
  let U : (complexFibre C σ).affineOpens :=
    ⟨(complexFibre C σ).basicOpen d.1,
      (complexFibreChosenChart C σ hSmooth ((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).isAffineOpen.basicOpen d.1⟩
  exact cartierGeometricPointCoordinates (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker U d.2.2.1
    d.2.2.2.1 d.2.2.2.2.1 (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val d.2.2.2.2.2.1

private def actualRRHorizontalPointOriginalGreenCoefficient
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) : ℝ :=
  let d := actualRRHorizontalPointOriginalGreenData
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
  complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected
    ((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j) ((complexFibre C σ).basicOpen d.1)
    ((complexFibre C σ).basicOpen_le d.1) d.1 rfl d.2.1 d.2.2.1 0

private theorem actualRRHorizontalPointOriginalGreenCoefficient_pos
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) :
    0 < actualRRHorizontalPointOriginalGreenCoefficient
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) :=
  (actualRRHorizontalPointOriginalGreenData
    (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)).2.2.2.2.2.2

private def actualRRHorizontalPointOriginalGreenCore
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker.toModules (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val) :=
  geometricFibreWeightedHermitianCore (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker.toModules (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val
    (actualRRHorizontalPointOriginalGreenCoordinates
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected))
    (actualRRHorizontalPointOriginalGreenCoefficient
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected))
    (actualRRHorizontalPointOriginalGreenCoefficient_pos
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected))

private theorem actualRRHorizontalPointOriginalGreenCore_norm
    (j : Fin (primeHorizontalOrderedPoints C Eₚ σ).length)
    (v : GeometricComplexPointFibre (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker.toModules (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val) :
    letI := actualRRHorizontalPointOriginalGreenCore
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker.toModules (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = ‖actualRRHorizontalPointOriginalGreenCoordinates
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) v‖ /
        actualRRHorizontalPointOriginalGreenCoefficient
          (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected) :=
  geometricFibreWeightedHermitianCore_norm (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val.ker.toModules (((actualGreen% actualRRHorizontalOrderedPoint) C hregular hdim p hp σ j)).val
    (actualRRHorizontalPointOriginalGreenCoordinates
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected))
    (actualRRHorizontalPointOriginalGreenCoefficient
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected))
    (actualRRHorizontalPointOriginalGreenCoefficient_pos
      (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := σ) (j := j) (hSmooth := hSmooth) (P := P) (A := A) (hConnected := hConnected)) v

#print axioms actualRRHorizontalPointOriginalGreenData
#print axioms actualRRHorizontalPointOriginalGreenCoefficient_pos
#print axioms actualRRHorizontalPointOriginalGreenCore
#print axioms actualRRHorizontalPointOriginalGreenCore_norm
end ArithCoh.Faltings.RiemannRochConstruction
