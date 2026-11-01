module

public import RequestProject.Jorgenson.ForwardDeligneDualLineFrames
public import RequestProject.Archimedean.ComplexFibreLineFrameCoefficients

/-!
# `complexLine` versus `sheafTensor` and `lineInverse`: evaluated transitions on X_σ

Item (1) of the missing input listed in `ForwardDeligneDualAssembly`, in exactly the form
used by the analytic machinery (evaluated frame transitions `complexLineTransitionAt` and
the chart-level frame coefficients `complexFibreLineFrameCoefficient`).

Frames of the arithmetic sheaves are pulled back to the complex fibre by the actual
adjunction (`fibreFrame`). Then on X_σ:

* `complexLineTransitionAt_tensorFrame`: the evaluated transition of the pulled-back tensor
  frame of `complexLine (sheafTensor M N)` is the product of the evaluated transitions of the
  pulled-back factor frames of `complexLine M` and `complexLine N`;
* `complexLineTransitionAt_inverseFrame_mul`: the evaluated transitions of the pulled-back
  chart frames of `complexLine (lineInverse L)` are inverse to those of `complexLine L`;
* `complexLineTransitionAt_serreFrame`: for `L' = arithmeticSerreTarget C L hL
  = omegaAdj ⊗ L⁻¹`, the evaluated transition is `(ω-transition) * (L-transition)⁻¹`;
* `complexFibreLineFrameCoefficient_serreIndex`: the same identity for the chart-level frame
  coefficients of the actual `ComplexFibreLineFrameChartIndex` objects of `L'`, `omegaAdj`
  and `L` sharing a center and a frame domain (and hence literally the same chart).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Mumford.ExternalTensorOpenIso ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Jorgenson.DeligneDualLine

variable {K : Type} [Field K] [NumberField K]

section General

variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- An arithmetic frame pulled back to the complex fibre by the actual adjunction. -/
def fibreFrame {L : C.X.Modules} {U : C.X.Opens} (A : ModuleTrivialOn L U) :
    ModuleTrivialOn (complexLine C σ L) (complexFibreι C σ ⁻¹ᵁ U) :=
  pullbackCoordinates (complexFibreι C σ) A

/-- The evaluated transition of pulled-back frames is the evaluation of the pulled-back
arithmetic transition. -/
theorem complexLineTransitionAt_fibreFrame {L : C.X.Modules} {U V : C.X.Opens}
    (A : ModuleTrivialOn L U) (B : ModuleTrivialOn L V) (p : ComplexRationalPoint C σ)
    (hA : p.val default ∈ complexFibreι C σ ⁻¹ᵁ U)
    (hB : p.val default ∈ complexFibreι C σ ⁻¹ᵁ V) :
    complexLineTransitionAt C σ (fibreFrame C σ A) (fibreFrame C σ B) p hA hB =
      sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ (complexFibreι C σ ⁻¹ᵁ U ⊓ complexFibreι C σ ⁻¹ᵁ V)
          p ⟨hA, hB⟩)
        ((complexFibreι C σ).appLE (U ⊓ V)
          (complexFibreι C σ ⁻¹ᵁ U ⊓ complexFibreι C σ ⁻¹ᵁ V)
          (fun _ hq => ⟨hq.1, hq.2⟩)
          (lineTransition A B (U ⊓ V) inf_le_left inf_le_right)) := by
  unfold complexLineTransitionAt evaluatedLineTransition fibreFrame
  rw [lineTransition_pullbackCoordinates]

/-- **(1), tensor.** On X_σ the evaluated transitions of the pulled-back tensor frames of
`complexLine (sheafTensor M N)` are the products of the factor transitions. -/
theorem complexLineTransitionAt_tensorFrame {M N : C.X.Modules} (hM : LocallyRankOne M)
    (hN : LocallyRankOne N) {U V : C.X.Opens} (A : ModuleTrivialOn M U)
    (B : ModuleTrivialOn N U) (A' : ModuleTrivialOn M V) (B' : ModuleTrivialOn N V)
    (p : ComplexRationalPoint C σ) (hU : p.val default ∈ complexFibreι C σ ⁻¹ᵁ U)
    (hV : p.val default ∈ complexFibreι C σ ⁻¹ᵁ V) :
    complexLineTransitionAt C σ (fibreFrame C σ (tensorFrame hM hN A B))
        (fibreFrame C σ (tensorFrame hM hN A' B')) p hU hV =
      complexLineTransitionAt C σ (fibreFrame C σ A) (fibreFrame C σ A') p hU hV *
        complexLineTransitionAt C σ (fibreFrame C σ B) (fibreFrame C σ B') p hU hV := by
  simp only [complexLineTransitionAt_fibreFrame, lineTransition_tensorFrame, map_mul,
    sectionEvaluation]

/-- **(1), inverse.** On X_σ the evaluated transitions of the pulled-back chart frames of
`complexLine (lineInverse L)` are inverse to those of the pulled-back original frames. -/
theorem complexLineTransitionAt_inverseFrame_mul (L : C.X.Modules) (hL : LocallyRankOne L)
    (x y : C.X) {O O' : C.X.Opens} (hO : O ≤ lineInverseCover L hL x)
    (hO' : O' ≤ lineInverseCover L hL y) (p : ComplexRationalPoint C σ)
    (h1 : p.val default ∈ complexFibreι C σ ⁻¹ᵁ O)
    (h2 : p.val default ∈ complexFibreι C σ ⁻¹ᵁ O') :
    complexLineTransitionAt C σ (fibreFrame C σ ((lineInverseOriginalCoordinates L hL x).mono hO))
        (fibreFrame C σ ((lineInverseOriginalCoordinates L hL y).mono hO')) p h1 h2 *
      complexLineTransitionAt C σ (fibreFrame C σ ((inverseFrame L hL x).mono hO))
        (fibreFrame C σ ((inverseFrame L hL y).mono hO')) p h1 h2 = 1 := by
  rw [complexLineTransitionAt_fibreFrame, complexLineTransitionAt_fibreFrame]
  simp only [sectionEvaluation]
  rw [← map_mul, ← map_mul]
  have h := lineTransition_inverseFrame_mul L hL x y (O ⊓ O')
    (inf_le_left.trans hO) (inf_le_right.trans hO')
  change lineTransition (lineInverseOriginalCoordinates L hL x)
      (lineInverseOriginalCoordinates L hL y) (O ⊓ O') _ _ *
    lineTransition (inverseFrame L hL x) (inverseFrame L hL y) (O ⊓ O') _ _ = 1 at h
  have h' : lineTransition ((lineInverseOriginalCoordinates L hL x).mono hO)
        ((lineInverseOriginalCoordinates L hL y).mono hO') (O ⊓ O') inf_le_left inf_le_right *
      lineTransition ((inverseFrame L hL x).mono hO) ((inverseFrame L hL y).mono hO')
        (O ⊓ O') inf_le_left inf_le_right = 1 := h
  rw [h', map_one, map_one]

end General

section Serre

variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- An actual frame of `L' = arithmeticSerreTarget C L hL = omegaAdj ⊗ L⁻¹`, from an actual
frame of `omegaAdj` and an original frame of `L` (through the chart frame of `L⁻¹`). -/
def serreFrame {O : C.X.Opens} (Ω : ModuleTrivialOn (omegaAdj C) O) (x : C.X)
    (hO : O ≤ lineInverseCover L hL x) :
    ModuleTrivialOn (arithmeticSerreTarget C L hL) O :=
  tensorFrame (omegaAdj_locallyRankOne C) (lineInverse_locallyRankOne L hL) Ω
    ((inverseFrame L hL x).mono hO)

/-- **(1) for `L'`.** On X_σ, the evaluated transition of the pulled-back frames of
`complexLine L'` is the `omegaAdj` transition times the inverse of the `L` transition. -/
theorem complexLineTransitionAt_serreFrame {O O' : C.X.Opens}
    (Ω : ModuleTrivialOn (omegaAdj C) O) (Ω' : ModuleTrivialOn (omegaAdj C) O') (x y : C.X)
    (hO : O ≤ lineInverseCover L hL x) (hO' : O' ≤ lineInverseCover L hL y)
    (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
    (h1 : p.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O)
    (h2 : p.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O') :
    complexLineTransitionAt C.toProjectiveFlatRelativeCurve σ
        (fibreFrame C.toProjectiveFlatRelativeCurve σ (serreFrame C L hL Ω x hO))
        (fibreFrame C.toProjectiveFlatRelativeCurve σ (serreFrame C L hL Ω' y hO')) p h1 h2 =
      complexLineTransitionAt C.toProjectiveFlatRelativeCurve σ
          (fibreFrame C.toProjectiveFlatRelativeCurve σ Ω)
          (fibreFrame C.toProjectiveFlatRelativeCurve σ Ω') p h1 h2 *
        (complexLineTransitionAt C.toProjectiveFlatRelativeCurve σ
          (fibreFrame C.toProjectiveFlatRelativeCurve σ
            ((lineInverseOriginalCoordinates L hL x).mono hO))
          (fibreFrame C.toProjectiveFlatRelativeCurve σ
            ((lineInverseOriginalCoordinates L hL y).mono hO')) p h1 h2)⁻¹ := by
  unfold serreFrame
  rw [complexLineTransitionAt_tensorFrame]
  congr 1
  exact eq_inv_of_mul_eq_one_right
    (complexLineTransitionAt_inverseFrame_mul C.toProjectiveFlatRelativeCurve σ L hL x y
      hO hO' p h1 h2)

local instance serreIndexPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ

variable (hSmooth : SmoothOfRelativeDimension 1
  (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- An actual frame-chart index of `L' = arithmeticSerreTarget C L hL`. -/
def serreIndex (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) {O : C.X.Opens}
    (Ω : ModuleTrivialOn (omegaAdj C) O) (x : C.X) (hO : O ≤ lineInverseCover L hL x)
    (hc : c.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O) :
    ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ
      (arithmeticSerreTarget C L hL) :=
  ⟨c, _, fibreFrame C.toProjectiveFlatRelativeCurve σ (serreFrame C L hL Ω x hO), hc⟩

/-- The `omegaAdj` index with the same center and frame domain. -/
def omegaIndex (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) {O : C.X.Opens}
    (Ω : ModuleTrivialOn (omegaAdj C) O)
    (hc : c.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O) :
    ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C) :=
  ⟨c, _, fibreFrame C.toProjectiveFlatRelativeCurve σ Ω, hc⟩

/-- The `L` index with the same center and frame domain. -/
def baseIndex (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) {O : C.X.Opens}
    (x : C.X) (hO : O ≤ lineInverseCover L hL x)
    (hc : c.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O) :
    ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ L :=
  ⟨c, _, fibreFrame C.toProjectiveFlatRelativeCurve σ
    ((lineInverseOriginalCoordinates L hL x).mono hO), hc⟩

/-- The three indices have literally the same chart. -/
theorem complexFibreLineFrameChart_serreIndex
    (c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) {O : C.X.Opens}
    (Ω : ModuleTrivialOn (omegaAdj C) O) (x : C.X) (hO : O ≤ lineInverseCover L hL x)
    (hc : c.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O) :
    complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
        (serreIndex C σ L hL c Ω x hO hc) =
      complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
        (omegaIndex C σ c Ω hc) ∧
    complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
        (serreIndex C σ L hL c Ω x hO hc) =
      complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
        (baseIndex C σ L hL c x hO hc) := ⟨rfl, rfl⟩

/-- **(1) for `L'`, chart-coefficient form.** The actual frame coefficients of the
analytic machinery for `L'` factor as the `omegaAdj` coefficient times the inverse of the
`L` coefficient, on the common chart transition. -/
theorem complexFibreLineFrameCoefficient_serreIndex
    (c c' : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) {O O' : C.X.Opens}
    (Ω : ModuleTrivialOn (omegaAdj C) O) (Ω' : ModuleTrivialOn (omegaAdj C) O') (x y : C.X)
    (hO : O ≤ lineInverseCover L hL x) (hO' : O' ≤ lineInverseCover L hL y)
    (hc : c.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O)
    (hc' : c'.val default ∈ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ O')
    (z : ℂ) :
    complexFibreLineFrameCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth _
        (serreIndex C σ L hL c Ω x hO hc) (serreIndex C σ L hL c' Ω' y hO' hc') z =
      complexFibreLineFrameCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth _
          (omegaIndex C σ c Ω hc) (omegaIndex C σ c' Ω' hc') z *
        (complexFibreLineFrameCoefficient C.toProjectiveFlatRelativeCurve σ hSmooth _
          (baseIndex C σ L hL c x hO hc) (baseIndex C σ L hL c' y hO' hc') z)⁻¹ := by
  classical
  unfold complexFibreLineFrameCoefficient
  have hzΩ : (z ∈ ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
      (omegaIndex C σ c Ω hc)).symm.trans
      (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
        (omegaIndex C σ c' Ω' hc'))).source) ↔ _ := Iff.rfl
  have hzL : (z ∈ ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
      (baseIndex C σ L hL c x hO hc)).symm.trans
      (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
        (baseIndex C σ L hL c' y hO' hc'))).source) ↔ _ := Iff.rfl
  by_cases hz : z ∈ ((complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
      (serreIndex C σ L hL c Ω x hO hc)).symm.trans
      (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth _
        (serreIndex C σ L hL c' Ω' y hO' hc'))).source
  · rw [dif_pos hz, dif_pos (hzΩ.mpr hz), dif_pos (hzL.mpr hz)]
    exact complexLineTransitionAt_serreFrame C σ L hL Ω Ω' x y hO hO' _ _ _
  · rw [dif_neg hz, dif_neg (fun h => hz (hzΩ.mp h)), dif_neg (fun h => hz (hzL.mp h)),
      zero_mul]

end Serre

end ArithCoh.Jorgenson.DeligneDualLine
