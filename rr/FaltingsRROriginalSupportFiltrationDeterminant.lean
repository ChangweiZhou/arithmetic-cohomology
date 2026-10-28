import FaltingsRROriginalSupportEvaluationReadback
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! SOURCE ONLY / UNCOMPILED. One actual suffix filtration determinant.
The chosen quotient lifts are the existing seqH0Row.chooseSection. The lower
left block vanishes by original component readback; arbitrary head entries of
those lifts are retained and do not enter the determinant. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct
local macro "suffixFirstExact%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalSupportFiltrationEvaluation
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRSuffixFirst_shortExact)
local macro "suffixSecondExact%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalSupportFiltrationEvaluation
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRSuffixSecond_shortExact)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
  (p : FamilySection (complexFibreMap C σ))
  (ss : List (FamilySection (complexFibreMap C σ)))
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "M" => iteratedKernel f N ss
local notation "SQ" => actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss
local instance : IsProper f := complexFibreMap_isProper C σ

/-- Exactly the H0 row used by primeHorizontalSuffixImageNormStep. -/
def actualRRSuffixH0Row :
    ExactRow ℂ (HR φ (restrictQuot p.val M) 0)
      (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0)
      (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
  letI : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : Subsingleton (HR φ (SQ).X₁ 1) :=
    pointQuotient_H1_subsingleton C σ p M (iteratedKernel_locallyRankOne f N hN ss)
  PointPair.seqH0Row φ SQ (OriginalCokernel.supportedFiltration_shortExact
    ((suffixFirstExact%) C σ hSmooth N hN p ss)
    ((suffixSecondExact%) C σ N ss))
local notation "R" => actualRRSuffixH0Row C σ hSmooth N hN p ss

theorem actualRRSuffixH0Row_q_apply
    (x : HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) :
    (R).q x = cohomologyLinearMap φ (SQ).g 0 x := rfl
variable (a : Module.Basis (Fin 1) ℂ (HR (baseHom (complexFibreMap C σ)) (restrictQuot p.val (iteratedKernel (complexFibreMap C σ) N ss)) 0))
  (b : Module.Basis (Fin ss.length) ℂ (HR (baseHom (complexFibreMap C σ)) (cokernel (iteratedInclusion (complexFibreMap C σ) N ss)) 0))
  (c₀ : GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ)
  (c : ∀ j : Fin ss.length, GeometricComplexPointFibre N (ss[j.val]).val →ₗ[ℂ] ℂ)
local notation "s" => (R).chooseSection
local notation "ab" => (orderedSumBasis a b).map ((R).split s)

/-- Actual support evaluation of the original adapted row basis. Each index
is still its original head or original tail position. -/
def actualRRSuffixAdaptedEvaluationMatrix :
    Matrix (Fin 1 ⊕ Fin ss.length) (Fin 1 ⊕ Fin ss.length) ℂ :=
  fun j k => match j with
  | .inl _ => c₀ (actualRRSuffixPointEvaluation C σ N (p :: ss) p
      (List.mem_cons_self) (ab (finSumFinEquiv k)))
  | .inr j => c j (actualRRSuffixPointEvaluation C σ N (p :: ss) ss[j.val]
      (List.mem_cons_of_mem p (List.getElem_mem j.isLt)) (ab (finSumFinEquiv k)))

/-- The retained tail evaluation matrix; no section lift enters it. -/
def actualRRSuffixTailEvaluationMatrix : Matrix (Fin ss.length) (Fin ss.length) ℂ :=
  fun j k => c j (actualRRSuffixPointEvaluation C σ N ss ss[j.val]
    (List.getElem_mem j.isLt) (b k))

/-- The triangular matrix identity is a direct application of the original
filtration injection/projection component equations. -/
theorem actualRRSuffixAdaptedEvaluationMatrix_blocks :
    actualRRSuffixAdaptedEvaluationMatrix C σ hSmooth N hN p ss a b c₀ c =
      Matrix.fromBlocks
        (fun _ j : Fin 1 => c₀ (actualRRSuffixFibreInclusion C σ N ss p
          (supportedH0PointFibre f p.val p.property M (a j))))
        (fun (_ : Fin 1) (j : Fin ss.length) =>
          c₀ (actualRRSuffixPointEvaluation C σ N (p :: ss) p
            (List.mem_cons_self) (s.1 (b j))))
        0 (actualRRSuffixTailEvaluationMatrix C σ N ss b c) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · change c₀ (actualRRSuffixPointEvaluation C σ N (p :: ss) p
      (List.mem_cons_self) (ab (finSumFinEquiv (.inl j)))) = _
    rw [finSumFinEquiv_apply_left, rowAdaptedBasis_left]
    exact congrArg c₀
      (actualRRSuffixFiltration_first_head_evaluation C σ hSmooth N hN p ss (a j))
  · simp only [actualRRSuffixAdaptedEvaluationMatrix, Matrix.fromBlocks_apply₁₂,
      finSumFinEquiv_apply_right, rowAdaptedBasis_right]
  · change c i (actualRRSuffixPointEvaluation C σ N (p :: ss) ss[i.val]
      (List.mem_cons_of_mem p (List.getElem_mem i.isLt))
        (ab (finSumFinEquiv (.inl j)))) = 0
    rw [finSumFinEquiv_apply_left, rowAdaptedBasis_left]
    exact (congrArg (c i) (actualRRSuffixFiltration_first_tail_evaluation C σ hSmooth N hN p ss
        ss[i.val] (List.getElem_mem i.isLt) (a j))).trans (map_zero _)
  · change c i (actualRRSuffixPointEvaluation C σ N (p :: ss) ss[i.val]
      (List.mem_cons_of_mem p (List.getElem_mem i.isLt))
        (ab (finSumFinEquiv (.inr j)))) = _
    have hs : (R).q (s.1 (b j)) = b j := LinearMap.congr_fun s.2 (b j)
    rw [actualRRSuffixH0Row_q_apply] at hs
    rw [finSumFinEquiv_apply_right, rowAdaptedBasis_right, Matrix.fromBlocks_apply₂₂,
      ← actualRRSuffixFiltration_second_tail_evaluation C σ hSmooth N hN p ss
        ss[i.val] (List.getElem_mem i.isLt), hs]
    unfold actualRRSuffixTailEvaluationMatrix
    rfl

/-- Exact determinant norm product. In particular, no head coordinate of a
chosen quotient lift appears on the right. Taking c₀ and c to be the already
fixed coordinate/weight maps gives the original ambient fibre norm factor. -/
theorem actualRRSuffixAdaptedEvaluationMatrix_det_norm :
    ‖(actualRRSuffixAdaptedEvaluationMatrix C σ hSmooth N hN p ss a b c₀ c).det‖ =
      ‖c₀ (actualRRSuffixFibreInclusion C σ N ss p
        (supportedH0PointFibre f p.val p.property M (a 0)))‖ *
      ‖(actualRRSuffixTailEvaluationMatrix C σ N ss b c).det‖ := by
  rw [actualRRSuffixAdaptedEvaluationMatrix_blocks,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_one, norm_mul]

/-- The same adapted vector is the existing rowExterior value, not a newly
chosen total quotient frame. -/
theorem actualRRSuffixRowExterior_topDetVector :
    letI : FiniteDimensional ℂ (HR φ (restrictQuot p.val M) 0) :=
      a.finiteDimensional_of_finite
    letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
      b.finiteDimensional_of_finite
    letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) :=
      (ab).finiteDimensional_of_finite
    rowExterior R (topDetVector a ⊗ₜ[ℂ] topDetVector b) = topDetVector ab := by
  letI : FiniteDimensional ℂ (HR φ (restrictQuot p.val M) 0) :=
    a.finiteDimensional_of_finite
  letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
    b.finiteDimensional_of_finite
  letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) :=
    (ab).finiteDimensional_of_finite
  exact rowExterior_topDetVector R a b s
end ArithCoh.Faltings.RiemannRochConstruction
