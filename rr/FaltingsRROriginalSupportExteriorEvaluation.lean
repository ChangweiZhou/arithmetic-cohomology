import FaltingsRROriginalSupportFiltrationDeterminant

/-! SOURCE ONLY / UNCOMPILED. The determinant of the actual evaluation map,
as a linear functional on the existing top exterior power. The basis argument
supplies only the proved equality of exterior degrees. Its vectors do not
enter the definition, and basis independence is proof irrelevance. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The existing alternating determinant applied to the actual evaluation
map. The basis certifies its degree; it does not choose a new metric. -/
def originalEvaluatedTopForm {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (e : V →ₗ[ℂ] (Fin n → ℂ)) :
    TopExterior V →ₗ[ℂ] ℂ :=
  (exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).compLinearMap e)).comp
      (exteriorDegreeCongr V (basisLength_eq_finrank b)).symm.toLinearMap

@[simp] theorem originalEvaluatedTopForm_basis_independent
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b b' : Module.Basis (Fin n) ℂ V) (e : V →ₗ[ℂ] (Fin n → ℂ)) :
    originalEvaluatedTopForm b e = originalEvaluatedTopForm b' e := rfl

/-- Literal column determinant on every original exterior generator. -/
theorem originalEvaluatedTopForm_topDetVector
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ V) (e : V →ₗ[ℂ] (Fin n → ℂ)) :
    originalEvaluatedTopForm b e (topDetVector b) =
      Matrix.det (fun i j : Fin n => e (b j) i) := by
  rw [originalEvaluatedTopForm, LinearMap.comp_apply, LinearEquiv.coe_coe, topDetVector,
    LinearEquiv.symm_apply_apply, detVector,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (fun i j : Fin n => e (b i) j) = _
  exact Matrix.det_transpose (fun i j : Fin n => e (b j) i)

/-- Empty support has the canonical degree-zero determinant value one. -/
@[simp] theorem originalEvaluatedTopForm_empty
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 0) ℂ V) (e : V →ₗ[ℂ] (Fin 0 → ℂ)) :
    originalEvaluatedTopForm b e (topDetVector b) = 1 := by
  rw [originalEvaluatedTopForm_topDetVector, Matrix.det_isEmpty]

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
local notation "R" => actualRRSuffixH0Row C σ hSmooth N hN p ss
variable (a : Module.Basis (Fin 1) ℂ (HR (baseHom (complexFibreMap C σ)) (restrictQuot p.val (iteratedKernel (complexFibreMap C σ) N ss)) 0))
  (b : Module.Basis (Fin ss.length) ℂ (HR (baseHom (complexFibreMap C σ)) (cokernel (iteratedInclusion (complexFibreMap C σ) N ss)) 0))
  (c₀ : GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ)
  (c : ∀ j : Fin ss.length, GeometricComplexPointFibre N (ss[j.val]).val →ₗ[ℂ] ℂ)
local notation "s" => (R).chooseSection
local notation "ab" => (orderedSumBasis a b).map ((R).split s)
local instance : FiniteDimensional ℂ (HR φ (restrictQuot p.val M) 0) :=
  a.finiteDimensional_of_finite
local instance : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
  b.finiteDimensional_of_finite
local instance : FiniteDimensional ℂ
    (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) :=
  (ab).finiteDimensional_of_finite

/-- The actual tail evaluation determinant on its top exterior line. -/
def actualRRSuffixTopEvaluation :
    TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0) →ₗ[ℂ] ℂ :=
  originalEvaluatedTopForm b (LinearMap.pi fun j =>
    (c j).comp (actualRRSuffixPointEvaluation C σ N ss ss[j.val]
      (List.getElem_mem j.isLt)))

/-- The same head/tail support evaluation in original summand order. -/
def actualRRSuffixRowTopEvaluation :
    TopExterior (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) →ₗ[ℂ] ℂ :=
  originalEvaluatedTopForm ab (LinearMap.pi fun j : Fin (1 + ss.length) =>
    match finSumFinEquiv.symm j with
    | .inl _ => c₀.comp (actualRRSuffixPointEvaluation C σ N (p :: ss) p
        (List.mem_cons_self))
    | .inr k => (c k).comp (actualRRSuffixPointEvaluation C σ N (p :: ss) ss[k.val]
        (List.mem_cons_of_mem p (List.getElem_mem k.isLt))))

@[simp] theorem actualRRSuffixTopEvaluation_topDetVector :
    actualRRSuffixTopEvaluation C σ N ss b c (topDetVector b) =
      (actualRRSuffixTailEvaluationMatrix C σ N ss b c).det := by
  rw [actualRRSuffixTopEvaluation, originalEvaluatedTopForm_topDetVector]
  rfl

@[simp] theorem actualRRSuffixRowTopEvaluation_topDetVector :
    actualRRSuffixRowTopEvaluation C σ hSmooth N hN p ss a b c₀ c
      (topDetVector ab) =
      (actualRRSuffixAdaptedEvaluationMatrix C σ hSmooth N hN p ss a b c₀ c).det := by
  rw [actualRRSuffixRowTopEvaluation, originalEvaluatedTopForm_topDetVector]
  symm
  have hd := Matrix.det_submatrix_equiv_self
    (finSumFinEquiv : (Fin 1 ⊕ Fin ss.length) ≃ Fin (1 + ss.length))
    (fun i j : Fin (1 + ss.length) =>
      (LinearMap.pi fun k : Fin (1 + ss.length) =>
        match finSumFinEquiv.symm k with
        | .inl _ => c₀.comp (actualRRSuffixPointEvaluation C σ N (p :: ss) p
            (List.mem_cons_self))
        | .inr t => (c t).comp (actualRRSuffixPointEvaluation C σ N (p :: ss) ss[t.val]
            (List.mem_cons_of_mem p (List.getElem_mem t.isLt)))) (ab j) i)
  rw [← hd]
  congr 1
  ext j k
  rcases j with j | j <;>
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, LinearMap.pi_apply,
      LinearMap.comp_apply] <;> rfl

set_option maxHeartbeats 1000000 in
/-- One exact rowExterior product, on an arbitrary retained tail exterior
vector. There is no division by a coordinate or a chosen vector norm. -/
theorem actualRRSuffixRowTopEvaluation_product
    (v : TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0)) :
    letI : FiniteDimensional ℂ (HR φ (restrictQuot p.val M) 0) :=
      a.finiteDimensional_of_finite
    letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
      b.finiteDimensional_of_finite
    letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) :=
      (ab).finiteDimensional_of_finite
    ‖actualRRSuffixRowTopEvaluation C σ hSmooth N hN p ss a b c₀ c
      (rowExterior R (topDetVector a ⊗ₜ[ℂ] v))‖ =
      ‖c₀ (actualRRSuffixFibreInclusion C σ N ss p
        (supportedH0PointFibre f p.val p.property M (a 0)))‖ *
      ‖actualRRSuffixTopEvaluation C σ N ss b c v‖ := by
  letI : FiniteDimensional ℂ (HR φ (restrictQuot p.val M) 0) :=
    a.finiteDimensional_of_finite
  letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
    b.finiteDimensional_of_finite
  letI : FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N (p :: ss))) 0) :=
    (ab).finiteDimensional_of_finite
  obtain ⟨z, rfl⟩ := topDetVector_spans b v
  simp only [TensorProduct.tmul_smul, map_smul, norm_smul]
  rw [rowExterior_topDetVector R a b s,
    actualRRSuffixRowTopEvaluation_topDetVector,
    actualRRSuffixTopEvaluation_topDetVector,
    actualRRSuffixAdaptedEvaluationMatrix_det_norm]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
