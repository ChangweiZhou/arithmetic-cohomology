import FaltingsRRSuffixInsertionAbsolute
import FaltingsRRActualSupportGramDeterminant
import FaltingsRRActualSupportFrameScalarApplication

/-! SOURCE ONLY / UNCOMPILED. The complete original support evaluation is
applied to the retained frame. The ordered quotient map is the already fixed
map, and simultaneous equality reindexing preserves its determinant. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "ss" => primeHorizontalOrderedPoints C E σ
local notation "Pt" => ComplexRationalPoint C σ

/-- The same original ordered quotient isomorphism, on H0. -/
def actualRRFullSupportQuotientH0 (N : C.X.Modules) (hN : LocallyRankOne N) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    HR φ (cokernel (iteratedInclusion f (complexLine C σ N) ss)) 0 ≃ₗ[ℂ]
      HR φ (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cohomologyEquiv φ (primeHorizontalOrderedQuotientIso C E σ (complexLine C σ N)
    (complexLine_locallyRankOne C σ N hN)) 0

def actualRRFullSupportQuotientExterior (N : C.X.Modules) (hN : LocallyRankOne N) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  topExteriorTransport (actualRRFullSupportQuotientH0 C E σ N hN)

/-- The literal suffix component readback, with its same quotient iso spelling. -/
theorem actualRRFullSupportQuotientH0_evaluation (N : C.X.Modules) (hN : LocallyRankOne N)
    (i : J)
    (x : HR φ (cokernel (iteratedInclusion f (complexLine C σ N) ss)) 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRSuffixPointEvaluation C σ (complexLine C σ N) ss
      (primeHorizontalOriginalPoint C E σ i) (by
        classical
        simp only [primeHorizontalOrderedPoints, List.mem_ofFn]
        exact ⟨Fintype.equivFin J i, by simp⟩) x =
      actualRRRestrictionPointEvaluation C E σ N i
        (actualRRFullSupportQuotientH0 C E σ N hN x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := actualRRSuffixPointEvaluation_full_original C E σ N i x
  simpa only [actualRRFullSupportQuotientH0, cohomologyEquiv,
    primeHorizontalOrderedQuotientIso_hom] using h

/-- Full-list exterior evaluation on ANY retained original quotient frame.
The only index input is its proved length equality. No scalar change or norm
compatibility is assumed. -/
theorem actualRRFullSupportFrameEvaluation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (N : C.X.Modules) (hN : LocallyRankOne N)
    {n : ℕ}
    (b : Module.Basis (Fin n) ℂ
      (HR φ (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0))
    (hn : n = Fintype.card J)
    (l : ∀ p : Pt, GeometricComplexPointFibre (complexLine C σ N) p.val →ₗ[ℂ] ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ‖actualRREvaluatedSuffixForm C σ hSmooth (complexLine C σ N)
        (complexLine_locallyRankOne C σ N hN) l ss
      ((actualRRFullSupportQuotientExterior C E σ N hN).symm (topDetVector b))‖ =
    ‖Matrix.det (fun i k : Fin n =>
      l (primeHorizontalOriginalPoint C E σ ((Fintype.equivFin J).symm (finCongr hn i)))
        (actualRRRestrictionPointEvaluation C E σ N
          ((Fintype.equivFin J).symm (finCongr hn i)) (b k)) : Matrix (Fin n) (Fin n) ℂ)‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e := actualRRFullSupportQuotientH0 C E σ N hN
  have hlen : n = (ss).length := by simpa only [primeHorizontalOrderedPoints, List.length_ofFn] using hn
  let bn := (b.map e.symm).reindex (finCongr hlen)
  let bs := actualRRAdaptedSuffixBasis C σ hSmooth (complexLine C σ N)
    (complexLine_locallyRankOne C σ N hN) ss
  have hb : (actualRRFullSupportQuotientExterior C E σ N hN).symm (topDetVector b) =
      topDetVector bn := by
    apply (actualRRFullSupportQuotientExterior C E σ N hN).injective
    rw [LinearEquiv.apply_symm_apply]
    dsimp only [bn, actualRRFullSupportQuotientExterior]
    rw [topDetVector_reindex_finCongr, topExteriorTransport_topDetVector]
    congr 1
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp only [Module.Basis.map_apply]
    exact (e.apply_symm_apply (b i)).symm
  rw [hb]
  change ‖originalEvaluatedTopForm bs _ (topDetVector bn)‖ = _
  rw [originalEvaluatedTopForm_basis_independent bs bn,
    originalEvaluatedTopForm_topDetVector]
  let T : Matrix (Fin (ss).length) (Fin (ss).length) ℂ := fun i k =>
    l (ss[i.val]'i.isLt) (actualRRSuffixPointEvaluation C σ (complexLine C σ N) ss (ss[i.val]'i.isLt)
      (List.getElem_mem i.isLt) (bn k))
  change ‖T.det‖ = _
  have hT : T.submatrix (finCongr hlen) (finCongr hlen) =
      (fun i k : Fin n =>
        l (primeHorizontalOriginalPoint C E σ ((Fintype.equivFin J).symm (finCongr hn i)))
          (actualRRRestrictionPointEvaluation C E σ N
            ((Fintype.equivFin J).symm (finCongr hn i)) (b k)) : Matrix (Fin n) (Fin n) ℂ) := by
    ext i k
    have hi : (ss[(finCongr hlen i).val]'(finCongr hlen i).isLt) =
        primeHorizontalOriginalPoint C E σ ((Fintype.equivFin J).symm (finCongr hn i)) := by
      simp only [primeHorizontalOrderedPoints, List.getElem_ofFn, finCongr_apply]
      rfl
    have key : ∀ (q q' : Pt) (hqq : q = q') (hq : q ∈ ss)
        (x : HR φ (cokernel (iteratedInclusion f (complexLine C σ N) ss)) 0)
        (y : GeometricComplexPointFibre (complexLine C σ N) q'.val),
        (∀ hq' : q' ∈ ss, actualRRSuffixPointEvaluation C σ (complexLine C σ N) ss q' hq' x = y) →
        l q (actualRRSuffixPointEvaluation C σ (complexLine C σ N) ss q hq x) = l q' y := by
      intro q q' hqq hq x y hy
      subst hqq
      rw [hy hq]
    simp only [T, Matrix.submatrix_apply, bn, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply, Module.Basis.map_apply]
    refine key _ _ hi _ _ _ (fun _ => ?_)
    rw [actualRRFullSupportQuotientH0_evaluation C E σ N hN ((Fintype.equivFin J).symm (finCongr hn i))]
    exact congrArg _ (e.apply_symm_apply (b k))
  have hd := Matrix.det_submatrix_equiv_self (finCongr hlen) T
  rw [hT] at hd
  exact congrArg norm hd.symm
end ArithCoh.Faltings.RiemannRochConstruction
