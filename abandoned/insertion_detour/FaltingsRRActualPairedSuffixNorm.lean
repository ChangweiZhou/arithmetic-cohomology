import FaltingsRROriginalSupportEmptyInsertion
import FaltingsRRActualSuffixGreenRatio
import Mathlib.Tactic.LinearCombination

/-! SOURCE ONLY / UNCOMPILED. The paired N/unit application of the original
supported filtration. The actual adapted bases serve only as test generators;
the evaluated determinant is the actual support evaluation. The common Green
factors cancel directly, so no independent V_E theorem or metric premise is
introduced. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped Classical TensorProduct
local macro "pairedNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
local notation "Pt" => ComplexRationalPoint C σ
local instance : IsProper f := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 f :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth

/-- The SAME row-adapted generators, starting with the actual empty quotient.
Only equality of the two natural-number sums is used to reindex. -/
def actualRRAdaptedSuffixBasis (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) :
    (ss : List Pt) → Module.Basis (Fin ss.length) ℂ
      (HR φ (cokernel (iteratedInclusion f N ss)) 0)
  | [] => actualRRSuffixEmptyH0Basis C σ N
  | p :: ss =>
      let a := actualRRSuffixHeadBasis C σ hSmooth N hN p ss
      let b := actualRRAdaptedSuffixBasis N hN ss
      let R := actualRRSuffixH0Row C σ hSmooth N hN p ss
      ((orderedSumBasis a b).map (R.split R.chooseSection)).reindex
        (finCongr (Nat.add_comm 1 ss.length))

local instance (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (ss : List Pt) :
    FiniteDimensional ℂ (HR φ (cokernel (iteratedInclusion f N ss)) 0) :=
  (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss).finiteDimensional_of_finite

/-- This is the determinant of the literal support evaluations, not a norm
chosen on the quotient exterior line. -/
def actualRREvaluatedSuffixForm (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (l : ∀ p : Pt, GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ) (ss : List Pt) :
    TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0) →ₗ[ℂ] ℂ :=
  actualRRSuffixTopEvaluation C σ N ss (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)
    (fun j => l ss[j.val])

/-- The recursively adapted vector is the existing rowExterior value. -/
theorem actualRRAdaptedSuffixBasis_vector_cons
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (p : Pt) (ss : List Pt) :
    letI := supportedH0PointFibre_finite f p.val p.property _
      (iteratedKernel_locallyRankOne f N hN ss)
    topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN (p :: ss)) =
      rowExterior (actualRRSuffixH0Row C σ hSmooth N hN p ss)
        (topDetVector (actualRRSuffixHeadBasis C σ hSmooth N hN p ss) ⊗ₜ[ℂ]
          topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)) := by
  rw [actualRRAdaptedSuffixBasis, topDetVector_reindex_finCongr]
  exact (rowExterior_topDetVector _ _ _ _).symm

/-- The exact triangular determinant calculation, now on the SAME suffix
basis and list-indexed evaluation used at every stage of the recursion. -/
theorem actualRREvaluatedSuffixForm_cons
    (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
    (l : ∀ p : Pt, GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ) (p : Pt) (ss : List Pt) :
    ‖actualRREvaluatedSuffixForm C σ hSmooth N hN l (p :: ss)
      (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN (p :: ss)))‖ =
    ‖l p (actualRRSuffixFibreInclusion C σ N ss p
      (supportedH0PointFibre f p.val p.property (iteratedKernel f N ss)
        (actualRRSuffixHeadBasis C σ hSmooth N hN p ss 0)))‖ *
    ‖actualRREvaluatedSuffixForm C σ hSmooth N hN l ss
      (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss))‖ := by
  let a := actualRRSuffixHeadBasis C σ hSmooth N hN p ss
  let b := actualRRAdaptedSuffixBasis C σ hSmooth N hN ss
  let b' := actualRRAdaptedSuffixBasis C σ hSmooth N hN (p :: ss)
  let e := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 ss.length))
  let T : Matrix (Fin (p :: ss).length) (Fin (p :: ss).length) ℂ := fun j k =>
    l ((p :: ss)[j.val]) (actualRRSuffixPointEvaluation C σ N (p :: ss)
      ((p :: ss)[j.val]) (List.getElem_mem j.isLt) (b' k))
  have hT : T.submatrix e e =
      actualRRSuffixAdaptedEvaluationMatrix C σ hSmooth N hN p ss a b
        (l p) (fun j => l ss[j.val]) := by
    ext j k
    rcases j with j | j
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [T, e, Matrix.submatrix_apply, Equiv.trans_apply,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_castAdd,
        List.getElem_cons_zero, b', actualRRAdaptedSuffixBasis,
        Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        actualRRSuffixAdaptedEvaluationMatrix]
    · simp only [T, e, Matrix.submatrix_apply, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finCongr_apply, Fin.val_natAdd,
        Nat.add_comm 1, List.getElem_cons_succ, b', actualRRAdaptedSuffixBasis,
        Module.Basis.reindex_apply, Equiv.symm_apply_apply,
        actualRRSuffixAdaptedEvaluationMatrix]
  have hd := Matrix.det_submatrix_equiv_self e T
  rw [hT] at hd
  change ‖originalEvaluatedTopForm b' _ (topDetVector b')‖ = _
  rw [originalEvaluatedTopForm_topDetVector]
  change ‖T.det‖ = _
  rw [← hd, actualRRSuffixAdaptedEvaluationMatrix_det_norm]
  rfl

/-- Stored coordinate/coefficient data evaluated as a linear coordinate. -/
def actualRRWeightedPointCoordinate
    {N : (complexFibre C σ).Modules} (p : Pt)
    (c : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ) (w : ℝ) :
    GeometricComplexPointFibre N p.val →ₗ[ℂ] ℂ :=
  (w : ℂ)⁻¹ • c.toLinearMap

/-- Literal existing weighted-core norm, not a metric compatibility premise. -/
theorem actualRRWeightedPointCoordinate_norm
    {N : (complexFibre C σ).Modules} (p : Pt)
    (c : GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (w : ℝ) (hw : 0 < w) (x : GeometricComplexPointFibre N p.val) :
    coreNorm (geometricFibreWeightedHermitianCore N p.val c w hw) x =
      ‖actualRRWeightedPointCoordinate C σ p c w x‖ := by
  have hn := geometricFibreWeightedHermitianCore_norm N p.val c w hw x
  change coreNorm (geometricFibreWeightedHermitianCore N p.val c w hw) x = ‖c x‖ / w at hn
  rw [hn]
  simp only [actualRRWeightedPointCoordinate, LinearMap.smul_apply,
    LinearEquiv.coe_coe, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hw, div_eq_mul_inv, mul_comm]

local instance : TopologicalSpace Pt := complexRationalPointTopology C σ
variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Paired total insertion, on the actual recursively adapted quotient
vectors. Each induction step uses the original transitivity, existing
pointDownNorm_isometry, actual support determinant, and the COMMON Green
factor cancellation. Neither quotient metric nor insertion isometry is an
input. The caller supplies only its stored coordinate/coefficient data. -/
theorem actualRRPairedSuffixNorm_basis
    (N M : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (cN : ∀ p : Pt, GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (wN : Pt → ℝ) (hwN : ∀ p, 0 < wN p)
    (cM : ∀ p : Pt, GeometricComplexPointFibre M p.val ≃ₗ[ℂ] ℂ)
    (wM : Pt → ℝ) (hwM : ∀ p, 0 < wM p)
    (ηN : (pairedNorm% actualRRNormPacket) C σ N)
    (ηM : (pairedNorm% actualRRNormPacket) C σ M)
    (ss : List Pt) (hss : ss.Nodup)
    (zN : pointLambda C σ (iteratedKernel f N ss))
    (zM : pointLambda C σ (iteratedKernel f M ss)) :
    let CN := fun p => geometricFibreWeightedHermitianCore N p.val (cN p) (wN p) (hwN p)
    let CM := fun p => geometricFibreWeightedHermitianCore M p.val (cM p) (wM p) (hwM p)
    let LN := fun p => actualRRWeightedPointCoordinate C σ p (cN p) (wN p)
    let LM := fun p => actualRRWeightedPointCoordinate C σ p (cM p) (wM p)
    let downN := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN ηN ss hss
    let downM := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected M hM CM ηM ss hss
    let qN := topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss)
    let qM := topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth M hM ss)
    ηN.val (actualRRSuffixInsertion C σ hSmooth N hN ss (zN ⊗ₜ[ℂ] qN)) * downM.val zM *
        ‖actualRREvaluatedSuffixForm C σ hSmooth M hM LM ss qM‖ =
      ηM.val (actualRRSuffixInsertion C σ hSmooth M hM ss (zM ⊗ₜ[ℂ] qM)) * downN.val zN *
        ‖actualRREvaluatedSuffixForm C σ hSmooth N hN LN ss qN‖ := by
  let CN := fun p => geometricFibreWeightedHermitianCore N p.val (cN p) (wN p) (hwN p)
  let CM := fun p => geometricFibreWeightedHermitianCore M p.val (cM p) (wM p) (hwM p)
  let LN := fun p => actualRRWeightedPointCoordinate C σ p (cN p) (wN p)
  let LM := fun p => actualRRWeightedPointCoordinate C σ p (cM p) (wM p)
  induction ss generalizing zN zM with
  | nil =>
      simp only [actualRRAdaptedSuffixBasis, actualRRSuffixInsertion_empty,
        pairedNorm% actualRROrderedDownNorm, actualRREvaluatedSuffixForm,
        actualRRSuffixTopEvaluation, originalEvaluatedTopForm_empty, norm_one, mul_one]
      exact mul_comm _ _
  | cons p ss ih =>
      have hs := (List.nodup_cons.mp hss).2
      have hp := (List.nodup_cons.mp hss).1
      let NN := iteratedKernel f N ss
      let MM := iteratedKernel f M ss
      let hNN := iteratedKernel_locallyRankOne f N hN ss
      let hMM := iteratedKernel_locallyRankOne f M hM ss
      letI : FiniteDimensional ℂ (pointH C σ NN 0) := complexFibre_line_cohomology_finite C σ NN hNN 0
      letI : FiniteDimensional ℂ (pointH C σ NN 1) := complexFibre_line_cohomology_finite C σ NN hNN 1
      letI : FiniteDimensional ℂ (pointH C σ MM 0) := complexFibre_line_cohomology_finite C σ MM hMM 0
      letI : FiniteDimensional ℂ (pointH C σ MM 1) := complexFibre_line_cohomology_finite C σ MM hMM 1
      let aN := actualRRSuffixHeadBasis C σ hSmooth N hN p ss
      let aM := actualRRSuffixHeadBasis C σ hSmooth M hM p ss
      let vN := supportedH0PointFibre f p.val p.property NN (aN 0)
      let vM := supportedH0PointFibre f p.val p.property MM (aM 0)
      let κN := coreNorm ((pairedNorm% actualRRDistinctSuffixPointCore) C σ hSmooth P A hConnected N CN ss p hp)
      let κM := coreNorm ((pairedNorm% actualRRDistinctSuffixPointCore) C σ hSmooth P A hConnected M CM ss p hp)
      let ηNT := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN ηN ss hs
      let ηMT := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected M hM CM ηM ss hs
      let zN' := complexPointGeometricInsertion C σ p NN hNN (zN ⊗ₜ[ℂ] vN)
      let zM' := complexPointGeometricInsertion C σ p MM hMM (zM ⊗ₜ[ℂ] vM)
      have h := ih hs zN' zM'
      have hn := pointDownNorm_isometry C σ p NN hNN ηNT.val κN ηNT.property.1
        (coreNorm_smul _) (ActualDoubleDownNorm.coreNorm_pos _) zN vN
      have hm := pointDownNorm_isometry C σ p MM hMM ηMT.val κM ηMT.property.1
        (coreNorm_smul _) (ActualDoubleDownNorm.coreNorm_pos _) zM vM
      change ηNT.val zN' = _ at hn
      change ηMT.val zM' = _ at hm
      dsimp only at h
      rw [hn, hm] at h
      have hg := actualRRSuffixGreenRatio C σ hSmooth P A hConnected N M CN CM ss p hp vN vM
      rw [actualRRWeightedPointCoordinate_norm C σ p (cN p) (wN p) (hwN p),
        actualRRWeightedPointCoordinate_norm C σ p (cM p) (wM p) (hwM p)] at hg
      have hk : κM vM ≠ 0 := ne_of_gt (ActualDoubleDownNorm.coreNorm_pos _ _
        ((supportedH0PointFibre f p.val p.property MM).map_ne_zero_iff.mpr (aM.ne_zero 0)))
      dsimp only
      rw [actualRREvaluatedSuffixForm_cons, actualRREvaluatedSuffixForm_cons,
        actualRRAdaptedSuffixBasis_vector_cons, actualRRAdaptedSuffixBasis_vector_cons,
        actualRRSuffixInsertion_norm_cons C σ hSmooth N hN p ss ηN.val ηN.property.1,
        actualRRSuffixInsertion_norm_cons C σ hSmooth M hM p ss ηM.val ηM.property.1,
        actualRRSuffixHeadBasis_fibre, actualRRSuffixHeadBasis_fibre]
      change _ * (pointDownNorm C σ p MM hMM ηMT.val κM zM) *
          (‖LM p (actualRRSuffixFibreInclusion C σ M ss p vM)‖ * _) =
        _ * (pointDownNorm C σ p NN hNN ηNT.val κN zN) *
          (‖LN p (actualRRSuffixFibreInclusion C σ N ss p vN)‖ * _)
      apply (mul_right_cancel₀ hk)
      linear_combination
        ‖LM p (actualRRSuffixFibreInclusion C σ M ss p vM)‖ * h +
        (ηM.val (actualRRSuffixInsertion C σ hSmooth M hM ss
          (zM' ⊗ₜ[ℂ] topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth M hM ss))) *
          pointDownNorm C σ p NN hNN ηNT.val κN zN *
          ‖actualRREvaluatedSuffixForm C σ hSmooth N hN LN ss
            (topDetVector (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss))‖) * hg

/-- Extend the SAME scalar product from its actual adapted generators to any
retained numerator/unit quotient vectors. This is only one-dimensional
exterior linearity, not a newly supplied quotient norm. -/
theorem actualRRPairedSuffixNorm
    (N M : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (cN : ∀ p : Pt, GeometricComplexPointFibre N p.val ≃ₗ[ℂ] ℂ)
    (wN : Pt → ℝ) (hwN : ∀ p, 0 < wN p)
    (cM : ∀ p : Pt, GeometricComplexPointFibre M p.val ≃ₗ[ℂ] ℂ)
    (wM : Pt → ℝ) (hwM : ∀ p, 0 < wM p)
    (ηN : (pairedNorm% actualRRNormPacket) C σ N)
    (ηM : (pairedNorm% actualRRNormPacket) C σ M)
    (ss : List Pt) (hss : ss.Nodup)
    (zN : pointLambda C σ (iteratedKernel f N ss))
    (zM : pointLambda C σ (iteratedKernel f M ss))
    (uN : TopExterior (HR φ (cokernel (iteratedInclusion f N ss)) 0))
    (uM : TopExterior (HR φ (cokernel (iteratedInclusion f M ss)) 0)) :
    let CN := fun p => geometricFibreWeightedHermitianCore N p.val (cN p) (wN p) (hwN p)
    let CM := fun p => geometricFibreWeightedHermitianCore M p.val (cM p) (wM p) (hwM p)
    let LN := fun p => actualRRWeightedPointCoordinate C σ p (cN p) (wN p)
    let LM := fun p => actualRRWeightedPointCoordinate C σ p (cM p) (wM p)
    let downN := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected N hN CN ηN ss hss
    let downM := (pairedNorm% actualRROrderedDownNorm) C σ hSmooth P A hConnected M hM CM ηM ss hss
    ηN.val (actualRRSuffixInsertion C σ hSmooth N hN ss (zN ⊗ₜ[ℂ] uN)) * downM.val zM *
        ‖actualRREvaluatedSuffixForm C σ hSmooth M hM LM ss uM‖ =
      ηM.val (actualRRSuffixInsertion C σ hSmooth M hM ss (zM ⊗ₜ[ℂ] uM)) * downN.val zN *
        ‖actualRREvaluatedSuffixForm C σ hSmooth N hN LN ss uN‖ := by
  obtain ⟨r, rfl⟩ := topDetVector_spans (actualRRAdaptedSuffixBasis C σ hSmooth N hN ss) uN
  obtain ⟨s, rfl⟩ := topDetVector_spans (actualRRAdaptedSuffixBasis C σ hSmooth M hM ss) uM
  have h := actualRRPairedSuffixNorm_basis C σ hSmooth P A hConnected
    N M hN hM cN wN hwN cM wM hwM ηN ηM ss hss zN zM
  simp only [TensorProduct.tmul_smul, map_smul, ηN.property.1, ηM.property.1, norm_smul]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    congrArg (fun t : ℝ => (‖r‖ * ‖s‖) * t) h
end ArithCoh.Faltings.RiemannRochConstruction
