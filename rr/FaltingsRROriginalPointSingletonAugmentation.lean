import FaltingsRRActualPointConeAugmentation
import FaltingsRROriginalCartierPrimalCoefficientCone
import RequestProject.PNSerreDuality.S3BAugmentation
import RequestProject.Archimedean.ProjectiveOriginalScalarPolynomialEquiv

/-! SOURCE ONLY / UNCOMPILED. Evaluate the SAME arithmetic S3B column-zero
augmentation on its actual containing singleton chart. Only Xi is inverted.
The homogeneous twist power is retained, and evaluates to one because the
actual original point has normalized Xi-coordinate one. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Laurent ArithCoh.CechSys
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.TwistGeneration ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical TensorProduct BigOperators
local macro "singletonData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "singletonAug%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPointTotalAugmentation
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "singletonCoeff%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierCoefficientTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "N" => C.dimension
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "GX" => arithmeticSerrePushforward C₀ O hO
local instance : (GX).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
variable (k : (primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E)))
local notation "i" => (singletonData% originalPointChart) C E σ k
local notation "hcoord" => (singletonData% originalPointHomogeneousCoordinates) C E σ k
local notation "PolyR" => MvPolynomial (Fin (N+1)) R
local notation "PolyC" => MvPolynomial (Fin (N+1)) ℂ
local notation "LocR" => Localization.Away (Xprod R N ({i} : Finset (Fin (N+1))))
local notation "LocC" => Localization.Away (Xprod ℂ N ({i} : Finset (Fin (N+1))))
local notation "cL" => (singletonCoeff% cartierCoefficientLaurent) (R := R) (S := ℂ) (n := N)
local notation "evalC" => (singletonAug% originalPointTotalChartLocalizationEvaluation) C E σ k
local notation "evalL" => (singletonAug% originalPointTotalLaurentEvaluation) C E σ k
local notation "ε" => (singletonData% originalPointAmbientEval) C E σ k
local notation "PR" => s3bPolyData R N GX C.dimension_pos
local notation "TR" => s3bTotalCech R N GX C.dimension_pos
local notation "PC" => (singletonData% originalPointPolyData) C σ
local notation "TC" => totT ℂ N PC (allSlots PC) (allSlots_ok PC)

private def originalSingletonLocalizationCoefficients : LocR →+* LocC :=
  IsLocalization.Away.lift (Xprod R N ({i} : Finset (Fin (N+1))))
    (g := (algebraMap PolyC LocC).comp (MvPolynomial.map (algebraMap R ℂ))) (by
      simpa only [RingHom.comp_apply, Xprod, Finset.prod_singleton,
        MvPolynomial.map_X] using
        IsLocalization.Away.algebraMap_isUnit
          (Xprod ℂ N ({i} : Finset (Fin (N+1)))))

private theorem originalSingletonLocalizationCoefficients_ell (t : LocR) :
    ell ({i} : Finset (Fin (N+1)))
      (originalSingletonLocalizationCoefficients C E σ k t) =
        cL (ell ({i} : Finset (Fin (N+1))) t) := by
  have h : (ell (R := ℂ) ({i} : Finset (Fin (N+1)))).comp
      (originalSingletonLocalizationCoefficients C E σ k) =
      (cL).comp (ell (R := R) ({i} : Finset (Fin (N+1)))) := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (Xprod R N ({i} : Finset (Fin (N+1)))))
    ext p
    simp only [RingHom.comp_apply, originalSingletonLocalizationCoefficients,
      IsLocalization.Away.lift_eq, ell_algebraMap]
    rfl
  exact RingHom.congr_fun h t

/-- Both maps out of the ACTUAL singleton localization agree on polynomial
numerators. No evaluation of the whole Laurent ring is used. -/
private theorem originalSingletonLocalizationCoefficients_evaluation (t : LocR) :
    evalC (originalSingletonLocalizationCoefficients C E σ k t) =
      (singletonData% originalPointDehomEval) C E σ k
        (projectiveDehomLift R N i (show Localization.Away (MvPolynomial.X i : PolyR)
          from by simpa only [Xprod, Finset.prod_singleton] using t)) := by
  let rhs : LocR →+* ℂ := by
    simpa only [Xprod, Finset.prod_singleton] using
      ((singletonData% originalPointDehomEval) C E σ k).comp
        (projectiveDehomLift R N i)
  have h : (evalC).comp (originalSingletonLocalizationCoefficients C E σ k) = rhs := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (Xprod R N ({i} : Finset (Fin (N+1)))))
    ext p
    simp only [RingHom.comp_apply, originalSingletonLocalizationCoefficients,
      IsLocalization.Away.lift_eq, singletonAug% originalPointTotalChartLocalizationEvaluation,
      singletonAug% originalPointTotalHomogeneousEvaluation, rhs,
      projectiveDehomLift, IsLocalization.Away.lift_eq]
    rw [singletonData% originalPointDehomEval_polynomial]
    exact MvPolynomial.eval_map (algebraMap R ℂ) hcoord p
  exact RingHom.congr_fun h t

/-- Evaluation of the original section Laurent coordinate is evaluation
of its original chart coefficient. Xi^n, including negative n, maps to one. -/
private theorem originalSingletonSection_evaluation (n : ℤ)
    (s : Γ(PNTwist R N n, stdInter R N ({i} : Finset (Fin (N+1))))) :
    evalL ⟨cL (toLaurentAlg (Λ n (Finset.singleton_nonempty i) s)), by
      refine ⟨originalSingletonLocalizationCoefficients C E σ k
        (secDeg n (Finset.singleton_nonempty i) s), ?_⟩
      exact originalSingletonLocalizationCoefficients_ell C E σ k _⟩ =
    ε (twistCoord n i (by simp [stdInter, stdOpen, standardOpen]) s) := by
  let t : LocR := secDeg n (Finset.singleton_nonempty i) s
  have he := originalSingletonLocalizationCoefficients_ell C E σ k t
  change evalL ⟨cL (ell ({i} : Finset (Fin (N+1))) t), _⟩ = _
  rw [← he, singletonAug% originalPointTotalLaurentEvaluation_ell,
    originalSingletonLocalizationCoefficients_evaluation]
  let u : (Localization.Away (MvPolynomial.X i : PolyR))ˣ :=
    ArithCoh.PN.frameUnit (show (MvPolynomial.X i : PolyR) = MvPolynomial.X i * 1 by simp)
  let η := projectiveDehomLift R N i
  have hu : Units.map η.toMonoidHom u = 1 := by
    apply Units.ext
    change η (algebraMap PolyR _ (MvPolynomial.X i)) = 1
    simp [η, projectiveDehomLift, IsLocalization.Away.lift_eq]
  have hun : η ((u ^ n : (Localization.Away (MvPolynomial.X i : PolyR))ˣ) :
      Localization.Away (MvPolynomial.X i : PolyR)) = 1 := by
    change ((Units.map η.toMonoidHom (u ^ n)) : _) = 1
    rw [map_zpow, hu, one_zpow]
    rfl
  simp only [t, secDeg, AddMonoidHom.comp_apply, Finset.min'_singleton, sectionEquiv_val,
    frameN, Xprod, Finset.prod_singleton, Finset.erase_singleton,
    Finset.prod_empty, twistCoord_res, twistRes_refl]
  rw [map_mul, hun, mul_one]
  exact (singletonData% originalPointDehomEval_section) C E σ k _

/-- The scalar-extended ORIGINAL Laurent singleton reads exactly the
coefficient of the ORIGINAL reconstructed arithmetic section. -/
theorem originalPointPrimalSingletonValue_coefficients (b : (TR).X 0)
    (a : Fin ((singletonData% originalRank) C 0)) :
    originalPointPrimalSingletonValue C E σ k
      ((singletonCoeff% cartierCoefficientTerm) (S := ℂ) PR 0 b) a =
    ε (twistCoord (-((singletonData% originalDegree) C 0 : ℤ)) i
      (by simp [stdInter, stdOpen, standardOpen])
      ((twistSumπ R N (fun _ : Fin ((singletonData% originalRank) C 0) =>
        -((singletonData% originalDegree) C 0 : ℤ)) a).app _
        ((s3bColumnActual R N GX C.dimension_pos 0 0 0 (by omega) b).val {i}))) := by
  have hc := congrArg (fun q => (q a).val {i})
    (s3bColumnActual_laurent R N GX C.dimension_pos 0 0 0 (by omega) b)
  change ΛC (-((singletonData% originalDegree) C 0 : ℤ))
      (fun I => (twistSumπ R N _ a).app _
        ((s3bColumnActual R N GX C.dimension_pos 0 0 0 (by omega) b).val I)) {i} =
      b.val 0 a {i} at hc
  rw [ΛC_pos _ _ (Finset.singleton_nonempty i)] at hc
  unfold originalPointPrimalSingletonValue
  change evalL ⟨cL (toLaurentAlg (b.val 0 a {i})), _⟩ = _
  rw [← hc]
  exact originalSingletonSection_evaluation C E σ k _ _

/-- The actual arithmetic augmentation section has the SAME alpha expansion.
This is resolutionπ applied to the original twist frame decomposition. -/
theorem originalPointS3BAugmentation_singleton (b : (TR).X 0) :
    (singletonData% originalPointScalar) C E σ k
      (show Γ(C.X, C.embedding ⁻¹ᵁ standardOpen R N i) from by
        simpa only [s3bAugmentationNatLinear, LinearMap.comp_apply,
          moduleCechLinearMap_apply, stdInter, Finset.inf_singleton] using
          (s3bAugmentationNatLinear R N GX C.dimension_pos 0 b).val {i}) =
    ∑ a : Fin ((singletonData% originalRank) C 0),
      (singletonData% originalPointAlpha) C E σ k a *
        originalPointPrimalSingletonValue C E σ k
          ((singletonCoeff% cartierCoefficientTerm) (S := ℂ) PR 0 b) a := by
  let s := (s3bColumnActual R N GX C.dimension_pos 0 0 0 (by omega) b).val {i}
  let c := fun a : Fin ((singletonData% originalRank) C 0) =>
    twistCoord (-((singletonData% originalDegree) C 0 : ℤ)) i
      (by simp [stdInter, stdOpen, standardOpen]) ((twistSumπ R N _ a).app _ s)
  have hs : s = ∑ a, c a •
      (show Γ(resolutionTerm R N GX 0, stdInter R N ({i} : Finset (Fin (N+1)))) from by
        simpa only [stdInter, Finset.inf_singleton] using
          (singletonData% originalResolutionFrame) C E σ k 0 a) := by
    rw [twistSum_app_decomp]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    apply (twistCoord (-((singletonData% originalDegree) C 0 : ℤ)) i
      (by simp [stdInter, stdOpen, standardOpen])).injective
    simp only [map_smul, singletonData% originalResolutionFrame, chartFrame,
      LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rfl
  change (singletonData% originalPointScalar) C E σ k ((resolutionπ R N GX 0).app _ s) = _
  rw [hs, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Scheme.Modules.Hom.app_smul, map_mul]
  change (singletonData% originalPointScalar) C E σ k (C.embedding.app _ (c a)) *
      (singletonData% originalPointAlpha) C E σ k a = _
  rw [← singletonData% originalPointAmbientEval_native,
    originalPointPrimalSingletonValue_coefficients]
  exact mul_comm _ _
/-- Additivity in the actual singleton cochain, before cohomology. -/
theorem originalPointPrimalSingletonValue_add (b c : (TC).X 0)
    (a : Fin ((singletonData% originalRank) C 0)) :
    originalPointPrimalSingletonValue C E σ k (b+c) a =
      originalPointPrimalSingletonValue C E σ k b a +
        originalPointPrimalSingletonValue C E σ k c a := by
  change evalL (_ + _) = evalL _ + evalL _
  exact map_add _ _ _

/-- The fixed singleton evaluation is complex linear; constants are the
actual constant polynomials in the same Xi-localization. -/
theorem originalPointPrimalSingletonValue_smul (z : ℂ) (b : (TC).X 0)
    (a : Fin ((singletonData% originalRank) C 0)) :
    originalPointPrimalSingletonValue C E σ k (z • b) a =
      z * originalPointPrimalSingletonValue C E σ k b a := by
  let c : (ell (R := ℂ) ({i} : Finset (Fin (N+1)))).range :=
    ⟨polyToL ℂ N (MvPolynomial.C z),
      ⟨algebraMap _ _ (MvPolynomial.C z),ell_algebraMap _ _⟩⟩
  have hc : evalL c = z := by
    dsimp only [c]
    rw [singletonAug% originalPointTotalLaurentEvaluation_polynomial]
    exact MvPolynomial.eval₂Hom_C _ _ _
  change evalL ⟨toLaurentAlg ((z • b).val 0 a {i}),_⟩ = _
  have hm : (⟨toLaurentAlg ((z • b).val 0 a {i}),_⟩ :
      (ell (R := ℂ) ({i} : Finset (Fin (N+1)))).range) =
      c * ⟨toLaurentAlg (b.val 0 a {i}),
        (singletonAug% originalPointTotalLaurent_mem_range) C E σ k _
          (((b.property 0 a).1 (by
            simpa only [allSlots,singletonData% originalPointPolyData,s3bPolyData,
              s3bRank_nat] using a.isLt)).1 {i})⟩ := by
    apply Subtype.ext
    simp only [c, polyToL_C, Submodule.coe_smul, Pi.smul_apply]
    exact (Algebra.smul_def z (toLaurentAlg (b.val 0 a {i}))).symm
  rw [hm, map_mul, hc]
  rfl

/-- Linearity of the already fixed cone augmentation follows from its
actual Alpha formula, not from a chosen supported evaluation. -/
theorem originalPointConeAugmentation_add
    (x y : (originalCartierTotalPrimalCone C E σ).X 0) :
    originalPointConeAugmentation C E σ k (x+y) =
      originalPointConeAugmentation C E σ k x +
        originalPointConeAugmentation C E σ k y := by
  simp only [originalPointConeAugmentation_alpha,map_add,
    originalPointPrimalSingletonValue_add,mul_add,Finset.sum_add_distrib]

theorem originalPointConeAugmentation_smul (z : ℂ)
    (x : (originalCartierTotalPrimalCone C E σ).X 0) :
    originalPointConeAugmentation C E σ k (z • x) =
      z * originalPointConeAugmentation C E σ k x := by
  simp only [originalPointConeAugmentation_alpha,map_smul,
    originalPointPrimalSingletonValue_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

end ArithCoh.Faltings.RRPointOriginalApplication
