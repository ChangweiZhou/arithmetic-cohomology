import FaltingsRROriginalPointSingletonAugmentation
import FaltingsRRPointOriginalData36
import RequestProject.SerreLambda.CommonTwistDualTotalComparison
import RequestProject.SerreLambda.AffineLineCoefficientFrames
import FaltingsRROriginalCartierPrimalCoefficientCone
import RequestProject.PNSerreDuality.S3BAugmentation
import RequestProject.Archimedean.ProjectiveOriginalScalarPolynomialEquiv

/-! SOURCE ONLY / UNCOMPILED. The original singleton localization BEFORE
point evaluation. This is the actual Xi=1 map into the original affine
polynomial ring. It is used to localize the unchanged kappa/H Laurent
cochains; no non-denominator coordinate is inverted. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Laurent ArithCoh.CechSys
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.TwistGeneration ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical TensorProduct BigOperators
local macro "singletonData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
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
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
variable (k : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E))))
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


local macro "singletonOriginal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalPointSingletonAugmentation
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local notation "T" => (singletonData% originalPointAffineRing) C
local notation "d₀" => (singletonData% originalPointAffineDehom) C E σ k

/-- Original homogeneous dehomogenization on exactly the containing Xi chart. -/
def originalCartierSingletonLocalizationDehom :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    LocC →+* T :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  IsLocalization.Away.lift (Xprod ℂ N ({i} : Finset (Fin (N+1))))
    (g := d₀) (by
      simp [singletonData% originalPointAffineDehom,Xprod,Fin.insertNth_apply_same])

/-- The actual singleton Laurent coordinate ring, not the full Laurent ring. -/
def originalCartierSingletonLaurentDehom :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ell (R := ℂ) ({i} : Finset (Fin (N+1)))).range →+* T :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalCartierSingletonLocalizationDehom C E σ k).comp
    ((singletonAug% originalPointTotalLaurentRangeEquiv) C E σ k).symm.toRingHom

theorem originalCartierSingletonLaurentDehom_ell (t : LocC) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierSingletonLaurentDehom C E σ k
      ⟨ell ({i} : Finset (Fin (N+1))) t,⟨t,rfl⟩⟩ =
    originalCartierSingletonLocalizationDehom C E σ k t := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change originalCartierSingletonLocalizationDehom C E σ k
    (((singletonAug% originalPointTotalLaurentRangeEquiv) C E σ k).symm
      (((singletonAug% originalPointTotalLaurentRangeEquiv) C E σ k) t)) = _
  rw [RingEquiv.symm_apply_apply]

theorem originalCartierSingletonLaurentDehom_polynomial (f : PolyC) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierSingletonLaurentDehom C E σ k
      ⟨polyToL ℂ N f,⟨algebraMap _ _ f,ell_algebraMap _ f⟩⟩ = d₀ f := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := originalCartierSingletonLaurentDehom_ell C E σ k (algebraMap _ _ f)
  simpa only [ell_algebraMap,originalCartierSingletonLocalizationDehom,
    IsLocalization.Away.lift_eq] using h

/-- The same actual coefficient extension/localization square as for point
evaluation, now in the entire affine polynomial ring. -/
private theorem cartierSingletonLocalizationDehom_coefficients (t : LocR) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierSingletonLocalizationDehom C E σ k
      ((singletonOriginal% originalSingletonLocalizationCoefficients) C E σ k t) =
    (singletonData% originalPointAffineDehomSection) C E σ k
      (projectiveDehomLift R N i (show Localization.Away (MvPolynomial.X i : PolyR)
        from by simpa only [Xprod,Finset.prod_singleton] using t)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let rhs : LocR →+* T := by
    simpa only [Xprod,Finset.prod_singleton] using
      ((singletonData% originalPointAffineDehomSection) C E σ k).comp
        (projectiveDehomLift R N i)
  have h : (originalCartierSingletonLocalizationDehom C E σ k).comp
      ((singletonOriginal% originalSingletonLocalizationCoefficients) C E σ k) = rhs := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (Xprod R N ({i} : Finset (Fin (N+1)))))
    ext f
    simp only [RingHom.comp_apply,singletonOriginal% originalSingletonLocalizationCoefficients,
      originalCartierSingletonLocalizationDehom,IsLocalization.Away.lift_eq,
      rhs,projectiveDehomLift]
    exact ((singletonData% originalPointAffineDehomSection_polynomial) C E σ k f).symm
  exact RingHom.congr_fun h t

/-- BEFORE germ or residue, the scalar-extended original section Laurent
coefficient is its original affine coordinate under originalToPolynomial.
The signed omega twist and every source twist are covered by arbitrary n. -/
theorem originalCartierSingletonLaurentDehom_section (n : ℤ)
    (s : Γ(PNTwist R N n,stdInter R N ({i} : Finset (Fin (N+1))))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierSingletonLaurentDehom C E σ k
      ⟨cL (toLaurentAlg (Λ n (Finset.singleton_nonempty i) s)), by
        refine ⟨(singletonOriginal% originalSingletonLocalizationCoefficients)
          C E σ k (secDeg n (Finset.singleton_nonempty i) s), ?_⟩
        exact (singletonOriginal% originalSingletonLocalizationCoefficients_ell) C E σ k _⟩ =
    (singletonData% originalPointAffineScalar) C E σ k
      (twistCoord n i (by simp [stdInter,stdOpen,standardOpen]) s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let t : LocR := secDeg n (Finset.singleton_nonempty i) s
  have he := (singletonOriginal% originalSingletonLocalizationCoefficients_ell) C E σ k t
  change originalCartierSingletonLaurentDehom C E σ k
    ⟨cL (ell ({i} : Finset (Fin (N+1))) t),_⟩ = _
  rw [← he,originalCartierSingletonLaurentDehom_ell,
    cartierSingletonLocalizationDehom_coefficients]
  let u : (Localization.Away (MvPolynomial.X i : PolyR))ˣ :=
    ArithCoh.PN.frameUnit (show (MvPolynomial.X i : PolyR) = MvPolynomial.X i * 1 by simp)
  let η := projectiveDehomLift R N i
  have hu : Units.map η.toMonoidHom u = 1 := by
    apply Units.ext
    change η (algebraMap PolyR _ (MvPolynomial.X i)) = 1
    simp [η,projectiveDehomLift,IsLocalization.Away.lift_eq]
  have hun : η ((u ^ n : (Localization.Away (MvPolynomial.X i : PolyR))ˣ) :
      Localization.Away (MvPolynomial.X i : PolyR)) = 1 := by
    change ((Units.map η.toMonoidHom (u ^ n)) : _) = 1
    rw [map_zpow,hu,one_zpow]
    rfl
  simp only [t,secDeg,AddMonoidHom.comp_apply,Finset.min'_singleton,sectionEquiv_val,
    frameN,Xprod,Finset.prod_singleton,Finset.erase_singleton,
    Finset.prod_empty,twistCoord_res,twistRes_refl]
  rw [map_mul,hun,mul_one]
  exact (singletonData% originalPointAffineDehomSection_section) C E σ k _


local notation "GI" => arithmeticSerrePushforward C₀ (immersionIdealSheaf E.ι) E.cartier
local notation "uI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι)
local instance : (GI).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C _ E.cartier
local notation "QR" => commonTwistPolyData R N GI GX uI C.dimension_pos
local notation "Qσ" => (singletonData% originalPointCommonPolyData) C E σ
local notation "GQσ" => totG ℂ N Qσ (allSlots Qσ) (allSlots_ok Qσ)
local notation "GQR" => commonTwistDualTotalCech R N GI GX uI C.dimension_pos
local notation "rankQ" m => (singletonData% originalCommonRank) C E m

/-- The unsiged q=0 common Laurent coefficient, dehomogenized in the
ORIGINAL containing point chart before germ. -/
def originalCartierCommonDualSingletonCoefficient (m : ℕ)
    (x : (GQσ).X (m : ℤ)) (a : Fin (rankQ m)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    T :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalCartierSingletonLaurentDehom C E σ k
    ⟨toLaurentAlg (x.val (m : ℤ) a {i}),
      (singletonAug% originalPointTotalLaurent_mem_range) C E σ k _
        (((x.property (m : ℤ) a).1 (by
          simpa only [allSlots,singletonData% originalPointCommonPolyData,
            commonTwistPolyData,commonTwistRank_nat] using a.isLt)).1 {i})⟩

/-- The actual original Hom pairing, on the actual original common basis,
is exactly the complementary-twist scalar coordinate. -/
private theorem cartierCommonHom_coordinate_basis (m : ℕ)
    (s : Γ(commonTwistDualSheafTerm R N GI GX uI m,standardOpen R N i))
    (a : Fin (rankQ m)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (omegaCoefficientFrame R N (standardOpen R N i) i le_rfl).hom
      (commonTwistDualSheafHomEquiv R N GI GX uI
        (standardOpen R N i) i le_rfl m s
          ((singletonData% originalPointAffineCommonBasis) C E σ k m a)) =
    twistCoord (commonTwistDualSheafDegree R N GI GX uI m) i le_rfl
      ((twistSumπ R N (fun _ : Fin (rankQ m) =>
        commonTwistDualSheafDegree R N GI GX uI m) a).app _ s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change twistCoord (-((N:ℤ)+1)) i le_rfl
    (twistSumSectionHomEquiv
      (fun _ : Fin (rankQ m) => -((singletonData% originalCommonDegree) C E m : ℤ))
      (-((N:ℤ)+1)) i le_rfl s
      ((singletonData% originalPointAffineCommonBasis) C E σ k m a)) = _
  rw [twistCoord_twistSumSectionHomEquiv]
  have hb := congrArg (fun z => z)
    (Module.Basis.map_apply (Pi.basisFun _ _)
      (twistSumSectionEquiv
        (fun _ : Fin (rankQ m) => -((singletonData% originalCommonDegree) C E m : ℤ))
        (standardOpen R N i) i le_rfl).symm a)
  simp only [singletonData% originalPointAffineCommonBasis,Module.Basis.map_apply]
  simp only [← twistSumSectionEquiv_apply,LinearEquiv.apply_symm_apply,
    Pi.basisFun_apply,Pi.single_apply]
  simp

/-- The exact original q=0 Laurent/sheaf Hom coefficient square, PRIOR to
any cycle condition or quotient. It holds on every original cochain and
retains the original omegaPN chart frame. -/
theorem originalCartierCommonDualSingletonCoefficient_original (m : ℕ)
    (x : (GQR).X (m : ℤ)) (a : Fin (rankQ m)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierCommonDualSingletonCoefficient C E σ k m
      ((singletonCoeff% cartierCoefficientTerm) (S := ℂ) (QR).dual (m : ℤ) x) a =
    (singletonData% originalPointAffineScalar) C E σ k
      ((omegaCoefficientFrame R N (standardOpen R N i) i le_rfl).hom
        (commonTwistDualSheafHomEquiv R N GI GX uI
          (standardOpen R N i) i le_rfl m
          (show Γ(commonTwistDualSheafTerm R N GI GX uI m,standardOpen R N i) from by
            simpa only [stdInter,Finset.inf_singleton] using
              (commonTwistDualTotalColumnActual R N GI GX uI C.dimension_pos
                m 0 (m:ℤ) (by simp) x).val {i})
          ((singletonData% originalPointAffineCommonBasis) C E σ k m a))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc := congrArg (fun q => (q a).val {i})
    (commonTwistDualTotalColumnActual_laurent R N GI GX uI C.dimension_pos
      m 0 (m:ℤ) (by simp) x)
  change ΛC (commonTwistDualSheafDegree R N GI GX uI m)
      (fun I => (twistSumπ R N _ a).app _
        ((commonTwistDualTotalColumnActual R N GI GX uI C.dimension_pos
          m 0 (m:ℤ) (by simp) x).val I)) {i} = x.val (m:ℤ) a {i} at hc
  rw [ΛC_pos _ _ (Finset.singleton_nonempty i)] at hc
  unfold originalCartierCommonDualSingletonCoefficient
  change originalCartierSingletonLaurentDehom C E σ k
    ⟨cL (toLaurentAlg (x.val (m:ℤ) a {i})),_⟩ = _
  rw [← hc,originalCartierSingletonLaurentDehom_section,
    cartierCommonHom_coordinate_basis]
  rfl

end ArithCoh.Faltings.RRPointOriginalApplication
