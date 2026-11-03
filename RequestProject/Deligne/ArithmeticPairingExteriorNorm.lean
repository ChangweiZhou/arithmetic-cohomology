import RequestProject.Deligne.ArithmeticPairingCarriers
import RequestProject.Deligne.IntegralExteriorNorm

/-! Original negative-Cartier pairing in the actual supported exterior
inverse-norm carrier. All cohomology modules, determinant data, multiplication
and nonacyclic insertion arrows are the original ones. No final pairing,
Mumford, metric or compatibility isomorphism is supplied. -/
-- Omit only the diagnosed heavy signatures from the optional premise-search
-- frequency index. Declarations, kernel checks and ordinary audits remain.
run_cmd Lean.modifyEnv (fun env =>
  (["arithmeticSupportedExteriorDetEquiv", "arithmeticPairingNegativeHomNorm",
    "arithmeticNegativeReceiverData", "arithmeticPairingNegativeExteriorNorm",
    "arithmeticPairingNegativeExteriorNorm_square"] : List String).foldl
      (fun e n => Lean.LibrarySuggestions.nameDenyListExt.addEntry e n) env)

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
attribute [local irreducible] integralDeterminantData commonCechFiniteModel arithmeticLambdaIsoMap
  arithmeticPairingNegativeDivisor curveAcyclicQuotientData
section HomReceiver
variable {R A0 A1 B0 B1 A B D O : Type*} [CommRing R]
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D] [AddCommGroup O] [Module R O]
private structure NativeHomReceiver (e0 : A0 ≃ₗ[R] B0) (e1 : A1 ≃ₗ[R] B1)
    (f : ArithCoh.DRR.PairingMaps.CrossEffectLine R A B D O ≃ₗ[R] (B0 →ₗ[R] B1)) where
  equiv : ArithCoh.DRR.PairingMaps.CrossEffectLine R A B D O ≃ₗ[R] (A0 →ₗ[R] A1)
  square : ∀ x v, e1 (equiv x v) = f x (e0 v)
private def nativeHomReceiverMake (e0 : A0 ≃ₗ[R] B0) (e1 : A1 ≃ₗ[R] B1)
    (f : ArithCoh.DRR.PairingMaps.CrossEffectLine R A B D O ≃ₗ[R] (B0 →ₗ[R] B1)) :
    NativeHomReceiver e0 e1 f where
  equiv := f.trans (LinearEquiv.arrowCongr e0.symm e1.symm)
  square x v := e1.apply_symm_apply (f x (e0 v))
end HomReceiver

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)


/-- Actual finite-flat support produces the exterior/native H0 determinant
comparison, with its original native determinant-data recipe. -/
def arithmeticSupportedExteriorDetEquiv (N : C.X.Modules) (hN : LocallyRankOne N) :
    (⋀[𝓞 K]^(curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).rank
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) ≃ₗ[𝓞 K]
    (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice := by
  haveI := curve_restrict_H0_finite C.toProjectiveFlatRelativeCurve E N hN
  haveI := curveAcyclicQuotient_projective C.toProjectiveFlatRelativeCurve E N hN
  have h := integralExteriorNativeDataEquiv (R := 𝓞 K) (K := K)
    (M := HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)
    (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN))
  exact h


/-- The actual nonacyclic negative-Cartier pairing in its native inverse
norm Hom line, using the SAME existing evaluation/tensor identification. -/
def arithmeticPairingNegativeHomNorm (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N
      (locallyRankOne_twistDownUnit E) hN ≃ₗ[𝓞 K]
    ((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).lattice →ₗ[𝓞 K]
      (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
        (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).lattice) := by
  let dN := curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)
  let dO := curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)
  have e : (Module.Dual (𝓞 K) dN.lattice ⊗[𝓞 K] dO.lattice) ≃ₗ[𝓞 K]
      (dN.lattice →ₗ[𝓞 K] dO.lattice) :=
    (TensorProduct.comm (𝓞 K) (Module.Dual (𝓞 K) dN.lattice) dO.lattice).trans
      (homInvEquiv dN.lattice dO.lattice).symm
  exact (arithmeticPairingNegativeDivisor C E N hN).trans e


/-- The map and its PROVED normalization are constructed together by the
abstract cancellation proof, instantiated at the original geometric maps. -/
private def arithmeticNegativeReceiverData (N : C.X.Modules) (hN : LocallyRankOne N) :=
  nativeHomReceiverMake (R := 𝓞 K)
    (A := arithmeticLambdaLine C
      (sheafTensor (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N)
      (sheafTensor_locallyRankOne _ N (locallyRankOne_twistDownUnit E) hN))
    (B := arithmeticLambdaLine C N hN)
    (D := arithmeticLambdaLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
      (locallyRankOne_twistDownUnit E))
    (O := arithmeticLambdaLine C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X))
    (arithmeticSupportedExteriorDetEquiv C E N hN)
    (arithmeticSupportedExteriorDetEquiv C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X)) (arithmeticPairingNegativeHomNorm C E N hN)

/-- Original pairing→actual supported exterior inverse-norm determinant
line. Finite support H0 is used because it is genuinely acyclic; the global
nonacyclic insertion still retains the original integral H1 and torsion. -/
def arithmeticPairingNegativeExteriorNorm (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N
      (locallyRankOne_twistDownUnit E) hN ≃ₗ[𝓞 K]
    ((⋀[𝓞 K]^(curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).rank
       (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) →ₗ[𝓞 K]
     (⋀[𝓞 K]^(curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
       (SheafOfModules.unit C.X.ringCatSheaf) (hN := locallyRankOne_unit C.X)).rank
       (HR (baseHom (E.ι ≫ C.f))
         ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0))) :=
  (arithmeticNegativeReceiverData C E N hN).equiv

/-- Exact original receiver square, on EVERY pairing element and supported
exterior vector, through the SAME native integral determinant maps. -/
theorem arithmeticPairingNegativeExteriorNorm_square (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : arithmeticPairingLine C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N
      (locallyRankOne_twistDownUnit E) hN)
    (v : ⋀[𝓞 K]^(curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)).rank
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) :
    arithmeticSupportedExteriorDetEquiv C E (SheafOfModules.unit C.X.ringCatSheaf)
      (locallyRankOne_unit C.X) (arithmeticPairingNegativeExteriorNorm C E N hN x v) =
    arithmeticPairingNegativeHomNorm C E N hN x (arithmeticSupportedExteriorDetEquiv C E N hN v) := by
  exact (arithmeticNegativeReceiverData C E N hN).square x v

end ArithCoh.Deligne
