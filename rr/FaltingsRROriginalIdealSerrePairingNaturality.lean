import FaltingsRROriginalSerreTraceCohomology
import FaltingsRRActualHaarChiIsoTransport
import FaltingsRROriginalComplexDualNaturality
import FaltingsRRActualFinitePointModelComparison
import RequestProject.SerreLambda.ArithmeticSerreModelTraceComparison
import RequestProject.SerreLambda.ArithmeticSerreGeometricTraceNaturality

/-! SOURCE ONLY / UNCOMPILED. The two outer adjoint equations for the
original ideal inclusion I -> O. All cohomology carriers, S6 traces and
contravariant target maps are the original ones. Auxiliary finite-model
naturality is private to this application. No perfect pairing, commuting
square, determinant or norm identity is supplied by the caller. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.SheafCoh ArithCoh.TwistGeneration ArithCoh.DRR.Divisor
open ArithCoh.DRR.ComplexComparison
open scoped Classical TensorProduct nonZeroDivisors
local macro "idealSerreScalarHomotopy%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualConeScalarExtension
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section OriginalAugmentations
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L L' : C.X.Modules)
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (u : L ⟶ L')
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L'))
  (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local notation "F" => commonCechSourceModelMap C u M N
local notation "uσ" => (Scheme.Modules.pullback (complexFibreι C σ)).map u
local notation "φ" => baseHom (complexFibreMap C σ)

private theorem idealSerreModelPointH0_naturality
    (x : TwoTermH0 (complexDifferential (K := K) M.d)) :
    originalRRFiniteModelPointH0 C L' hL' N σ
      ((originalComplexConeHom (K := K) F).H0map x) =
    cohomologyLinearMap φ uσ 0 (originalRRFiniteModelPointH0 C L hL M σ x) := by
  obtain ⟨x,rfl⟩ := (originalFiniteH0BaseChange (F := ℂ) (M.d.baseChange K)).surjective x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z y =>
    obtain ⟨y,rfl⟩ := (originalFiniteH0BaseChange (F := K) M.d).surjective y
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul a t =>
      change originalRRFiniteModelPointH0 C L' hL' N σ
        ((originalConeScalarExtensionHom (F := ℂ)
          (originalConeScalarExtensionHom (F := K) F)).H0map
          (originalFiniteH0BaseChange (M.d.baseChange K)
            (z ⊗ₜ[K] originalFiniteH0BaseChange M.d (a ⊗ₜ[𝓞 K] t)))) = _
      rw [originalFiniteH0BaseChange_naturality, LinearMap.baseChange_tmul,
        originalFiniteH0BaseChange_naturality, LinearMap.baseChange_tmul,
        originalRRFiniteModelPointH0_tmul, originalRRFiniteModelPointH0_tmul,
        actualCanonicalModelH0_naturality]
      simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul] using
        LinearMap.congr_fun (actualIsoPointH0_naturality C L L' hL hL' u σ)
          ((σ a * z) ⊗ₜ[𝓞 K] actualCanonicalModelH0 C M t)

private theorem idealSerreModelPointH1_naturality
    (x : TwoTermH1 (complexDifferential (K := K) M.d)) :
    originalRRFiniteModelPointH1 C L' hL' N σ
      ((originalComplexConeHom (K := K) F).H1map x) =
    cohomologyLinearMap φ uσ 1 (originalRRFiniteModelPointH1 C L hL M σ x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [Submodule.Quotient.mk_zero,map_zero]
    | add x y hx hy => simp only [Submodule.Quotient.mk_add,map_add,hx,hy]
    | tmul z y =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero,Submodule.Quotient.mk_zero,map_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add,Submodule.Quotient.mk_add,map_add,hx,hy]
      | tmul a t =>
        simp only [TwoTermHom.H1map_mk, originalComplexConeHom,
          originalConeScalarExtensionHom, LinearMap.baseChange_tmul,
          originalRRFiniteModelPointH1_mk_tmul]
        rw [← TwoTermHom.H1map_mk, actualCanonicalModelH1_naturality]
        simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul] using
          LinearMap.congr_fun (actualIsoPointH1_naturality C L L' hL hL' u σ)
            ((σ a * z) ⊗ₜ[𝓞 K]
              actualCanonicalModelH1 C hL M (Submodule.Quotient.mk t))
end OriginalAugmentations

section ChosenTraceAttachment
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (hL : LocallyRankOne L) (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S" => arithmeticSerreTarget C L hL
local notation "hS" => arithmeticSerreTarget_locallyRankOne C L hL
local notation "M" => commonCechFiniteModel C₀ L hL
local notation "N" => arithmeticSerreTargetFiniteModel C L hL
local notation "TG" => arithmeticSerreGeometricModelTrace C L hL M N
local notation "TGσ" => originalComplexConeHom (K := K) TG
local notation "TM" => originalComplexConeHom (K := K) (projectiveModel_comparison M M)
local notation "TN" => originalComplexConeHom (K := K) (projectiveModel_comparison N N)
local notation "TD" => originalComplexConeHom (K := K)
  (dualHom (projectiveModel_comparison M M))
local notation "Tσ" => originalS3BComplexTrace C L hL σ

private def idealSerreChosenTrace_homotopy :
    TwoTermHomotopy TGσ ((TD).comp ((Tσ).comp TN)) := by
  let H := (arithmeticSerreGeometricModelTrace_comparison C L hL M N).some
  let HK := (idealSerreScalarHomotopy% originalConeScalarExtensionHomotopy) (F := K) H
  let HC := (idealSerreScalarHomotopy% originalConeScalarExtensionHomotopy) (F := ℂ) HK
  simpa only [originalS3BComplexTrace, originalComplexConeHom,
    originalConeScalarExtensionHom, TwoTermHom.comp, LinearMap.baseChange_comp] using HC

/-- Cancel the actual self-comparisons through their original augmentations,
not by pretending the chosen projective lift is definitionally identity. -/
private theorem idealSerreGeometricTrace_H1
    (y : TwoTermH1 (complexDifferential (K := K) (N).d)) :
    (TGσ).H1map y = (Tσ).H1map y := by
  apply (originalComplexDualH1 σ (M).d).injective
  apply LinearMap.ext
  intro x
  have hc := LinearMap.congr_fun
    (H1map_eq_of_homotopy (idealSerreChosenTrace_homotopy C L hL σ)) y
  simp only [TwoTermHom.H1map_comp, LinearMap.comp_apply] at hc
  rw [hc, originalComplexDualH1_dualHom_evaluation]
  have hN : (TN).H1map y = y :=
    (originalRRFiniteModelPointH1 C₀ S hS N σ).injective
      (originalRRFiniteModelPointH1_comparison C₀ S hS N N σ y)
  have hM : (TM).H0map x = x :=
    (originalRRFiniteModelPointH0 C₀ L hL M σ).injective
      (originalRRFiniteModelPointH0_comparison C₀ L hL M M σ x)
  rw [hN,hM]

private theorem idealSerreGeometricTrace_H0
    (y : TwoTermH0 (complexDifferential (K := K) (N).d)) :
    (TGσ).H0map y = (Tσ).H0map y := by
  apply (originalComplexDualH0 σ (M).d).injective
  apply LinearMap.ext
  intro x
  have hc := LinearMap.congr_fun
    (H0map_eq_of_homotopy (idealSerreChosenTrace_homotopy C L hL σ)) y
  simp only [TwoTermHom.H0map_comp, LinearMap.comp_apply] at hc
  rw [hc, originalComplexDualH0_dualHom_evaluation]
  have hN : (TN).H0map y = y :=
    (originalRRFiniteModelPointH0 C₀ S hS N σ).injective
      (originalRRFiniteModelPointH0_comparison C₀ S hS N N σ y)
  have hM : (TM).H1map x = x :=
    (originalRRFiniteModelPointH1 C₀ L hL M σ).injective
      (originalRRFiniteModelPointH1_comparison C₀ L hL M M σ x)
  rw [hN,hM]
end ChosenTraceAttachment

section OriginalIdealInclusion
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "u" => immersionIdealInclusion E.ι
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "SO" => arithmeticSerreTarget C O hO
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I E.cartier
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "g" => arithmeticSerreTargetMap C E.cartier hO u
local notation "MI" => commonCechFiniteModel C₀ I E.cartier
local notation "MO" => commonCechFiniteModel C₀ O hO
local notation "NI" => arithmeticSerreTargetFiniteModel C I E.cartier
local notation "NO" => arithmeticSerreTargetFiniteModel C O hO
local notation "F" => commonCechSourceModelMap C₀ u MI MO
local notation "G" => arithmeticSerreTargetModelMap C I O E.cartier hO u NI NO
local notation "Fσ" => originalComplexConeHom (K := K) F
local notation "Gσ" => originalComplexConeHom (K := K) G
local notation "DFσ" => originalComplexConeHom (K := K) (dualHom F)
local notation "TI" => arithmeticSerreGeometricModelTrace C I E.cartier MI NI
local notation "TO" => arithmeticSerreGeometricModelTrace C O hO MO NO
local notation "TIσ" => originalComplexConeHom (K := K) TI
local notation "TOσ" => originalComplexConeHom (K := K) TO
local notation "eI₀" => originalRRFiniteModelPointH0 C₀ I E.cartier MI σ
local notation "eI₁" => originalRRFiniteModelPointH1 C₀ I E.cartier MI σ
local notation "eO₀" => originalRRFiniteModelPointH0 C₀ O hO MO σ
local notation "eO₁" => originalRRFiniteModelPointH1 C₀ O hO MO σ
local notation "eSI₀" => originalRRFiniteModelPointH0 C₀ SI hSI NI σ
local notation "eSI₁" => originalRRFiniteModelPointH1 C₀ SI hSI NI σ
local notation "eSO₀" => originalRRFiniteModelPointH0 C₀ SO hSO NO σ
local notation "eSO₁" => originalRRFiniteModelPointH1 C₀ SO hSO NO σ
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local notation "H[" L "," q "]" => HR φ (complexLine C₀ σ L) q

/-- Literal S6 naturality specialized to the original inclusion. Its
negative transpose is unchanged by either scalar extension. -/
private def idealSerreTrace_naturality :
    TwoTermHomotopy ((TIσ).comp Gσ) ((DFσ).comp TOσ) := by
  let H := (arithmeticSerreGeometricModelTrace_naturality
    C I O E.cartier hO u MI MO NI NO).some
  let HK := (idealSerreScalarHomotopy% originalConeScalarExtensionHomotopy) (F := K) H
  let HC := (idealSerreScalarHomotopy% originalConeScalarExtensionHomotopy) (F := ℂ) HK
  simpa only [originalComplexConeHom, originalConeScalarExtensionHom,
    TwoTermHom.comp, LinearMap.baseChange_comp] using HC

/-- The first OUTER original-row adjoint equation. No sign is discarded:
H1(Serre O) paired against H0(I), with the actual pulled-back ideal arrow. -/
theorem originalPointSerrePairing0_idealInclusion
    (y : H[SO,1]) (x : H[I,0]) :
    originalPointSerrePairing0 C I E.cartier σ
      (cohomologyLinearMap φ ((PB).map g) 1 y) x =
    originalPointSerrePairing0 C O hO σ y
      (cohomologyLinearMap φ ((PB).map u) 0 x) := by
  obtain ⟨y,rfl⟩ := (eSO₁).surjective y
  obtain ⟨x,rfl⟩ := (eI₀).surjective x
  rw [← idealSerreModelPointH1_naturality C₀ SO SI hSO hSI g NO NI σ,
    ← idealSerreModelPointH0_naturality C₀ I O E.cartier hO u MI MO σ]
  change originalComplexDualH1 σ (MI).d
      ((originalS3BComplexTrace C I E.cartier σ).H1map
        ((eSI₁).symm (eSI₁ ((Gσ).H1map y)))) ((eI₀).symm (eI₀ x)) =
    originalComplexDualH1 σ (MO).d
      ((originalS3BComplexTrace C O hO σ).H1map ((eSO₁).symm (eSO₁ y)))
        ((eO₀).symm (eO₀ ((Fσ).H0map x)))
  simp only [LinearEquiv.symm_apply_apply]
  rw [← idealSerreGeometricTrace_H1 C I E.cartier σ,
    ← idealSerreGeometricTrace_H1 C O hO σ]
  have h := LinearMap.congr_fun
    (H1map_eq_of_homotopy (idealSerreTrace_naturality C E σ)) y
  simp only [TwoTermHom.H1map_comp, LinearMap.comp_apply] at h
  rw [h]
  exact originalComplexDualH1_dualHom_evaluation σ F ((TOσ).H1map y) x

/-- The second OUTER original-row adjoint equation. FULL H1(I) is retained;
there is no extra minus sign and no vanishing or metric hypothesis. -/
theorem originalPointSerrePairing1_idealInclusion
    (y : H[SO,0]) (x : H[I,1]) :
    originalPointSerrePairing1 C I E.cartier σ
      (cohomologyLinearMap φ ((PB).map g) 0 y) x =
    originalPointSerrePairing1 C O hO σ y
      (cohomologyLinearMap φ ((PB).map u) 1 x) := by
  obtain ⟨y,rfl⟩ := (eSO₀).surjective y
  obtain ⟨x,rfl⟩ := (eI₁).surjective x
  rw [← idealSerreModelPointH0_naturality C₀ SO SI hSO hSI g NO NI σ,
    ← idealSerreModelPointH1_naturality C₀ I O E.cartier hO u MI MO σ]
  change originalComplexDualH0 σ (MI).d
      ((originalS3BComplexTrace C I E.cartier σ).H0map
        ((eSI₀).symm (eSI₀ ((Gσ).H0map y)))) ((eI₁).symm (eI₁ x)) =
    originalComplexDualH0 σ (MO).d
      ((originalS3BComplexTrace C O hO σ).H0map ((eSO₀).symm (eSO₀ y)))
        ((eO₁).symm (eO₁ ((Fσ).H1map x)))
  simp only [LinearEquiv.symm_apply_apply]
  rw [← idealSerreGeometricTrace_H0 C I E.cartier σ,
    ← idealSerreGeometricTrace_H0 C O hO σ]
  have h := LinearMap.congr_fun
    (H0map_eq_of_homotopy (idealSerreTrace_naturality C E σ)) y
  simp only [TwoTermHom.H0map_comp, LinearMap.comp_apply] at h
  rw [h]
  exact originalComplexDualH0_dualHom_evaluation σ F ((TOσ).H0map y) x

end OriginalIdealInclusion
end ArithCoh.Faltings.RiemannRochConstruction
