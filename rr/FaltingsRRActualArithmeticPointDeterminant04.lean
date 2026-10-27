import FaltingsRRActualArithmeticPointMaps10
import FaltingsRRActualArithmeticPointHelpers06
import RequestProject.RelativeCanonical.LCIAtlasCore
import RequestProject.SerreLambda.ArithmeticLambdaLineData
import FaltingsRRActualIntegralConeExterior
import FaltingsRRActualFinitePointCohomology
import FaltingsRRActualCompatiblePointContraction
import FaltingsRRActualIntegralPointCohomology

/-! CHECKED COMPONENT SOURCE ASSEMBLY. Actual original arithmetic lambda
to original complex HR determinant. The auxiliary cochain inner products
below only select splittings for the EXISTING basis-independent cohomology
determinant map. They are never used as Faltings norms or Haar densities. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

/- Exact private-owner name dispatch only; no helper is redefined here. -/
local macro "originalFiniteCoordinateCore" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalFiniteCoordinateCore))

local macro "originalArithmeticPointH0Basis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH0Basis))

local macro "originalArithmeticPointH1Basis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointH1Basis))

local macro "originalArithmeticPointABasis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointABasis))

local macro "originalArithmeticPointBBasis" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointBBasis))

local macro "originalArithmeticPointRank0" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank0))

local macro "originalArithmeticPointRank1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualArithmeticPointHelpers06 `ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointRank1))

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)
local notation "M" => commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
set_option quotPrecheck false in
local notation "p₀" => integralDeterminantData (𝓞 K) K (M).P0
set_option quotPrecheck false in
local notation "p₁" => integralDeterminantData (𝓞 K) K (M).P1
set_option quotPrecheck false in
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) (M).P0
set_option quotPrecheck false in
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) (M).P1
set_option quotPrecheck false in
local notation "d" => complexDifferential (K := K) (M).d
local notation "e₀" => originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "e₁" => originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve L hL M σ
local notation "H₀" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 0
local notation "H₁" => pointH C.toProjectiveFlatRelativeCurve σ
  (complexLine C.toProjectiveFlatRelativeCurve σ L) 1

/- CHECKED COMPONENT SOURCE APPEND FRAGMENT.
Add `import FaltingsRRActualCompatiblePointContraction` to the fixed owner;
append this INSIDE FaltingsRRActualArithmeticPointDeterminant's existing
namespace and variable section before its final end. Reuses its EXACT local
coordinate-core instances, private bases, and actual H0/full-H1 maps. -/

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticExteriorToPointLambda_contraction"

/-- The finite compatible-extension calculation uses exactly the already
fixed geometric lambda comparison. No new cochain core or metric is chosen. -/
theorem originalArithmeticExteriorToPointLambda_contraction :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    originalArithmeticExteriorToPointLambda C L hL σ =
      (OriginalCompatibleExtension.lineDegree (complexTermBasis p₀) (complexTermBasis p₁)).trans
        ((OriginalCompatibleExtension.cohomologyContraction d).trans
          (cohomologyExteriorTransport e₀ e₁)) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction BODY_ENTER"
    err.flush
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction SCOPES_READY"
    err.flush
  let a := originalArithmeticPointH0Basis C L hL σ
  let c := (Module.finBasis ℂ H₁).map (e₁).symm
  let b := originalArithmeticPointBBasis C L hL σ
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction HC_BEGIN"
    err.flush
  have hc : c.map (cokernelHarmonicEquiv d) =
      originalArithmeticPointH1Basis C L hL σ := by
    change ((Module.finBasis ℂ H₁).map (e₁).symm).map
        (cokernelHarmonicEquiv d) =
      (Module.finBasis ℂ H₁).map
        ((e₁).symm.trans (cokernelHarmonicEquiv d))
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp only [Module.Basis.map_apply, LinearEquiv.trans_apply]
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction HC_RETURNED"
    err.flush
  have hb : b.map (dA d).symm = originalArithmeticPointABasis C L hL σ := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (dA d).symm_apply_apply _
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction HDEG_BEGIN"
    err.flush
  have hdeg : OriginalCompatibleExtension.lineDegree (a.map e₀) (c.map e₁) =
      LinearEquiv.refl ℂ (pointLambda C.toProjectiveFlatRelativeCurve σ
        (complexLine C.toProjectiveFlatRelativeCurve σ L)) := by
    change TensorProduct.congr
        (LinearEquiv.refl ℂ (TopExterior H₀))
        ((LinearEquiv.refl ℂ (TopExterior H₁)).symm.dualMap) =
      LinearEquiv.refl ℂ (pointLambda C.toProjectiveFlatRelativeCurve σ
        (complexLine C.toProjectiveFlatRelativeCurve σ L))
    rw [LinearEquiv.refl_symm, LinearEquiv.dualMap_refl,
      TensorProduct.congr_refl_refl]
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction HDEG_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction FRAME_INDEPENDENCE_REWRITE_BEGIN"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_INDEPENDENCE_APPLY_BEGIN"
    err.flush
  have hframes :
      OriginalCompatibleExtension.cohomologyContraction d =
        OriginalCompatibleExtension.contractionInFrames d a c b :=
    OriginalCompatibleExtension.contractionInFrames_independent
      (V := V₀) (W := V₁) d
      (Module.finBasis ℂ (H0 d))
      (Module.finBasis ℂ (V₁ ⧸ LinearMap.range d))
      (Module.finBasis ℂ (B d)) a c b
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_INDEPENDENCE_APPLY_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_INDEPENDENCE_PASTE_BEGIN"
    err.flush
  refine Eq.trans ?_ (congrArg
    (fun F : CohomologyLine V₀ V₁ ≃ₗ[ℂ]
        CohomologyLine (H0 d) (V₁ ⧸ LinearMap.range d) =>
      (OriginalCompatibleExtension.lineDegree (complexTermBasis p₀)
        (complexTermBasis p₁)).trans
        (F.trans (cohomologyExteriorTransport e₀ e₁))) hframes.symm)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_INDEPENDENCE_PASTE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction FRAME_INDEPENDENCE_REWRITE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction FRAMES_UNFOLD_BEGIN"
    err.flush
  unfold OriginalCompatibleExtension.contractionInFrames
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction FRAMES_UNFOLD_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction LINE_DEGREE_REWRITE_BEGIN"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_LINE_DEGREE_APPLY_BEGIN"
    err.flush
  have hpoint :
      (OriginalCompatibleExtension.lineDegree a c).trans
          (cohomologyExteriorTransport e₀ e₁) =
        detLineMap e₀ e₁ :=
    (OriginalCompatibleExtension.lineDegree_detLineMap a c e₀ e₁).trans
      ((congrArg (fun G => (detLineMap e₀ e₁).trans G) hdeg).trans
        (LinearEquiv.trans_refl (detLineMap e₀ e₁)))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_LINE_DEGREE_APPLY_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_LINE_ASSOC_COMPOSE_BEGIN"
    err.flush
  have hcontext :
      ((OriginalCompatibleExtension.lineDegree
          (OriginalCompatibleExtension.sourceBasis d a b
            (OriginalCompatibleExtension.sourceRow d).chooseSection)
          (OriginalCompatibleExtension.targetBasis d c b
            (OriginalCompatibleExtension.targetRow d).chooseSection)).symm.trans
        ((OriginalCompatibleExtension.contraction d a c b).trans
          (OriginalCompatibleExtension.lineDegree a c))).trans
        (cohomologyExteriorTransport e₀ e₁) =
      (OriginalCompatibleExtension.lineDegree
        (OriginalCompatibleExtension.sourceBasis d a b
          (OriginalCompatibleExtension.sourceRow d).chooseSection)
        (OriginalCompatibleExtension.targetBasis d c b
          (OriginalCompatibleExtension.targetRow d).chooseSection)).symm.trans
        ((OriginalCompatibleExtension.contraction d a c b).trans
          (detLineMap e₀ e₁)) :=
    (LinearEquiv.trans_assoc
      (OriginalCompatibleExtension.lineDegree
        (OriginalCompatibleExtension.sourceBasis d a b
          (OriginalCompatibleExtension.sourceRow d).chooseSection)
        (OriginalCompatibleExtension.targetBasis d c b
          (OriginalCompatibleExtension.targetRow d).chooseSection)).symm
      ((OriginalCompatibleExtension.contraction d a c b).trans
        (OriginalCompatibleExtension.lineDegree a c))
      (cohomologyExteriorTransport e₀ e₁)).trans
      (congrArg
        (fun G =>
          (OriginalCompatibleExtension.lineDegree
            (OriginalCompatibleExtension.sourceBasis d a b
              (OriginalCompatibleExtension.sourceRow d).chooseSection)
            (OriginalCompatibleExtension.targetBasis d c b
              (OriginalCompatibleExtension.targetRow d).chooseSection)).symm.trans G)
        ((LinearEquiv.trans_assoc (OriginalCompatibleExtension.contraction d a c b)
          (OriginalCompatibleExtension.lineDegree a c)
          (cohomologyExteriorTransport e₀ e₁)).trans
          (congrArg
            (fun G => (OriginalCompatibleExtension.contraction d a c b).trans G)
            hpoint)))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_LINE_ASSOC_COMPOSE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_LINE_DEGREE_PASTE_BEGIN"
    err.flush
  refine Eq.trans ?_ (congrArg
    (fun F : CohomologyLine V₀ V₁ ≃ₗ[ℂ]
        pointLambda C.toProjectiveFlatRelativeCurve σ
          (complexLine C.toProjectiveFlatRelativeCurve σ L) =>
      (OriginalCompatibleExtension.lineDegree (complexTermBasis p₀)
        (complexTermBasis p₁)).trans F) hcontext.symm)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_LINE_DEGREE_PASTE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction LINE_DEGREE_REWRITE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction CONTRACTION_UNFOLD_BEGIN"
    err.flush
  unfold OriginalCompatibleExtension.contraction
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction CONTRACTION_UNFOLD_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction HC_HB_REWRITE_BEGIN"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_BASIS_CONGRUENCE_BEGIN"
    err.flush
  have hbases :=
    (congrArg
      (fun c' : Module.Basis (Fin (Module.finrank ℂ H₁)) ℂ (H1 d) =>
        cohomologyDeterminantEquiv d a c' (b.map (dA d).symm) b) hc).trans
      (congrArg
        (fun b' : Module.Basis (Fin (Module.finrank ℂ (A d))) ℂ (A d) =>
          cohomologyDeterminantEquiv d a
            (originalArithmeticPointH1Basis C L hL σ) b' b) hb)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_BASIS_CONGRUENCE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_BASIS_PASTE_BEGIN"
    err.flush
  refine Eq.trans ?_ (congrArg
    (fun F :
        DetLine (Module.finrank ℂ H₀ + Module.finrank ℂ (A d))
          (Module.finrank ℂ H₁ + Module.finrank ℂ (A d)) V₀ V₁ ≃ₗ[ℂ]
          DetLine (Module.finrank ℂ H₀) (Module.finrank ℂ H₁)
            (H0 d) (V₁ ⧸ LinearMap.range d) =>
      (OriginalCompatibleExtension.lineDegree (complexTermBasis p₀)
        (complexTermBasis p₁)).trans
        ((OriginalCompatibleExtension.lineDegree
          (OriginalCompatibleExtension.sourceBasis d a b
            (OriginalCompatibleExtension.sourceRow d).chooseSection)
          (OriginalCompatibleExtension.targetBasis d c b
            (OriginalCompatibleExtension.targetRow d).chooseSection)).symm.trans
          (F.trans (detLineMap e₀ e₁)))) hbases.symm)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXISTING_BASIS_PASTE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction HC_HB_REWRITE_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXTERIOR_MAP_UNFOLD_BEGIN"
    err.flush
  unfold originalArithmeticExteriorToPointLambda
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction EXTERIOR_MAP_UNFOLD_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction FINAL_EXACT_BEGIN"
    err.flush
  exact @OriginalCompatibleExtension.lineDegree_rewrite
    V₀ V₁ (DetLine (Module.finrank ℂ H₀) (Module.finrank ℂ H₁) H₀ H₁)
    (inferInstance : AddCommGroup V₀) (inferInstance : Module ℂ V₀)
    (inferInstance : AddCommGroup V₁) (inferInstance : Module ℂ V₁)
    (inferInstance : AddCommGroup
      (DetLine (Module.finrank ℂ H₀) (Module.finrank ℂ H₁) H₀ H₁))
    (inferInstance : Module ℂ
      (DetLine (Module.finrank ℂ H₀) (Module.finrank ℂ H₁) H₀ H₁))
    (p₀).rank (p₁).rank
    (Module.finrank ℂ H₀ + Module.finrank ℂ (A d))
    (Module.finrank ℂ H₁ + Module.finrank ℂ (A d))
    (originalArithmeticPointRank0 C L hL σ) (originalArithmeticPointRank1 C L hL σ)
    (complexTermBasis p₀) (complexTermBasis p₁)
    (OriginalCompatibleExtension.sourceBasis d a b (OriginalCompatibleExtension.sourceRow d).chooseSection)
    (OriginalCompatibleExtension.targetBasis d c b (OriginalCompatibleExtension.targetRow d).chooseSection)
    ((cohomologyDeterminantEquiv d
      (originalArithmeticPointH0Basis C L hL σ) (originalArithmeticPointH1Basis C L hL σ)
      (originalArithmeticPointABasis C L hL σ) (originalArithmeticPointBBasis C L hL σ)).trans
        (detLineMap (n := Module.finrank ℂ H₀) (m := Module.finrank ℂ H₁)
          (V0 := H0 d) (V1 := V₁ ⧸ LinearMap.range d)
          (W0 := H₀) (W1 := H₁) e₀ e₁))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT contraction FINAL_EXACT_RETURNED"
    err.flush

#eval do
  let err ← IO.getStderr
  err.putStrLn "ARITHMETIC_POINT contraction POST_DECLARATION_COMMAND"
  err.flush

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointLambdaEquiv_cohomology"

/-- The scalar-extended original arithmetic lambda map is unchanged. -/
theorem originalArithmeticPointLambdaEquiv_cohomology :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    originalArithmeticPointLambdaEquiv C L hL σ =
      (integralExteriorCoordinate p₀ p₁).trans
        ((OriginalCompatibleExtension.lineDegree (complexTermBasis p₀) (complexTermBasis p₁)).trans
          ((OriginalCompatibleExtension.cohomologyContraction d).trans
            (cohomologyExteriorTransport e₀ e₁))) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT second BODY_ENTRY; STATEMENT_FORMATION_RETURNED"
    err.flush
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT second DIRECT_LIFT_BEGIN"
    err.flush
  exact congrArg
    (fun F : DetLine (p₀).rank (p₁).rank V₀ V₁ ≃ₗ[ℂ]
        pointLambda C.toProjectiveFlatRelativeCurve σ
          (complexLine C.toProjectiveFlatRelativeCurve σ L) =>
      (integralExteriorCoordinate p₀ p₁).trans F)
    (originalArithmeticExteriorToPointLambda_contraction C L hL σ)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT second DIRECT_LIFT_RETURNED"
    err.flush

#eval do
  let err ← IO.getStderr
  err.putStrLn "ARITHMETIC_POINT second ORDINARY_DECLARATION_RETURNED"
  err.flush

#eval IO.eprintln "ARITHMETIC_POINT before originalArithmeticPointLambdaEquiv_cohomologyCoordinate"

/-- The fixed original point lambda map in the exact generic cone receiver's
notation. Its auxiliary core is the same one used in the definition above. -/
theorem originalArithmeticPointLambdaEquiv_cohomologyCoordinate :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
    letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
    letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
    letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
    letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
    letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
    letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
    letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
    originalArithmeticPointLambdaEquiv C L hL σ =
      (originalIntegralCohomologyCoordinate p₀ p₁ (M).d).trans
        (cohomologyExteriorTransport e₀ e₁) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT third BODY_ENTRY; STATEMENT_FORMATION_RETURNED"
    err.flush
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT third EXISTING_ASSOCIATIVITY_BEGIN"
    err.flush
  have hassoc :=
    (LinearEquiv.trans_assoc
      (integralExteriorCoordinate p₀ p₁)
      ((OriginalCompatibleExtension.lineDegree (complexTermBasis p₀)
        (complexTermBasis p₁)).trans (OriginalCompatibleExtension.cohomologyContraction d))
      (cohomologyExteriorTransport e₀ e₁)).trans
      (congrArg
        (fun F => (integralExteriorCoordinate p₀ p₁).trans F)
        (LinearEquiv.trans_assoc
          (OriginalCompatibleExtension.lineDegree (complexTermBasis p₀)
            (complexTermBasis p₁))
          (OriginalCompatibleExtension.cohomologyContraction d)
          (cohomologyExteriorTransport e₀ e₁)))
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT third EXISTING_ASSOCIATIVITY_RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT third DIRECT_APPLICATION_BEGIN"
    err.flush
  exact (originalArithmeticPointLambdaEquiv_cohomology C L hL σ).trans hassoc.symm
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ARITHMETIC_POINT third DIRECT_APPLICATION_RETURNED"
    err.flush


#eval do
  let err ← IO.getStderr
  err.putStrLn "ARITHMETIC_POINT third ORDINARY_DECLARATION_RETURNED"
  err.flush

#eval IO.eprintln "ARITHMETIC_POINT required three declarations complete"


/- Appendix restored from the recovered head draft: the σ-free conjugation
lemma and coordinate core under their original private names in this owner,
and the finite-model readbacks, in the checked letI convention. -/
private def «originalFiniteCoordinateCore» {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ V) : InnerProductSpace.Core ℂ V := by
  let e := b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  exact {
    inner := fun x y => inner ℂ (e x) (e y)
    conj_inner_symm := fun x y => inner_conj_symm _ _
    re_inner_nonneg := fun x => inner_self_nonneg
    add_left := fun x y z => by rw [map_add,inner_add_left]
    smul_left := fun x y z => by rw [map_smul,inner_smul_left]
    definite := fun x hx => e.injective ((inner_self_eq_zero.mp hx).trans (map_zero e).symm) }

private theorem originalCohomologyTransport_conjugate
    {V0 V1 W0 W1 A0 A1 B0 B1 : Type*}
    [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
    [AddCommGroup W0] [Module ℂ W0] [AddCommGroup W1] [Module ℂ W1]
    [AddCommGroup A0] [Module ℂ A0] [AddCommGroup A1] [Module ℂ A1]
    [AddCommGroup B0] [Module ℂ B0] [AddCommGroup B1] [Module ℂ B1]
    {n m : ℕ} (b0 : Module.Basis (Fin n) ℂ V0) (b1 : Module.Basis (Fin m) ℂ V1)
    (p0 : V0 ≃ₗ[ℂ] A0) (p1 : V1 ≃ₗ[ℂ] A1)
    (q0 : W0 ≃ₗ[ℂ] B0) (q1 : W1 ≃ₗ[ℂ] B1)
    (f0 : V0 ≃ₗ[ℂ] W0) (f1 : V1 ≃ₗ[ℂ] W1) :
    (cohomologyExteriorTransport p0 p1).trans
      (cohomologyExteriorTransport ((p0.symm.trans f0).trans q0)
        ((p1.symm.trans f1).trans q1)) =
    (cohomologyExteriorTransport f0 f1).trans (cohomologyExteriorTransport q0 q1) := by
  apply LinearEquiv.ext
  intro x
  rw [← OriginalCompatibleExtension.topLineVector_spans b0 b1 x]
  simp only [LinearEquiv.trans_apply, map_smul]
  congr 1
  rw [OriginalCompatibleExtension.topLineVector_transport,
    OriginalCompatibleExtension.topLineVector_transport,
    OriginalCompatibleExtension.topLineVector_transport,
    OriginalCompatibleExtension.topLineVector_transport]
  congr 1 <;> apply Module.Basis.eq_of_apply_eq <;> intro i <;>
    simp only [Module.Basis.map_apply, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply]

variable (L' : C.X.Modules) (hL' : LocallyRankOne L')
local notation "N" => commonCechFiniteModel C.toProjectiveFlatRelativeCurve L' hL'
set_option quotPrecheck false in
local notation "q₀" => integralDeterminantData (𝓞 K) K (N).P0
set_option quotPrecheck false in
local notation "q₁" => integralDeterminantData (𝓞 K) K (N).P1
local notation "e'₀" => originalRRFiniteModelPointH0 C.toProjectiveFlatRelativeCurve L' hL' N σ
local notation "e'₁" => originalRRFiniteModelPointH1 C.toProjectiveFlatRelativeCurve L' hL' N σ

/-- Readback of an ACTUAL finite-model map on the original geometric HR
carriers, by the original augmentation and base-change maps. -/
def originalArithmeticModelPointH0 (f : TwoTermHom (M).d (N).d) (hf : IsQuasiIso f) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L) 0 ≃ₗ[ℂ]
      pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L') 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ((e₀).symm.trans (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H0map
    (originalComplexConeHom_isQuasiIso f hf).1)).trans e'₀

def originalArithmeticModelPointH1 (f : TwoTermHom (M).d (N).d) (hf : IsQuasiIso f) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L) 1 ≃ₗ[ℂ]
      pointH C.toProjectiveFlatRelativeCurve σ (complexLine C.toProjectiveFlatRelativeCurve σ L') 1 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ((e₁).symm.trans (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H1map
    (originalComplexConeHom_isQuasiIso f hf).2)).trans e'₁

/-- Abstract pasting of the coordinate, transport and conjugation squares. -/
private theorem originalLinearEquiv_conjugateSquare
    {X X' Y Y' Z Z' : Type*}
    {_ : AddCommMonoid X} {_ : Module ℂ X} {_ : AddCommMonoid X'} {_ : Module ℂ X'}
    {_ : AddCommMonoid Y} {_ : Module ℂ Y} {_ : AddCommMonoid Y'} {_ : Module ℂ Y'}
    {_ : AddCommMonoid Z} {_ : Module ℂ Z} {_ : AddCommMonoid Z'} {_ : Module ℂ Z'}
    {A : X ≃ₗ[ℂ] X'} {Λ : X ≃ₗ[ℂ] Z} {Λ' : X' ≃ₗ[ℂ] Z'}
    {Cp : X ≃ₗ[ℂ] Y} {Cq : X' ≃ₗ[ℂ] Y'} {E : Y ≃ₗ[ℂ] Z} {E' : Y' ≃ₗ[ℂ] Z'}
    {G : Y ≃ₗ[ℂ] Y'} {T : Z ≃ₗ[ℂ] Z'}
    (h1 : Λ = Cp.trans E) (h2 : Λ' = Cq.trans E') (h3 : A.trans Cq = Cp.trans G)
    (h4 : E.trans T = G.trans E') :
    A.trans Λ' = Λ.trans T := by
  subst h1 h2
  rw [← LinearEquiv.trans_assoc, h3, LinearEquiv.trans_assoc, ← h4,
    ← LinearEquiv.trans_assoc]

/-- The fixed original arithmetic-lambda map commutes with the actual
normalized model transport. -/
theorem originalArithmeticPointLambdaEquiv_modelTransport
    (f : TwoTermHom (M).d (N).d) (hf : IsQuasiIso f) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((twoTermDetTransport p₀ p₁ q₀ q₁ f hf).baseChange (𝓞 K) ℂ _ _).trans
      (originalArithmeticPointLambdaEquiv C L' hL' σ) =
    (originalArithmeticPointLambdaEquiv C L hL σ).trans
      (cohomologyExteriorTransport (originalArithmeticModelPointH0 C L hL σ L' hL' f hf)
        (originalArithmeticModelPointH1 C L hL σ L' hL' f hf)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : InnerProductSpace.Core ℂ V₀ := originalFiniteCoordinateCore (complexTermBasis p₀)
  letI : InnerProductSpace.Core ℂ V₁ := originalFiniteCoordinateCore (complexTermBasis p₁)
  letI : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₀)
  letI : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V₁)
  letI : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ H₀ := Module.Finite.equiv e₀
  letI : FiniteDimensional ℂ H₁ := Module.Finite.equiv e₁
  letI : InnerProductSpace.Core ℂ (complexTerm (R := 𝓞 K) (K := K) (N).P0) :=
    originalFiniteCoordinateCore (complexTermBasis q₀)
  letI : InnerProductSpace.Core ℂ (complexTerm (R := 𝓞 K) (K := K) (N).P1) :=
    originalFiniteCoordinateCore (complexTermBasis q₁)
  letI : NormedAddCommGroup (complexTerm (R := 𝓞 K) (K := K) (N).P0) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
      (F := complexTerm (R := 𝓞 K) (K := K) (N).P0)
  letI : NormedAddCommGroup (complexTerm (R := 𝓞 K) (K := K) (N).P1) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
      (F := complexTerm (R := 𝓞 K) (K := K) (N).P1)
  letI : InnerProductSpace ℂ (complexTerm (R := 𝓞 K) (K := K) (N).P0) :=
    InnerProductSpace.ofCore _
  letI : InnerProductSpace ℂ (complexTerm (R := 𝓞 K) (K := K) (N).P1) :=
    InnerProductSpace.ofCore _
  letI : FiniteDimensional ℂ (pointH C.toProjectiveFlatRelativeCurve σ
      (complexLine C.toProjectiveFlatRelativeCurve σ L') 0) := Module.Finite.equiv e'₀
  letI : FiniteDimensional ℂ (pointH C.toProjectiveFlatRelativeCurve σ
      (complexLine C.toProjectiveFlatRelativeCurve σ L') 1) := Module.Finite.equiv e'₁
  apply originalLinearEquiv_conjugateSquare
  · exact originalArithmeticPointLambdaEquiv_cohomologyCoordinate C L hL σ
  · exact originalArithmeticPointLambdaEquiv_cohomologyCoordinate C L' hL' σ
  · exact originalTwoTermTransport_topCohomology p₀ p₁ q₀ q₁ f hf
  · exact (originalCohomologyTransport_conjugate
      (Module.finBasis ℂ (TwoTermH0 (complexDifferential (K := K) (M).d)))
      (Module.finBasis ℂ (TwoTermH1 (complexDifferential (K := K) (M).d)))
      e₀ e₁ e'₀ e'₁
      (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H0map
        (originalComplexConeHom_isQuasiIso f hf).1)
      (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H1map
        (originalComplexConeHom_isQuasiIso f hf).2))

end ArithCoh.Faltings.RiemannRochConstruction
