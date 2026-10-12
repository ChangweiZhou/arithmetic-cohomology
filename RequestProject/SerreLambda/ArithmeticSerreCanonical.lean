module

public import RequestProject.SerreLambda.ArithmeticSerreLineNaturality
public import RequestProject.SerreLambda.ArithmeticSerreCoverGeometry
public import RequestProject.SerreLambda.ArithmeticSerreModelRecovery
public import RequestProject.SerreLambda.LineInverseEvaluationNaturality

public import Lean.LibrarySuggestions.Basic

-- Lean 4.28 suggestion-index export times out in this module.
-- Exclude these explicit theorem names only from retrieval metadata;
-- statements, proofs, and kernel checking remain unchanged.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_eq_chosen"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_eq_model_family"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_eq_recomputed_geometric"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_eq_cover_family"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_models_geometric"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_models_source"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_models_target"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_models_naturality"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_covers_geometric"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_covers_source"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_covers_target"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_inverse_evaluation"
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "SERRE_lambda_naturality"


/-! Source draft of the final S6 assembly surface. `SERRE_lambda` is the
actual chosen-embedding trace-induced integral line map, with its independently
recomputed geometric, model, cover, and line-isomorphism identifications.
Full S6 acceptance still requires successful dependency, regression and named
axiom-audit checks; the existence of this source file is not that acceptance.
Embedding independence is the separate S7 scope. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The actual normalized integral Serre isomorphism on the chosen arithmetic
determinant lines, induced by the original geometric residue trace. -/
def SERRE_lambda :
    arithmeticLambdaLine C L hL ≃ₗ[𝓞 K]
      arithmeticLambdaLine C (arithmeticSerreTarget C L hL)
        (arithmeticSerreTarget_locallyRankOne C L hL) :=
  SERRE_lambda_chosen C L hL

@[simp] theorem SERRE_lambda_eq_chosen : SERRE_lambda C L hL = SERRE_lambda_chosen C L hL := rfl

/-- Canonical realization on arbitrary finite models and determinant coordinates
of the original common Čech complexes. -/
abbrev SERRE_lambda_onModels := arithmeticSerreLambdaOnModels C L hL

/-- The official map recovers the identity-model member of the coherent family. -/
theorem SERRE_lambda_eq_model_family :
    SERRE_lambda C L hL =
      SERRE_lambda_onModels C L hL
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
        (arithmeticSerreTargetFiniteModel C L hL)
        (integralDeterminantData (𝓞 K) K
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
        (integralDeterminantData (𝓞 K) K
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P1) :=
  (arithmeticSerreLambdaOnModels_chosen C L hL).symm

/-- Independently rebuilding both actual model lifts and the geometric trace
inverse gives exactly `SERRE_lambda`, with no scalar renormalization. -/
theorem SERRE_lambda_eq_recomputed_geometric :
    SERRE_lambda C L hL =
      arithmeticSerreLambdaGeometricOnModels C L hL
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
        (arithmeticSerreTargetFiniteModel C L hL)
        (integralDeterminantData (𝓞 K) K
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
        (integralDeterminantData (𝓞 K) K
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetFiniteModel C L hL).P1) :=
  (SERRE_lambda_eq_model_family C L hL).trans
    (arithmeticSerreLambdaGeometricOnModels_eq C L hL _ _ _ _ _ _).symm

/-- Genuine arbitrary-cover realization, using actual common-refinement
section comparisons and retaining each supplied finite differential. -/
abbrev SERRE_lambda_onCovers {𝔘 𝔙 : FiniteAffineCover C.X} :=
  arithmeticSerreLambdaOnCovers C L hL (𝔘 := 𝔘) (𝔙 := 𝔙)

/-- The cover family recovers the official line map at its original geometric anchor. -/
theorem SERRE_lambda_eq_cover_family :
    SERRE_lambda C L hL =
      SERRE_lambda_onCovers C L hL
        (arithmeticSerreSourceAnchorModel C L hL) (arithmeticSerreTargetAnchorModel C L hL)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreSourceAnchorModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreSourceAnchorModel C L hL).P1)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetAnchorModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K (arithmeticSerreTargetAnchorModel C L hL).P1) :=
  (arithmeticSerreLambdaOnCovers_anchor C L hL).symm

/- The public family aliases are definitionally the existing coherent families;
these theorem aliases retain their complete original statements and proofs. -/
alias SERRE_lambda_models_geometric := arithmeticSerreLambdaGeometricOnModels_eq
alias SERRE_lambda_models_source := arithmeticSerreLambdaOnModels_source
alias SERRE_lambda_models_target := arithmeticSerreLambdaOnModels_target
alias SERRE_lambda_models_naturality := arithmeticSerreLambdaOnModels_naturality
alias SERRE_lambda_covers_geometric := arithmeticSerreLambdaGeometricOnCovers_eq
alias SERRE_lambda_covers_source := arithmeticSerreLambdaOnCovers_source
alias SERRE_lambda_covers_target := arithmeticSerreLambdaOnCovers_target

/-- The independent inverse-line map preserves the original sheaf-tensor evaluation. -/
alias SERRE_lambda_inverse_evaluation := lineInverseMap_tensor_evaluation

variable {L} {L' : C.X.Modules} (hL' : LocallyRankOne L')

/-- Actual determinant transport of the original line-sheaf isomorphism on
the two chosen arithmetic models, lifted from its original Čech coefficient map. -/
def arithmeticLambdaIsoMap (e : L ≅ L') :
    arithmeticLambdaLine C L hL ≃ₗ[𝓞 K] arithmeticLambdaLine C L' hL' :=
  modelDeterminantAlong
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L' hL')
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L' hL').P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L' hL').P1)
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve e.hom)
    (commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve e)

/-- Original line-sheaf isomorphism naturality of the official integral map.
The contravariant target map is the original omega identity tensor the
original evaluation-normalized inverse-line map. -/
theorem SERRE_lambda_naturality (e : L ≅ L') :
    ((arithmeticLambdaIsoMap C hL hL' e).trans (SERRE_lambda C L' hL')).trans
      (arithmeticLambdaIsoMap C
        (arithmeticSerreTarget_locallyRankOne C L' hL')
        (arithmeticSerreTarget_locallyRankOne C L hL)
        (arithmeticSerreTargetIso C hL hL' e)) = SERRE_lambda C L hL := by
  let P := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL
  let P' := commonCechFiniteModel C.toProjectiveFlatRelativeCurve L' hL'
  let Q := arithmeticSerreTargetFiniteModel C L hL
  let Q' := arithmeticSerreTargetFiniteModel C L' hL'
  have H := arithmeticSerreLambdaOnModels_naturality C L L' hL hL' e P P' Q Q'
    (integralDeterminantData (𝓞 K) K P.P0) (integralDeterminantData (𝓞 K) K P.P1)
    (integralDeterminantData (𝓞 K) K P'.P0) (integralDeterminantData (𝓞 K) K P'.P1)
    (integralDeterminantData (𝓞 K) K Q.P0) (integralDeterminantData (𝓞 K) K Q.P1)
    (integralDeterminantData (𝓞 K) K Q'.P0) (integralDeterminantData (𝓞 K) K Q'.P1)
  let a := arithmeticLambdaIsoMap C hL hL' e
  let b := arithmeticLambdaIsoMap C
    (arithmeticSerreTarget_locallyRankOne C L' hL')
    (arithmeticSerreTarget_locallyRankOne C L hL)
    (arithmeticSerreTargetIso C hL hL' e)
  have ht := arithmeticSerreLambdaOnModels_chosen C L' hL'
  have hs := arithmeticSerreLambdaOnModels_chosen C L hL
  exact (congrArg
    (fun s : arithmeticLambdaLine C L' hL' ≃ₗ[𝓞 K]
      arithmeticLambdaLine C (arithmeticSerreTarget C L' hL')
        (arithmeticSerreTarget_locallyRankOne C L' hL') =>
      (a.trans s).trans b) ht).symm.trans (H.trans hs)

end ArithCoh.SerreLambda
