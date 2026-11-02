module

public import RequestProject.SerreLambda.CommonTwistDualSheafComparison
public import RequestProject.SerreLambda.AffineResolutionHomRowNaturality
public import RequestProject.PNSerreDuality.S3BDualSheafRows

/-! The actual common dual sheaf maps have the prescribed affine Hom-row
maps, hence their original Ext action. In particular the left comparison is
a genuine evaluated quasi-isomorphism, proved before any Serre target square. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite
open ArithCoh.Projective ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (V : (space R N).Opens) (hV : IsAffineOpen V)
  (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

/-- The complete evaluated left chain map, in the original Hom coordinates. -/
theorem commonTwistDualSheafLeft_evaluation_hom :
    (((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft R N F G f)) ≫
        (commonTwistDualSheafEvaluationIso R N F G f V a ha).hom =
      (s3bDualSheafSectionHomRowIso R N F V a ha).hom ≫
        affineResolutionHomRowMap (commonTwistSectionResolution R N F G f V hV a ha)
          (s3bAffineSectionResolution R N F V hV a ha)
          (commonTwistSectionLeftHom R N F G f V hV a ha)
          (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  exact commonTwistDualSheafLeftTermMap_hom R N F G f V a ha q y

/-- The complete evaluated right chain map retains the original source map. -/
theorem commonTwistDualSheafRight_evaluation_hom :
    (((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (commonTwistDualSheafRight R N F G f)) ≫
        (commonTwistDualSheafEvaluationIso R N F G f V a ha).hom =
      (s3bDualSheafSectionHomRowIso R N G V a ha).hom ≫
        affineResolutionHomRowMap (commonTwistSectionResolution R N F G f V hV a ha)
          (s3bAffineSectionResolution R N G V hV a ha)
          (commonTwistSectionRightHom R N F G f V hV a ha)
          (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  exact commonTwistDualSheafRightTermMap_hom R N F G f V a ha q y

include hV a ha in
/-- The actual evaluated left dual map is a quasi-isomorphism, since the
underlying affine resolution comparison lies over the identity. -/
theorem commonTwistDualSheafLeft_evaluation_quasiIso :
    QuasiIso (((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft R N F G f)) := by
  let P := commonTwistSectionResolution R N F G f V hV a ha
  let Q := s3bAffineSectionResolution R N F V hV a ha
  let W := ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)
  let φ := commonTwistSectionLeftHom R N F G f V hV a ha
  let ψ := ((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft R N F G f)
  letI := affineResolutionHomRowMap_quasiIso_over_id P W Q φ
  haveI : QuasiIso (ψ ≫ (commonTwistDualSheafEvaluationIso R N F G f V a ha).hom) := by
    change QuasiIso (((SheafOfModules.evaluation _ (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft R N F G f) ≫ _)
    rw [commonTwistDualSheafLeft_evaluation_hom R N F G f V hV a ha]
    infer_instance
  exact quasiIso_of_comp_right ψ (commonTwistDualSheafEvaluationIso R N F G f V a ha).hom

/-- The original common section homology computes Ext by the actual pairing
and actual projective-resolution cocycle class. -/
def commonTwistDualSectionExtEquiv (q : ℕ) :
    ((((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (commonTwistDualSheafComplex R N F G f)).homology q) ≃ₗ[Γ(space R N, V)]
      CategoryTheory.Abelian.Ext (ModuleCat.of Γ(space R N, V) Γ(F, V))
        (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q :=
  (((HomologicalComplex.homologyFunctor (ModuleCat Γ(space R N, V)) (ComplexShape.up ℕ) q).mapIso
    (commonTwistDualSheafEvaluationIso R N F G f V a ha)).toLinearEquiv).trans
      (commonTwistDualSheafHomExtEquiv R N F G f V hV a ha q)

/-- The actual left sheaf-map homology preserves the original Ext class,
because the common left resolution map lies over the identity. -/
theorem commonTwistDualSheafLeft_homology_ext (q : ℕ)
    (z : (s3bDualSheafSectionComplex R N F V).homology q) :
    commonTwistDualSectionExtEquiv R N F G f V hV a ha q
      (HomologicalComplex.homologyMap
        (((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft R N F G f)) q z) =
      s3bDualSheafSectionExtEquiv R N F V hV a ha q z := by
  have H := congrArg (fun u : s3bDualSheafSectionComplex R N F V ⟶
      commonTwistDualSheafHomRow R N F G f V =>
        (HomologicalComplex.homologyMap u q).hom z)
    (commonTwistDualSheafLeft_evaluation_hom R N F G f V hV a ha)
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] at H
  change commonTwistDualSheafHomExtEquiv R N F G f V hV a ha q
    ((HomologicalComplex.homologyMap (commonTwistDualSheafEvaluationIso R N F G f V a ha).hom q).hom
      ((HomologicalComplex.homologyMap
        (((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft R N F G f)) q).hom z)) = _
  refine (congrArg (fun v => commonTwistDualSheafHomExtEquiv R N F G f V hV a ha q v) H).trans ?_
  have Hext := affineResolutionHomRowMap_ext
    (commonTwistSectionResolution R N F G f V hV a ha)
    (s3bAffineSectionResolution R N F V hV a ha)
    (commonTwistSectionLeftHom R N F G f V hV a ha)
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q
    (HomologicalComplex.homologyMap (s3bDualSheafSectionHomRowIso R N F V a ha).hom q z)
  simpa only [CategoryTheory.Abelian.Ext.mk₀_id_comp] using Hext

/-- Actual right sheaf-map homology has exactly the original Ext pullback. -/
theorem commonTwistDualSheafRight_homology_ext (q : ℕ)
    (z : (s3bDualSheafSectionComplex R N G V).homology q) :
    commonTwistDualSectionExtEquiv R N F G f V hV a ha q
      (HomologicalComplex.homologyMap
        (((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (commonTwistDualSheafRight R N F G f)) q z) =
      (CategoryTheory.Abelian.Ext.mk₀ (s3bAffineSectionMap V f)).comp
        (s3bDualSheafSectionExtEquiv R N G V hV a ha q z) (zero_add q) := by
  have H := congrArg (fun u : s3bDualSheafSectionComplex R N G V ⟶
      commonTwistDualSheafHomRow R N F G f V =>
        (HomologicalComplex.homologyMap u q).hom z)
    (commonTwistDualSheafRight_evaluation_hom R N F G f V hV a ha)
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply] at H
  change commonTwistDualSheafHomExtEquiv R N F G f V hV a ha q
    ((HomologicalComplex.homologyMap (commonTwistDualSheafEvaluationIso R N F G f V a ha).hom q).hom
      ((HomologicalComplex.homologyMap
        (((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (commonTwistDualSheafRight R N F G f)) q).hom z)) = _
  refine (congrArg (fun v => commonTwistDualSheafHomExtEquiv R N F G f V hV a ha q v) H).trans ?_
  exact affineResolutionHomRowMap_ext
    (commonTwistSectionResolution R N F G f V hV a ha)
    (s3bAffineSectionResolution R N G V hV a ha)
    (commonTwistSectionRightHom R N F G f V hV a ha)
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q _

end ArithCoh.SerreLambda
