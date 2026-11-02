import FaltingsOriginalCompleteRectangleH1Readback

/-! Exact original embedding-cycle proof bodies from the accepted isolated
representative cut, now referencing the unchanged COMPLETE original map owner.
Only private-name access is adapted. No carrier, map, or comparison is redefined. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.CechRes CategoryTheory.Abelian
open scoped TensorProduct
local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "embeddingScalarRing" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing)
local macro "embeddingBase" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase)
local elab "embeddingExtension_additive" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingExtension_additive
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingExtension_preservesHomology" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingExtension_preservesHomology
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
/-- The existing scalar-extension comparison on the literal quotient class of
an original Cech cocycle. Its image cycle is built with the SAME preservation
isomorphism used in arithmeticEmbeddingCechHomologyIso, not an extra comparison. -/
private theorem arithmeticEmbeddingCechHomologyIso_original_cycle
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    ∀ (a : embeddingScalarRing) (c : (A.sc 1).moduleCatLeftHomologyData.K),
      (arithmeticEmbeddingCechHomologyIso C σ L hL 1).hom
        (a ⊗ₜ[𝓞 K] (A.sc 1).moduleCatHomologyIso.inv
          ((A.sc 1).moduleCatLeftHomologyData.π c)) =
        B.homologyπ 1
          (HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ L hL).hom 1
            (((A.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv
              (a ⊗ₜ[𝓞 K] c))) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let h := (A.sc 1).moduleCatLeftHomologyData
  dsimp only
  intro a c
  have hh : F.map (A.sc 1).moduleCatHomologyIso.inv ≫
      ((A.sc 1).mapHomologyIso F).inv = (h.map F).homologyIso.inv := by
    rw [h.mapHomologyIso_eq F]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
    rw [← Category.assoc, ← Functor.map_comp]
    change F.map ((A.sc 1).moduleCatHomologyIso.inv ≫
      (A.sc 1).moduleCatHomologyIso.hom) ≫ _ = _
    rw [Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
  have hπ := congrArg (fun v => v (a ⊗ₜ[𝓞 K] c))
    (h.map F).π_comp_homologyIso_inv
  change (h.map F).homologyIso.inv (a ⊗ₜ[𝓞 K] h.π c) =
    ((A.sc 1).map F).homologyπ ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)) at hπ
  change HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L hL).hom 1
    (((F.map (A.sc 1).moduleCatHomologyIso.inv) ≫
      ((A.sc 1).mapHomologyIso F).inv) (a ⊗ₜ[𝓞 K] h.π c)) = _
  rw [hh]
  have hπmap := congrArg
    (fun y => HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L hL).hom 1 y) hπ
  have hn := congrArg (fun v => v ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)))
    (HomologicalComplex.homologyπ_naturality (arithmeticEmbeddingCechIso C σ L hL).hom 1)
  exact hπmap.trans hn

/-- The same target cycle has exactly the accepted original cochain tensor
image as its underlying cocycle. No scalar or alternative map is inserted. -/
private theorem arithmeticEmbeddingCechHomologyIso_original_cycle_cochain
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    letI := embeddingExtension_additive σ
    letI := embeddingExtension_preservesHomology σ
    let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
    let B := systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
    let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
    ∀ (a : embeddingScalarRing) (c : (A.sc 1).moduleCatLeftHomologyData.K),
      B.iCycles 1
        (HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ L hL).hom 1
          (((A.sc 1).moduleCatLeftHomologyData.map F).cyclesIso.inv
            (a ⊗ₜ[𝓞 K] c))) =
      (arithmeticEmbeddingCechIso C σ L hL).hom.f 1
        (a ⊗ₜ[𝓞 K] (A.sc 1).moduleCatLeftHomologyData.i c) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let A := systemCechComplex (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let h := (A.sc 1).moduleCatLeftHomologyData
  dsimp only
  intro a c
  have hi := congrArg (fun v => v (a ⊗ₜ[𝓞 K] c))
    (h.map F).cyclesIso_inv_comp_iCycles
  have hn := congrArg (fun v => v ((h.map F).cyclesIso.inv (a ⊗ₜ[𝓞 K] c)))
    (HomologicalComplex.cyclesMap_i (arithmeticEmbeddingCechIso C σ L hL).hom 1)
  exact hn.trans (congrArg ((arithmeticEmbeddingCechIso C σ L hL).hom.f 1) hi)


#print axioms arithmeticEmbeddingCechHomologyIso_original_cycle
#print axioms arithmeticEmbeddingCechHomologyIso_original_cycle_cochain
end ArithCoh.Faltings.RiemannRochConstruction
