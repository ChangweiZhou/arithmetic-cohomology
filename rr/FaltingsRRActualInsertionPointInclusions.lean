import FaltingsRRActualInsertionArithmeticCech
import FaltingsRRActualInsertionEmbeddingCech
import FaltingsRRActualInsertionRectangleCech
import FaltingsRRActualInsertionDirectNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

/-! Literal original arithmetic inclusion squares sf/sh. All maps are the
existing arithmeticPoint comparisons, originalImageInclusion and original
kernel map. No kappa bijectivity, delta square, or metric datum is assumed.
CHECKED COMPONENT SOURCE. Its four imported comparison applications are checked separately;
cache those unchanged owners before checking this actual endpoint composition. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct
local elab "arithmeticStandardOpens" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingBase" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingScalarRing" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCechHomologyIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreCechH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticComplexH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH1" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH1
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "directToOriginalComplexH" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local macro "originalSysMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalSystemMap)
local macro "rectangleSysMap%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticRectangleSystemMap)
local macro "arithmeticCech0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech
    `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticCechH0_inclusion)
local macro "arithmeticCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech
    `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticCechH1_inclusion)
local macro "embeddingCech%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech
    `ArithCoh.Faltings.RiemannRochConstruction.actualEmbeddingCechHomologyIso_inclusion)
local macro "rectangleCech0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.actualRectangleCechH0_inclusion)
local macro "rectangleCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.actualRectangleCechH1_inclusion)
local macro "directInsertion%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionDirectNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.actualInsertionDirectH_naturality)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "A" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "u" => (insertionSequence E.ι N).f
local notation "uσ" => (Scheme.Modules.pullback
  (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u
local notation "φσ" => baseHom (complexFibreMap C σ)
local instance actualInsertionPointHasExt : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ))
      AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

/-- Compose the original arithmetic, tensor and rectangle comparison squares. -/
private theorem actualEmbeddingH0_inclusion :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    ∀ x : embeddingScalarRing ⊗[𝓞 K] HR (baseHom C.f) A 0,
    arithmeticEmbeddingH0 C σ N hN
      (((originalImageInclusion C E N 0).baseChange embeddingScalarRing) x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 0 ⊤
      (arithmeticEmbeddingH0 C σ A hA x) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  intro x
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let eA := (arithmeticCechH0 C A).toModuleIso
  let eN := (arithmeticCechH0 C N).toModuleIso
  let f := ModuleCat.ofHom (originalImageInclusion C E N 0)
  let c := HomologicalComplex.homologyMap (originalSysMap% C u).complexMap 0
  let d := HomologicalComplex.homologyMap (rectangleSysMap% C σ u).complexMap 0
  let bA := arithmeticEmbeddingCechHomologyIso C σ A hA 0
  let bN := arithmeticEmbeddingCechHomologyIso C σ N hN 0
  let rA := (complexFibreCechH0 C σ A).toModuleIso
  let rN := (complexFibreCechH0 C σ N).toModuleIso
  let φ := (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
  let r := ModuleCat.ofHom (H'mapR (baseAction φ (directComplexLine C σ A))
    (baseAction φ (directComplexLine C σ N)) ((SheafOfModules.toSheaf _).map uσ)
    (toSheaf_map_baseAct_comm φ uσ) 0 ⊤)
  have hc : c ≫ eN.hom = eA.hom ≫ f := by
    ext y
    exact arithmeticCech0% C E N y
  have hci : f ≫ eN.inv = eA.inv ≫ c := by
    calc
      f ≫ eN.inv = eA.inv ≫ (eA.hom ≫ f) ≫ eN.inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eA.inv ≫ (c ≫ eN.hom) ≫ eN.inv := by rw [hc]
      _ = eA.inv ≫ c := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hb : F.map c ≫ bN.hom = bA.hom ≫ d :=
    embeddingCech% C σ E N hN 0
  have hr : d ≫ rN.hom = rA.hom ≫ r := by
    ext y
    exact rectangleCech0% C σ E N y
  have hh : F.map f ≫ (F.map eN.inv ≫ bN.hom ≫ rN.hom) =
      (F.map eA.inv ≫ bA.hom ≫ rA.hom) ≫ r := by
    calc
      _ = F.map (f ≫ eN.inv) ≫ bN.hom ≫ rN.hom := by
        simp only [Functor.map_comp, Category.assoc]
      _ = F.map (eA.inv ≫ c) ≫ bN.hom ≫ rN.hom := by rw [hci]
      _ = F.map eA.inv ≫ (F.map c ≫ bN.hom) ≫ rN.hom := by
        simp only [Functor.map_comp, Category.assoc]
      _ = F.map eA.inv ≫ (bA.hom ≫ d) ≫ rN.hom := by rw [hb]
      _ = (F.map eA.inv ≫ bA.hom ≫ rA.hom) ≫ r := by
        simp only [Category.assoc]
        rw [hr]
  exact congrArg (fun v => v x) hh

/-- The fixed original scalar iso on pure tensors, followed by the preceding
literal embedding square; no scalar representative is changed. -/
private theorem actualComplexH0_inclusion_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH0 C σ N hN
      (z ⊗ₜ[𝓞 K] originalImageInclusion C E N 0 x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 0 ⊤
      (arithmeticComplexH0 C σ A hA (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  have h := actualEmbeddingH0_inclusion C σ E N hN
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)
  simpa only [LinearMap.baseChange_tmul] using h

/-- The actual arithmetic row-map equation in degree 0. The kernel comparison
is kept as its original map, with no injectivity or surjectivity hypothesis. -/
private theorem actualArithmeticPointH0_inclusion :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (arithmeticPointH0 C σ N hN).toLinearMap.comp
      ((originalImageInclusion C E N 0).baseChange ℂ) =
    ((cohomologyLinearMap φσ
      (insertionSequence (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N)).f 0).comp
      (cohomologyLinearMap φσ (arithmeticOriginalKernelSheafMap C σ E N) 0)).comp
      (arithmeticPointH0 C σ A hA).toLinearMap := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
  | tmul z x =>
    have hc := actualComplexH0_inclusion_tmul C σ E N hN z x
    have hd := directInsertion% C σ E N 0
      (arithmeticComplexH0 C σ A hA (z ⊗ₜ[𝓞 K] x))
    have hi := congrArg (fun v => cohomologyLinearMap φσ v 0)
      (arithmeticOriginalKernelSheafMap_inclusion C σ E N)
    dsimp only at hi
    rw [map_comp] at hi
    have hit := congrArg (fun v => v (arithmeticPointH0 C σ A hA (z ⊗ₜ[𝓞 K] x))) hi
    have hs := congrArg (directToOriginalComplexH C σ N 0) hc
    exact hs.trans (hd.trans hit.symm)

/-- Compose the original arithmetic, tensor and rectangle comparison squares. -/
private theorem actualEmbeddingH1_inclusion :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    ∀ x : embeddingScalarRing ⊗[𝓞 K] HR (baseHom C.f) A 1,
    arithmeticEmbeddingH1 C σ N hN
      (((originalImageInclusion C E N 1).baseChange embeddingScalarRing) x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 1 ⊤
      (arithmeticEmbeddingH1 C σ A hA x) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  intro x
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let eA := (arithmeticCechH1 C A hA).toModuleIso
  let eN := (arithmeticCechH1 C N hN).toModuleIso
  let f := ModuleCat.ofHom (originalImageInclusion C E N 1)
  let c := HomologicalComplex.homologyMap (originalSysMap% C u).complexMap 1
  let d := HomologicalComplex.homologyMap (rectangleSysMap% C σ u).complexMap 1
  let bA := arithmeticEmbeddingCechHomologyIso C σ A hA 1
  let bN := arithmeticEmbeddingCechHomologyIso C σ N hN 1
  let rA := (complexFibreCechH1 C σ A hA).toModuleIso
  let rN := (complexFibreCechH1 C σ N hN).toModuleIso
  let φ := (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
  let r := ModuleCat.ofHom (H'mapR (baseAction φ (directComplexLine C σ A))
    (baseAction φ (directComplexLine C σ N)) ((SheafOfModules.toSheaf _).map uσ)
    (toSheaf_map_baseAct_comm φ uσ) 1 ⊤)
  have hc : c ≫ eN.hom = eA.hom ≫ f := by
    ext y
    exact arithmeticCech1% C E N hN y
  have hci : f ≫ eN.inv = eA.inv ≫ c := by
    calc
      f ≫ eN.inv = eA.inv ≫ (eA.hom ≫ f) ≫ eN.inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eA.inv ≫ (c ≫ eN.hom) ≫ eN.inv := by rw [hc]
      _ = eA.inv ≫ c := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hb : F.map c ≫ bN.hom = bA.hom ≫ d :=
    embeddingCech% C σ E N hN 1
  have hr : d ≫ rN.hom = rA.hom ≫ r := by
    ext y
    exact rectangleCech1% C σ E N hN y
  have hh : F.map f ≫ (F.map eN.inv ≫ bN.hom ≫ rN.hom) =
      (F.map eA.inv ≫ bA.hom ≫ rA.hom) ≫ r := by
    calc
      _ = F.map (f ≫ eN.inv) ≫ bN.hom ≫ rN.hom := by
        simp only [Functor.map_comp, Category.assoc]
      _ = F.map (eA.inv ≫ c) ≫ bN.hom ≫ rN.hom := by rw [hci]
      _ = F.map eA.inv ≫ (F.map c ≫ bN.hom) ≫ rN.hom := by
        simp only [Functor.map_comp, Category.assoc]
      _ = F.map eA.inv ≫ (bA.hom ≫ d) ≫ rN.hom := by rw [hb]
      _ = (F.map eA.inv ≫ bA.hom ≫ rA.hom) ≫ r := by
        simp only [Category.assoc]
        rw [hr]
  exact congrArg (fun v => v x) hh

/-- The fixed original scalar iso on pure tensors, followed by the preceding
literal embedding square; no scalar representative is changed. -/
private theorem actualComplexH1_inclusion_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 1) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH1 C σ N hN
      (z ⊗ₜ[𝓞 K] originalImageInclusion C E N 1 x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 1 ⊤
      (arithmeticComplexH1 C σ A hA (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  have h := actualEmbeddingH1_inclusion C σ E N hN
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)
  simpa only [LinearMap.baseChange_tmul] using h

/-- The actual arithmetic row-map equation in degree 1. The kernel comparison
is kept as its original map, with no injectivity or surjectivity hypothesis. -/
private theorem actualArithmeticPointH1_inclusion :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (arithmeticPointH1 C σ N hN).toLinearMap.comp
      ((originalImageInclusion C E N 1).baseChange ℂ) =
    ((cohomologyLinearMap φσ
      (insertionSequence (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N)).f 1).comp
      (cohomologyLinearMap φσ (arithmeticOriginalKernelSheafMap C σ E N) 1)).comp
      (arithmeticPointH1 C σ A hA).toLinearMap := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
  | tmul z x =>
    have hc := actualComplexH1_inclusion_tmul C σ E N hN z x
    have hd := directInsertion% C σ E N 1
      (arithmeticComplexH1 C σ A hA (z ⊗ₜ[𝓞 K] x))
    have hi := congrArg (fun v => cohomologyLinearMap φσ v 1)
      (arithmeticOriginalKernelSheafMap_inclusion C σ E N)
    dsimp only at hi
    rw [map_comp] at hi
    have hit := congrArg (fun v => v (arithmeticPointH1 C σ A hA (z ⊗ₜ[𝓞 K] x))) hi
    have hs := congrArg (directToOriginalComplexH C σ N 1) hc
    exact hs.trans (hd.trans hit.symm)

#print axioms actualArithmeticPointH0_inclusion
#print axioms actualArithmeticPointH1_inclusion
end ArithCoh.Faltings.RiemannRochConstruction
