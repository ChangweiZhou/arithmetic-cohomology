import RequestProject.Archimedean.ComplexLineCohomologyFinite
import FaltingsRRActualHaarChiIsoArrowPrefix
import FaltingsRRActualInsertionArithmeticCech
import FaltingsRRActualInsertionEmbeddingCech
import FaltingsRRActualInsertionRectangleCech
import FaltingsDirectSingleApply
import FaltingsOriginalCoefficientHomNaturality
import FaltingsRROriginalQuotientRowMorphism
import RequestProject.Faltings.OriginalHaarPointFrames
import RequestProject.Faltings.OriginalInsertionHaarChiReadback
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The shared arithmetic-sheaf-isomorphism
application for the fixed signed RR fold. The two original HR coordinate
lattices, actual torsion modules and original pointLambda norm are unchanged.
The only norm is pulled through the actual PB.mapIso determinant map. No
isometry, Jacobian, index, determinant-degree comparison or recurrence is
supplied. All volume and frame identities below are literal applications of
existing coordinate/Jacobian/exterior producers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct Classical BigOperators Matrix nonZeroDivisors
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
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0_naturality)
local macro "arithmeticCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1_naturality)
local macro "embeddingCech%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_naturality)
local macro "rectangleCech0%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0_naturality)
local macro "rectangleCech1%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1_naturality)
local macro "isoCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "isoDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "isoReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionHaarChiReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "isoSingleApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectSingleApply
    `ArithCoh.Faltings.RiemannRochConstruction.originalDirectH_single_apply)
local macro "isoChain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectOriginalChain
    `ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionClosedChain)
local macro "isoCoefficientSquare%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientHomNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientMap_naturality)
local macro "isoFrameChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
namespace ArithCoh.Faltings.RiemannRochConstruction
section ArrowNaturality
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
  (u : N ⟶ M) (σ : K →+* ℂ)
local notation "A" => N
local notation "hA" => hN
local notation "L" => N
local notation "fA" q:arg => cohomologyLinearMap (baseHom C.f) u q
local notation "uσ" => (Scheme.Modules.pullback
  (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u
local notation "φσ" => baseHom (complexFibreMap C σ)
local instance : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

local macro "actualIsoEmbeddingH0_naturality" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHaarChiIsoArrowPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualIsoEmbeddingH0_naturality)

/-- The fixed original scalar iso on pure tensors, followed by the preceding
literal embedding square; no scalar representative is changed. -/
private theorem actualIsoComplexH0_naturality_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH0 C σ M hM
      (z ⊗ₜ[𝓞 K] ((fA 0) x)) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 0 ⊤
      (arithmeticComplexH0 C σ A hA (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  have h := actualIsoEmbeddingH0_naturality C N M hN hM u σ
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)
  simpa only [LinearMap.baseChange_tmul] using h

/-- Exact original arithmeticPoint square for the native vertical row. -/
theorem actualIsoPointH0_naturality :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (arithmeticPointH0 C σ M hM).toLinearMap.comp ((fA 0).baseChange ℂ) =
      (cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 0).comp
        (arithmeticPointH0 C σ N hN).toLinearMap := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
  | tmul z x =>
    have hc := actualIsoComplexH0_naturality_tmul C N M hN hM u σ z x
    have hd := actualIsoDirectH_naturality C N M u σ 0
      (arithmeticComplexH0 C σ N hN (z ⊗ₜ[𝓞 K] x))
    exact (congrArg (directToOriginalComplexH C σ M 0) hc).trans hd

private theorem actualIsoEmbeddingH1_naturality :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    ∀ x : embeddingScalarRing ⊗[𝓞 K] HR (baseHom C.f) A 1,
    arithmeticEmbeddingH1 C σ M hM
      (((fA 1).baseChange embeddingScalarRing) x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 1 ⊤
      (arithmeticEmbeddingH1 C σ A hA x) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  intro x
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let eA := (arithmeticCechH1 C A hA).toModuleIso
  let eN := (arithmeticCechH1 C M hM).toModuleIso
  let f := ModuleCat.ofHom (fA 1)
  let c := HomologicalComplex.homologyMap (originalSysMap% C u).complexMap 1
  let d := HomologicalComplex.homologyMap (rectangleSysMap% C σ u).complexMap 1
  let bA := arithmeticEmbeddingCechHomologyIso C σ A hA 1
  let bN := arithmeticEmbeddingCechHomologyIso C σ M hM 1
  let rA := (complexFibreCechH1 C σ A hA).toModuleIso
  let rN := (complexFibreCechH1 C σ M hM).toModuleIso
  let φ := (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
  let r := ModuleCat.ofHom (H'mapR (baseAction φ (directComplexLine C σ A))
    (baseAction φ (directComplexLine C σ M)) ((SheafOfModules.toSheaf _).map uσ)
    (toSheaf_map_baseAct_comm φ uσ) 1 ⊤)
  have hc : c ≫ eN.hom = eA.hom ≫ f := by
    ext y
    exact arithmeticCech1% C u hN hM y
  have hci : f ≫ eN.inv = eA.inv ≫ c := by
    calc
      f ≫ eN.inv = eA.inv ≫ (eA.hom ≫ f) ≫ eN.inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eA.inv ≫ (c ≫ eN.hom) ≫ eN.inv := by rw [hc]
      _ = eA.inv ≫ c := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hb : F.map c ≫ bN.hom = bA.hom ≫ d :=
    embeddingCech% C σ u hN hM 1
  have hr : d ≫ rN.hom = rA.hom ≫ r := by
    ext y
    exact rectangleCech1% C σ u hN hM y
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
private theorem actualIsoComplexH1_naturality_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 1) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH1 C σ M hM
      (z ⊗ₜ[𝓞 K] ((fA 1) x)) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 1 ⊤
      (arithmeticComplexH1 C σ A hA (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  have h := actualIsoEmbeddingH1_naturality C N M hN hM u σ
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)
  simpa only [LinearMap.baseChange_tmul] using h

/-- Exact original arithmeticPoint square for the native vertical row. -/
theorem actualIsoPointH1_naturality :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (arithmeticPointH1 C σ M hM).toLinearMap.comp ((fA 1).baseChange ℂ) =
      (cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 1).comp
        (arithmeticPointH1 C σ N hN).toLinearMap := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
  | tmul z x =>
    have hc := actualIsoComplexH1_naturality_tmul C N M hN hM u σ z x
    have hd := actualIsoDirectH_naturality C N M u σ 1
      (arithmeticComplexH1 C σ N hN (z ⊗ₜ[𝓞 K] x))
    exact (congrArg (directToOriginalComplexH C σ M 1) hc).trans hd

end ArrowNaturality

end ArithCoh.Faltings.RiemannRochConstruction
