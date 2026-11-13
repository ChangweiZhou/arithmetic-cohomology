import FaltingsRRActualInsertionArithmeticCech
import FaltingsRRActualInsertionEmbeddingCech
import FaltingsRRActualInsertionRectangleCech
import RequestProject.Faltings.OriginalVerticalHaarDirectNaturality
import RequestProject.Faltings.OriginalVerticalHaarTransportedNorm
import FaltingsRRVerticalNativeUnitArrow
import FaltingsRRActualFiniteSignedNorm
import FaltingsRRActualVerticalGeometricDegree
import RequestProject.Faltings.Calculus.OriginalVerticalComponentAnyLineLogEuler
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

/-! exact fixed-native-head application.
This uses the original row, original arithmeticPoint maps, the specific existing
native/fixed/unit iso, and the actual finite norm-list tail. No arbitrary norm
family, isometry or RR recurrence is a premise. The final fixed-list native/fixed
arithmetic carrier comparison and the canonical/local-intersection readbacks are
not asserted by the head arithmetic equality below. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Faltings.Calculus
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open ArithCoh.Archimedean.ComplexPointInsertion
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
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section NativeComparison
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (headLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "v" => (headLines% actualRRVerticalPlace) C p hp
local notation "hx" => (headLines% actualRRVerticalPlace_image) C p hp
local notation "A" => N
local notation "hA" => hN
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx N hN
local notation "u" => (directVerticalOriginalRow C hregular hdim p v hx N hN).f
local notation "fA" q:arg => (headIndex% verticalF) C hregular hdim p v hx N hN q
local notation "uσ" => (Scheme.Modules.pullback
  (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u
local notation "φσ" => baseHom (complexFibreMap C σ)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.:"
  err.flush

local instance : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadEmbeddingH0_naturality"
  err.flush


private theorem verticalHeadEmbeddingH0_naturality :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    ∀ x : embeddingScalarRing ⊗[𝓞 K] HR (baseHom C.f) A 0,
    arithmeticEmbeddingH0 C σ M hM
      (((fA 0).baseChange embeddingScalarRing) x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 0 ⊤
      (arithmeticEmbeddingH0 C σ A hA x) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  intro x
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let eA := (arithmeticCechH0 C A).toModuleIso
  let eN := (arithmeticCechH0 C M).toModuleIso
  let f := ModuleCat.ofHom (fA 0)
  let c := HomologicalComplex.homologyMap (originalSysMap% C u).complexMap 0
  let d := HomologicalComplex.homologyMap (rectangleSysMap% C σ u).complexMap 0
  let bA := arithmeticEmbeddingCechHomologyIso C σ A hA 0
  let bN := arithmeticEmbeddingCechHomologyIso C σ M hM 0
  let rA := (complexFibreCechH0 C σ A).toModuleIso
  let rN := (complexFibreCechH0 C σ M).toModuleIso
  let φ := (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
  let r := ModuleCat.ofHom (H'mapR (baseAction φ (directComplexLine C σ A))
    (baseAction φ (directComplexLine C σ M)) ((SheafOfModules.toSheaf _).map uσ)
    (toSheaf_map_baseAct_comm φ uσ) 0 ⊤)
  have hc : c ≫ eN.hom = eA.hom ≫ f := by
    ext y
    exact arithmeticCech0% C u y
  have hci : f ≫ eN.inv = eA.inv ≫ c := by
    calc
      f ≫ eN.inv = eA.inv ≫ (eA.hom ≫ f) ≫ eN.inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eA.inv ≫ (c ≫ eN.hom) ≫ eN.inv := by rw [hc]
      _ = eA.inv ≫ c := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hb : F.map c ≫ bN.hom = bA.hom ≫ d :=
    embeddingCech% C σ u hN hM 0
  have hr : d ≫ rN.hom = rA.hom ≫ r := by
    ext y
    exact rectangleCech0% C σ u y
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
  exact congrArg (fun sectionMap => sectionMap x) hh

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadComplexH0_naturality_tmul"
  err.flush


/-- The fixed original scalar iso on pure tensors, followed by the preceding
literal embedding square; no scalar representative is changed. -/
private theorem verticalHeadComplexH0_naturality_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH0 C σ M hM
      (z ⊗ₜ[𝓞 K] ((fA 0) x)) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 0 ⊤
      (arithmeticComplexH0 C σ A hA (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  have h := verticalHeadEmbeddingH0_naturality C hregular hdim p hp N hN σ
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)
  simpa only [LinearMap.baseChange_tmul] using h

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadPointH0_naturality"
  err.flush


/-- Exact original arithmeticPoint square for the native vertical row. -/
theorem verticalHeadPointH0_naturality :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (arithmeticPointH0 C σ M hM).toLinearMap.comp ((fA 0).baseChange ℂ) =
      (cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 0).comp
        (arithmeticPointH0 C σ N hN).toLinearMap := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y haddLeft haddRight =>
      simp only [LinearMap.comp_apply, map_add, haddLeft, haddRight]
  | tmul z x =>
    have hc := verticalHeadComplexH0_naturality_tmul C hregular hdim p hp N hN σ z x
    have hd := originalVerticalHaarDirectH_naturality C hregular hdim p v hx N hN σ 0
      (arithmeticComplexH0 C σ N hN (z ⊗ₜ[𝓞 K] x))
    exact (congrArg (directToOriginalComplexH C σ M 0) hc).trans hd

end NativeComparison

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadEmbeddingH0_naturality
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadComplexH0_naturality_tmul
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadPointH0_naturality
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadEmbeddingH0_naturality,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadComplexH0_naturality_tmul,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadPointH0_naturality] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "EXACT NATIVE HAAR DECLARATION SLICE AUDIT COMPLETE"
