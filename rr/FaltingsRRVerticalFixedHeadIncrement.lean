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

/-! UNCOMPILED SOURCE-ONLY exact fixed-native-head application.
This uses the original row, original arithmeticPoint maps, the specific existing
native/fixed/unit iso, and the actual finite norm-list tail. No arbitrary norm
family, isometry or RR recurrence is a premise. The final fixed-list native/fixed
arithmetic carrier comparison and the canonical/local-intersection readbacks are
not asserted by the head arithmetic equality below. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.Faltings.Calculus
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
local instance : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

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
  exact congrArg (fun t => t x) hh

/-- The fixed original scalar iso on pure tensors, followed by the preceding
literal embedding square; no scalar representative is changed. -/
private theorem verticalHeadComplexH0_naturality_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH0 C σ M hM
      (z ⊗ₜ[𝓞 K] (fA 0) x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 0 ⊤
      (arithmeticComplexH0 C σ A hA (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  have h := verticalHeadEmbeddingH0_naturality C hregular hdim p hp N hN σ
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)
  simpa only [LinearMap.baseChange_tmul] using h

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
  | add x y ihx ihy => simp only [LinearMap.comp_apply, map_add, ihx, ihy]
  | tmul z x =>
    have hc := verticalHeadComplexH0_naturality_tmul C hregular hdim p hp N hN σ z x
    have hd := originalVerticalHaarDirectH_naturality C hregular hdim p v hx N hN σ 0
      (arithmeticComplexH0 C σ N hN (z ⊗ₜ[𝓞 K] x))
    exact (congrArg (directToOriginalComplexH C σ M 0) hc).trans hd

private theorem verticalHeadEmbeddingH1_naturality :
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
  exact congrArg (fun t => t x) hh

/-- The fixed original scalar iso on pure tensors, followed by the preceding
literal embedding square; no scalar representative is changed. -/
private theorem verticalHeadComplexH1_naturality_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 1) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH1 C σ M hM
      (z ⊗ₜ[𝓞 K] (fA 1) x) =
    H'map ((SheafOfModules.toSheaf _).map uσ) 1 ⊤
      (arithmeticComplexH1 C σ A hA (z ⊗ₜ[𝓞 K] x)) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  have h := verticalHeadEmbeddingH1_naturality C hregular hdim p hp N hN σ
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)
  simpa only [LinearMap.baseChange_tmul] using h

/-- Exact original arithmeticPoint square for the native vertical row. -/
theorem verticalHeadPointH1_naturality :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (arithmeticPointH1 C σ M hM).toLinearMap.comp ((fA 1).baseChange ℂ) =
      (cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 1).comp
        (arithmeticPointH1 C σ N hN).toLinearMap := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp only [LinearMap.comp_apply, map_zero]
  | add x y ihx ihy => simp only [LinearMap.comp_apply, map_add, ihx, ihy]
  | tmul z x =>
    have hc := verticalHeadComplexH1_naturality_tmul C hregular hdim p hp N hN σ z x
    have hd := originalVerticalHaarDirectH_naturality C hregular hdim p v hx N hN σ 1
      (arithmeticComplexH1 C σ N hN (z ⊗ₜ[𝓞 K] x))
    exact (congrArg (directToOriginalComplexH C σ M 1) hc).trans hd

local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ N)
    (pullback_locallyRankOne (complexFibreι C σ) N hN) q
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ M) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ M)
    (pullback_locallyRankOne (complexFibreι C σ) M hM) q

set_option maxHeartbeats 1000000 in
/-- The actual double scalar extension used by the Haar frame, not a newly
chosen base-change comparison. -/
private theorem verticalHeadScalarExtension_naturality (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x,
    originalHaarPointScalarExtension C M hM σ q
      (((fA q).baseChange K).baseChange ℂ x) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) q
        (originalHaarPointScalarExtension C N hN σ q x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  fin_cases q
  · change arithmeticPointH0 C σ M hM
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) M 0) (((fA 0).baseChange K).baseChange ℂ x)) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 0
        (arithmeticPointH0 C σ N hN
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) N 0) x))
    rw [LinearMap.baseChange_baseChange]
    simp only [LinearMap.comp_apply]
    erw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 0) x))
      (verticalHeadPointH0_naturality C hregular hdim p hp N hN σ)
  · change arithmeticPointH1 C σ M hM
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) M 1) (((fA 1).baseChange K).baseChange ℂ x)) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 1
        (arithmeticPointH1 C σ N hN
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) N 1) x))
    rw [LinearMap.baseChange_baseChange]
    simp only [LinearMap.comp_apply]
    erw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 1) x))
      (verticalHeadPointH1_naturality C hregular hdim p hp N hN σ)

/-- The original Haar cohomology map is literally the original pulled-back
native row arrow in both degrees. No degreewise L2 metric is invoked. -/
theorem verticalHeadHaarPointMap_eq (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalVerticalHaarPointMap C hregular hdim p v hx N hN σ q).toLinearMap =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) q := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext x
  change originalHaarPointScalarExtension C M hM σ q
      (((fA q).baseChange K).baseChange ℂ
        ((originalHaarPointScalarExtension C N hN σ q).symm x)) = _
  simpa only [LinearEquiv.apply_symm_apply] using
    verticalHeadScalarExtension_naturality C hregular hdim p hp N hN σ q
      ((originalHaarPointScalarExtension C N hN σ q).symm x)

open ArithCoh.FiniteHermitian

/-- Only the inverse law of existing exterior transport, evaluated on its
existing finite basis; no new determinant construction. -/
private theorem verticalHeadTopTransport_symm
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (e : X ≃ₗ[ℂ] Y) :
    topExteriorTransport e.symm = (topExteriorTransport e).symm := by
  apply LinearEquiv.toLinearMap_injective
  apply detExterior_linearMap_ext (Module.finBasis ℂ Y)
  change topExteriorTransport e.symm (topDetVector (Module.finBasis ℂ Y)) =
    (topExteriorTransport e).symm (topDetVector (Module.finBasis ℂ Y))
  apply (topExteriorTransport e).injective
  rw [LinearEquiv.apply_symm_apply, topExteriorTransport_topDetVector,
    topExteriorTransport_topDetVector]
  have hb : ((Module.finBasis ℂ Y).map e.symm).map e = Module.finBasis ℂ Y := by
    ext i
    simp only [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [hb]

private theorem verticalHeadCohomologyTransport_symm
    {X0 X1 Y0 Y1 : Type}
    [AddCommGroup X0] [Module ℂ X0] [FiniteDimensional ℂ X0]
    [AddCommGroup X1] [Module ℂ X1] [FiniteDimensional ℂ X1]
    [AddCommGroup Y0] [Module ℂ Y0] [FiniteDimensional ℂ Y0]
    [AddCommGroup Y1] [Module ℂ Y1] [FiniteDimensional ℂ Y1]
    (e0 : X0 ≃ₗ[ℂ] Y0) (e1 : X1 ≃ₗ[ℂ] Y1) :
    (cohomologyExteriorTransport e0 e1).symm =
      cohomologyExteriorTransport e0.symm e1.symm := by
  simp only [cohomologyExteriorTransport, TensorProduct.congr_symm,
    LinearEquiv.dualMap_symm, verticalHeadTopTransport_symm,
    LinearEquiv.symm_symm]

set_option maxHeartbeats 1000000 in
/-- The requested SAME native-to-fixed tensor/unit map is exactly inverse
to the original Haar determinant arrow, including inverse-dual H1. -/
theorem verticalHeadHaarPointLambda_inverse_unit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalVerticalHaarPointLambda C hregular hdim p v hx N hN σ).symm =
      determinantEquiv φσ (verticalNativePositiveComplexIso C hregular hdim p hp N hN σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let U := verticalNativePositiveComplexIso C hregular hdim p hp N hN σ
  have hu : (Scheme.Modules.pullback (complexFibreι C σ)).map u = U.inv := by
    apply (cancel_mono U.hom).1
    exact (verticalNativePositiveComplexIso_row C hregular hdim p hp N hN σ).trans
      U.inv_hom_id.symm
  have he (q : Fin 2) :
      originalVerticalHaarPointMap C hregular hdim p v hx N hN σ q =
        (cohomologyEquiv φσ U q).symm := by
    apply LinearEquiv.toLinearMap_injective
    rw [verticalHeadHaarPointMap_eq C hregular hdim p hp N hN σ q, hu]
    rfl
  dsimp only [originalVerticalHaarPointLambda]
  rw [he 0, he 1, verticalHeadCohomologyTransport_symm,
    LinearEquiv.symm_symm, LinearEquiv.symm_symm]
  exact cohomologyExteriorTransport_eq_determinantEquiv φσ U

end NativeComparison

section FixedTail
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (headLines% actualRRPrime) C
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (d : Prime →₀ ℤ) (ps : List Prime)

/-- Reuse the existing packet of the exact literal suffix, without supplying
any norm on a nonzero divisor or changing its signed presentation. -/
private abbrev verticalHeadTailPacket (w : InfinitePlace K) :=
  (headFiniteNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth
    (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w) d ps
local notation "Tail" => (headLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "hTail" => (headLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
private abbrev verticalHeadTailNorm (w : InfinitePlace K) :=
  (verticalHeadTailPacket C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps w).val
local notation "νTail" =>
  verticalHeadTailNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps

variable (p : Prime) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "v" => (headLines% actualRRVerticalPlace) C p hp
local notation "hx" => (headLines% actualRRVerticalPlace_image) C p hp
local notation "NativeHead" => originalRegularModel_verticalPositiveTwist
  C hregular hdim p v hx Tail hTail
local notation "hNativeHead" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx Tail hTail

/-- Exact whole-integer vertical head clause of the existing fixed list.
There is no permutation of support.toList and no arbitrary-prime successor. -/
theorem actualRRFixedVerticalHeadNorm_readback (w : InfinitePlace K) (t) :
    ((headFiniteNorm% actualRRFiniteSignedNormList) C w.embedding hSmooth
      (P w) (A w) (hConnected w) hregular hdim (ν0 w) (hν0Hom w) (hν0Pos w)
      d (p :: ps)).val t =
      νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
        ((headUnit% actualRRFiniteSheafList_vertical_consPullbackIso)
          C hregular hdim w.embedding d p hp ps) t) := by
  simp only [(headFiniteNorm% actualRRFiniteSignedNormList.eq_1), dif_neg hp,
    (headFiniteNorm% actualRRPullNorm.eq_1)]

/-- The native presentation of the exact positive unit head. The map is the
specific native→fixed→tensor→positive-unit→left-unit map, never a supplied U. -/
def actualRRVerticalNativeHeadNorm (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding NativeHead) → ℝ :=
  fun t => νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (verticalNativePositiveComplexIso C hregular hdim p hp Tail hTail w.embedding) t)

theorem actualRRVerticalNativeHeadNorm_eq_transported :
    actualRRVerticalNativeHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp =
      originalVerticalHaarTransportedNorm C hregular hdim p v hx Tail hTail νTail := by
  funext w t
  change νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      (verticalNativePositiveComplexIso C hregular hdim p hp Tail hTail w.embedding) t) = _
  rw [← verticalHeadHaarPointLambda_inverse_unit C hregular hdim p hp Tail hTail w.embedding]
  rfl

/-- Exact original Haar increment at the native positive head of the fixed
signed suffix. Both finite Q degrees, both torsion terms and the base-Haar
normalization are retained. The degree is the independent zero-scheme degree. -/
theorem actualRRVerticalNativeHeadHaarChi_increment :
    (headDensity% originalPointNormHaarChi) C NativeHead hNativeHead
        (actualRRVerticalNativeHeadNorm C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos d ps p hp) -
      (headDensity% originalPointNormHaarChi) C Tail hTail νTail =
      (((headDegree% actualRRNativeLineDegree) C p hp
          ((Scheme.Modules.pullback (originalVerticalComponentImmersion C p v hx)).obj NativeHead)
          (pullback_locallyRankOne (originalVerticalComponentImmersion C p v hx)
            NativeHead hNativeHead) : ℝ) +
        (originalVerticalComponent_anyLine_eulerDimension C p v hx
          (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
          (originalUnit_locallyRankOne _) : ℝ)) *
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  rw [actualRRVerticalNativeHeadNorm_eq_transported]
  have hchi := originalVerticalHaarChi_transported C hregular hdim p v hx Tail hTail
    νTail
    (fun w => (verticalHeadTailPacket C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos d ps w).property.1)
    (fun w => (verticalHeadTailPacket C hregular hdim hSmooth P A hConnected
      ν0 hν0Hom hν0Pos d ps w).property.2)
  let i := originalVerticalComponentImmersion C p v hx
  let L := (Scheme.Modules.pullback i).obj NativeHead
  let hL := pullback_locallyRankOne i NativeHead hNativeHead
  let piV := originalVerticalComponentToResidueField C p v hx
  have hcard (q : ℕ) :
      Nat.card ((headIndex% verticalQ) C hregular hdim p v hx Tail hTail q) =
        Nat.card (HR (baseHom piV) L q) := by
    letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C p v hx
    exact Nat.card_congr
      (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
        i L q C.f).toEquiv
  rw [hcard 0, hcard 1] at hchi
  have hlog := originalVerticalComponent_anyLine_logEuler_absNorm C p v hx L hL
  have hdegree := (headDegree% actualRRNativeLineDegree_euler) C p hp L hL
  have hdegreeReal :
      (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) =
        ((headDegree% actualRRNativeLineDegree) C p hp L hL : ℝ) +
          (originalVerticalComponent_anyLine_eulerDimension C p v hx
            (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
            (originalUnit_locallyRankOne _) : ℝ) := by
    exact_mod_cast (sub_eq_iff_eq_add.mp hdegree)
  have hlog' : Real.log (Nat.card (HR (baseHom piV) L 0) : ℝ) -
      Real.log (Nat.card (HR (baseHom piV) L 1) : ℝ) =
      (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    simpa only [originalVerticalComponent_anyLine_eulerDimension,
      Int.cast_sub, Int.cast_natCast] using hlog
  exact hchi.trans (hlog'.trans (congrArg
    (fun x : ℝ => x * Real.log (Ideal.absNorm v.asIdeal : ℝ)) hdegreeReal))

end FixedTail
end ArithCoh.Faltings.RiemannRochConstruction
