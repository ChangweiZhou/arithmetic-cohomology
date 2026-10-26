import RequestProject.Archimedean.ComplexLineCohomologyFinite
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

/-! SOURCE ONLY / UNCOMPILED. The shared arithmetic-sheaf-isomorphism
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
/-- The accepted chain specialized to the literal two original coefficient
components, not an expanded functor-composition presentation of them. -/
private theorem actualIsoDirectRaw_naturality (q : ℕ)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) q) :
    H'map ((SheafOfModules.toSheaf _).map
      (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
        (directComplexLine C σ M) ≪≫ complexLineDirectBaseChangeIso C σ M).hom)) q ⊤
      (closedImmersion_sheafH_equiv (complexFibreDirectIso C σ).hom
        ((directComplexLine C σ M).restrict (complexFibreDirectIso C σ).hom) q
        (H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.restrictAdjunction (complexFibreDirectIso C σ).hom).unit.app
            (directComplexLine C σ M))) q ⊤
          (H'map ((SheafOfModules.toSheaf _).map
            ((Scheme.Modules.pullback (RelativeRectangle.first C.f
              (complexArithmeticBaseMap K σ))).map u)) q ⊤ x))) =
    H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (complexFibreι C σ)).map u)) q ⊤
      (H'map ((SheafOfModules.toSheaf _).map
        (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
          (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom)) q ⊤
        (closedImmersion_sheafH_equiv (complexFibreDirectIso C σ).hom
          ((directComplexLine C σ L).restrict (complexFibreDirectIso C σ).hom) q
          (H'map ((SheafOfModules.toSheaf _).map
            ((Scheme.Modules.restrictAdjunction (complexFibreDirectIso C σ).hom).unit.app
              (directComplexLine C σ L))) q ⊤ x))) := by
  let i := (complexFibreDirectIso C σ).hom
  let F := Scheme.Modules.pullback (pullback.fst C.f (complexArithmeticBaseMap K σ))
  let G := Scheme.Modules.pullback (complexFibreι C σ)
  let a := ((Scheme.Modules.restrictFunctorIsoPullback i).app
    (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom
  let b := ((Scheme.Modules.restrictFunctorIsoPullback i).app
    (directComplexLine C σ M) ≪≫ complexLineDirectBaseChangeIso C σ M).hom
  have hab := isoCoefficientSquare% C σ u
  letI : Abelian ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    CategoryTheory.sheafIsAbelian
      (J := _root_.Opens.grothendieckTopology (complexFibre C σ)) (D := AddCommGrpCat.{0})
  letI : Abelian ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    CategoryTheory.sheafIsAbelian
      (J := _root_.Opens.grothendieckTopology (directComplexFibre C σ)) (D := AddCommGrpCat.{0})
  let hX : HasExt.{0} ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    abelianSheaf_hasExt (complexFibre C σ).toTopCat
  let hY : HasExt.{0} ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    abelianSheaf_hasExt (directComplexFibre C σ).toTopCat
  have hc := isoChain% i hX hY (F.map u) a b (G.map u) hab q x
  simpa only [closedImmersion_sheafH_equiv] using hc

/-- The original direct-to-original cohomology maps commute with the original
line morphism. This is just the three accepted exact value/chain equations. -/
theorem actualIsoDirectH_naturality (q : ℕ)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) q) :
    directToOriginalComplexH C σ M q
      (H'map ((SheafOfModules.toSheaf _).map
        ((Scheme.Modules.pullback (RelativeRectangle.first C.f
          (complexArithmeticBaseMap K σ))).map u)) q ⊤ x) =
      H'map ((SheafOfModules.toSheaf _).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map u)) q ⊤
        (directToOriginalComplexH C σ L q x) := by
  have hl := isoSingleApply% C σ M q
    (H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map u)) q ⊤ x)
  have hr := congrArg (fun y => H'map ((SheafOfModules.toSheaf _).map
    ((Scheme.Modules.pullback (complexFibreι C σ)).map u)) q ⊤ y)
      (isoSingleApply% C σ L q x)
  exact hl.trans ((actualIsoDirectRaw_naturality C N M u σ q x).trans hr.symm)

private theorem actualIsoEmbeddingH0_naturality :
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
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = F.map (eA.inv ≫ c) ≫ bN.hom ≫ rN.hom := by rw [hci]
      _ = F.map eA.inv ≫ (F.map c ≫ bN.hom) ≫ rN.hom := by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = F.map eA.inv ≫ (bA.hom ≫ d) ≫ rN.hom := by rw [hb]
      _ = (F.map eA.inv ≫ bA.hom ≫ rA.hom) ≫ r := by
        simp only [Category.assoc]
        rw [hr]
  exact congrArg (fun v => v x) hh

/-- The fixed original scalar iso on pure tensors, followed by the preceding
literal embedding square; no scalar representative is changed. -/
private theorem actualIsoComplexH0_naturality_tmul (z : ℂ)
    (x : HR (baseHom C.f) A 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticComplexH0 C σ M hM
      (z ⊗ₜ[𝓞 K] (fA 0) x) =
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
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = F.map (eA.inv ≫ c) ≫ bN.hom ≫ rN.hom := by rw [hci]
      _ = F.map eA.inv ≫ (F.map c ≫ bN.hom) ≫ rN.hom := by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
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
      (z ⊗ₜ[𝓞 K] (fA 1) x) =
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

local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ N)
    (pullback_locallyRankOne (complexFibreι C σ) N hN) q
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ M) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ M)
    (pullback_locallyRankOne (complexFibreι C σ) M hM) q

/-- The actual double scalar extension used by the Haar frame, not a newly
chosen base-change comparison. -/
private theorem actualIsoScalarExtension_naturality (q : Fin 2) :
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
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 0) x))
      (actualIsoPointH0_naturality C N M hN hM u σ)
  · change arithmeticPointH1 C σ M hM
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) M 1) (((fA 1).baseChange K).baseChange ℂ x)) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 1
        (arithmeticPointH1 C σ N hN
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) N 1) x))
    rw [LinearMap.baseChange_baseChange]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 1) x))
      (actualIsoPointH1_naturality C N M hN hM u σ)

end ArrowNaturality

section ArithmeticIso
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
  (e : N ≅ M)

/-- The actual original HR map and its actual inverse. -/
def actualIsoHR (q : ℕ) :
    HR (baseHom C.f) N q ≃ₗ[𝓞 K] HR (baseHom C.f) M q := by
  refine LinearEquiv.ofLinear (cohomologyLinearMap (baseHom C.f) e.hom q)
    (cohomologyLinearMap (baseHom C.f) e.inv q) ?_ ?_
  · ext x
    change H'map ((moduleSheafToAb C.X).map e.hom) q ⊤
      (H'map ((moduleSheafToAb C.X).map e.inv) q ⊤ x) = x
    rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id, H'map_id]
  · ext x
    change H'map ((moduleSheafToAb C.X).map e.inv) q ⊤
      (H'map ((moduleSheafToAb C.X).map e.hom) q ⊤ x) = x
    rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id, H'map_id]

private def actualIsoGeneric (q : ℕ) :=
  LinearEquiv.baseChange (𝓞 K) K _ _ (actualIsoHR C N M e q)
include e in
private theorem actualIsoRank (q : ℕ) :
    originalHRRank C N q = originalHRRank C M q :=
  (actualIsoGeneric C N M e q).finrank_eq
private def actualIsoLowerBasis (q : ℕ) :=
  ((isoCoordinates% originalHRBasis) C N hN q).reindex
    (finCongr (actualIsoRank C N M e q))
private def actualIsoMatrix (q : ℕ) :=
  LinearMap.toMatrix (actualIsoLowerBasis C N M hN e q)
    ((isoCoordinates% originalHRBasis) C M hM q)
    (actualIsoGeneric C N M e q).toLinearMap
private theorem actualIsoMatrix_det_ne_zero (q : ℕ) :
    (actualIsoMatrix C N M hN hM e q).det ≠ 0 :=
  ((actualIsoGeneric C N M e q).isUnit_det
    (actualIsoLowerBasis C N M hN e q)
    ((isoCoordinates% originalHRBasis) C M hM q)).ne_zero
private def actualIsoRectangularMatrix (q : ℕ) :=
  LinearMap.toMatrix ((isoCoordinates% originalHRBasis) C N hN q)
    ((isoCoordinates% originalHRBasis) C M hM q)
    (actualIsoGeneric C N M e q).toLinearMap
private def actualIsoMixedMap (q : ℕ) :
    originalHRMixedSpace C N q →ₗ[ℝ] originalHRMixedSpace C M q :=
  (Matrix.toLin' ((actualIsoRectangularMatrix C N M hN hM e q).map
    (mixedEmbedding K))).restrictScalars ℝ

private theorem actualIsoMixedMap_integral (q : ℕ)
    (a : HR (baseHom C.f) N q) :
    actualIsoMixedMap C N M hN hM e q
      ((isoCoordinates% originalHRMixedMap) C N hN q a) =
        (isoCoordinates% originalHRMixedMap) C M hM q (actualIsoHR C N M e q a) := by
  let bN := (isoCoordinates% originalHRBasis) C N hN q
  let bM := (isoCoordinates% originalHRBasis) C M hM q
  let fK := (actualIsoGeneric C N M e q).toLinearMap
  let A := actualIsoRectangularMatrix C N M hN hM e q
  funext i
  change (A.map (mixedEmbedding K) *ᵥ
    (fun k => mixedEmbedding K (bN.repr ((1 : K) ⊗ₜ[𝓞 K] a) k))) i = _
  calc
    _ = mixedEmbedding K ((A *ᵥ
        (fun k => bN.repr ((1 : K) ⊗ₜ[𝓞 K] a) k)) i) := by
      simpa only [Function.comp_def] using
        (RingHom.map_mulVec (mixedEmbedding K) A
          (fun k => bN.repr ((1 : K) ⊗ₜ[𝓞 K] a) k) i).symm
    _ = mixedEmbedding K (bM.repr (fK ((1 : K) ⊗ₜ[𝓞 K] a)) i) :=
      congrArg (fun z : Fin (originalHRRank C M q) → K => mixedEmbedding K (z i))
        (LinearMap.toMatrix_mulVec_repr bN bM fK ((1 : K) ⊗ₜ[𝓞 K] a))
    _ = _ := rfl

private theorem actualIsoReal_det_ne_zero (q : ℕ) :
    LinearMap.det (originalHRMixedCoordinateMap C M q
      (actualIsoMatrix C N M hN hM e q)) ≠ 0 := by
  have hp : 0 < ∏ w : InfinitePlace K,
      (w (actualIsoMatrix C N M hN hM e q).det) ^ w.mult := by
    apply Finset.prod_pos
    intro w _
    exact pow_pos (InfinitePlace.pos_iff.mpr
      (actualIsoMatrix_det_ne_zero C N M hN hM e q)) _
  rw [← originalHRMixedCoordinateMap_det C M q] at hp
  exact abs_pos.mp hp
private def actualIsoIndexEquiv (q : ℕ) :
    originalHRMixedSpace C N q ≃L[ℝ] originalHRMixedSpace C M q :=
  ContinuousLinearEquiv.piCongrLeft ℝ
    (fun _ : Fin (originalHRRank C M q) => mixedEmbedding.mixedSpace K)
    (finCongr (actualIsoRank C N M e q))
private def actualIsoMatrixEquiv (q : ℕ) :
    originalHRMixedSpace C M q ≃L[ℝ] originalHRMixedSpace C M q :=
  ((originalHRMixedCoordinateMap C M q (actualIsoMatrix C N M hN hM e q)).equivOfDetNeZero
    (actualIsoReal_det_ne_zero C N M hN hM e q)).toContinuousLinearEquiv
private def actualIsoMixedEquiv (q : ℕ) :
    originalHRMixedSpace C N q ≃L[ℝ] originalHRMixedSpace C M q :=
  (actualIsoIndexEquiv C N M e q).trans (actualIsoMatrixEquiv C N M hN hM e q)
private theorem actualIsoMixedEquiv_eq (q : ℕ) :
    (actualIsoMixedEquiv C N M hN hM e q).toLinearMap =
      actualIsoMixedMap C N M hN hM e q := by
  let r := finCongr (actualIsoRank C N M e q)
  apply LinearMap.ext
  intro z
  funext i
  change (∑ j : Fin (originalHRRank C M q),
      mixedEmbedding K ((actualIsoMatrix C N M hN hM e q) i j) * z (r.symm j)) =
    ∑ j : Fin (originalHRRank C N q),
      mixedEmbedding K ((actualIsoRectangularMatrix C N M hN hM e q) i j) * z j
  apply Fintype.sum_equiv r.symm
  intro j
  congr 2
  simp only [actualIsoMatrix, actualIsoLowerBasis, actualIsoRectangularMatrix,
    LinearMap.toMatrix_apply, Basis.reindex_apply, r]

private instance actualIsoBorel (L : C.X.Modules) (q : ℕ) :
    BorelSpace (originalHRMixedSpace C L q) := by
  exact @Pi.borelSpace (Fin (originalHRRank C L q))
    (fun _ => mixedEmbedding.mixedSpace K) inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
private instance actualIsoPlainHaar (L : C.X.Modules) (q : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (originalHRMixedSpace C L q)) :=
  (isoReadback% originalChiPlainHaar) C L q
private instance actualIsoLatticeDiscrete (L : C.X.Modules) (hL : LocallyRankOne L) (q : ℕ) :
    DiscreteTopology ((isoCoordinates% originalHRMixedLattice) C L hL q) :=
  (isoDensity% originalHRMixedLattice_isDiscrete) C L hL q
private instance actualIsoLatticeFull (L : C.X.Modules) (hL : LocallyRankOne L) (q : ℕ) :
    IsZLattice ℝ ((isoCoordinates% originalHRMixedLattice) C L hL q) :=
  (isoDensity% originalHRMixedLattice_isZLattice) C L hL q
private abbrev actualIsoJ (q : ℕ) :=
  |LinearMap.det (originalHRMixedCoordinateMap C M q (actualIsoMatrix C N M hN hM e q))|
private theorem actualIsoJ_pos (q : ℕ) : 0 < actualIsoJ C N M hN hM e q :=
  abs_pos.mpr (actualIsoReal_det_ne_zero C N M hN hM e q)

private theorem actualIso_measurePreserving (q : ℕ) :
    MeasurePreserving (actualIsoMixedEquiv C N M hN hM e q)
      (ENNReal.ofReal (actualIsoJ C N M hN hM e q) • volume) volume := by
  let f := originalHRMixedCoordinateMap C M q (actualIsoMatrix C N M hN hM e q)
  have hf : LinearMap.det f ≠ 0 := actualIsoReal_det_ne_zero C N M hN hM e q
  have hm : MeasurePreserving (actualIsoMatrixEquiv C N M hN hM e q)
      (ENNReal.ofReal |LinearMap.det f| • volume) volume := by
    refine ⟨(actualIsoMatrixEquiv C N M hN hM e q).continuous.measurable, ?_⟩
    change Measure.map f (ENNReal.ofReal |LinearMap.det f| • volume) = volume
    rw [Measure.map_smul, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf,
      smul_smul, abs_inv, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ (abs_ne_zero.mpr hf), ENNReal.ofReal_one, one_smul]
  have hi : MeasurePreserving (actualIsoIndexEquiv C N M e q) :=
    volume_measurePreserving_piCongrLeft
      (fun _ : Fin (originalHRRank C M q) => mixedEmbedding.mixedSpace K)
      (finCongr (actualIsoRank C N M e q))
  have hi' : MeasurePreserving (actualIsoIndexEquiv C N M e q)
      (ENNReal.ofReal |LinearMap.det f| • volume)
      (ENNReal.ofReal |LinearMap.det f| • volume) := by
    refine ⟨hi.measurable, ?_⟩
    rw [Measure.map_smul, hi.map_eq]
  exact hm.comp hi'

/-- Unlike a vertical inclusion, an arithmetic sheaf isomorphism maps the
ENTIRE original integral lattice onto the target lattice. -/
private theorem actualIsoLattice_comap (q : ℕ) :
    ZLattice.comap ℝ ((isoCoordinates% originalHRMixedLattice) C M hM q)
      (actualIsoMixedEquiv C N M hN hM e q).toLinearMap =
      (isoCoordinates% originalHRMixedLattice) C N hN q := by
  let E := actualIsoMixedEquiv C N M hN hM e q
  let a := actualIsoHR C N M e q
  let jN := (isoCoordinates% originalHRMixedMap) C N hN q
  let jM := (isoCoordinates% originalHRMixedMap) C M hM q
  have he (x : HR (baseHom C.f) N q) : E (jN x) = jM (a x) := by
    change E.toLinearMap (jN x) = _
    rw [actualIsoMixedEquiv_eq]
    exact actualIsoMixedMap_integral C N M hN hM e q x
  ext z
  change E z ∈ LinearMap.range jM ↔ z ∈ LinearMap.range jN
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨a.symm x, E.injective ?_⟩
    rw [he, a.apply_symm_apply]
    exact hx
  · rintro ⟨x, rfl⟩
    exact ⟨a x, (he x).symm⟩

private theorem actualIsoPlainVolume (q : ℕ) :
    (isoReadback% originalChiPlainVolume) C M hM q =
      actualIsoJ C N M hN hM e q *
        (isoReadback% originalChiPlainVolume) C N hN q := by
  letI : Measure.IsAddHaarMeasure
      (ENNReal.ofReal (actualIsoJ C N M hN hM e q) •
        (volume : Measure (originalHRMixedSpace C N q))) :=
    Measure.IsAddHaarMeasure.smul volume
      (ENNReal.ofReal_ne_zero_iff.mpr (actualIsoJ_pos C N M hN hM e q))
      ENNReal.ofReal_ne_top
  have hc := ZLattice.covolume_comap
    ((isoCoordinates% originalHRMixedLattice) C M hM q) volume
    (ENNReal.ofReal (actualIsoJ C N M hN hM e q) • volume)
    (actualIso_measurePreserving C N M hN hM e q)
  rw [actualIsoLattice_comap] at hc
  rw [ActualRR.actualHaarCovolume_smul _ _ _ (actualIsoJ_pos C N M hN hM e q)] at hc
  exact hc.symm

/-- The same actual integral cohomology isomorphism on torsion, with no
finiteness assumption or cardinality equation supplied. -/
private def actualIsoTorsion (q : ℕ) :
    Submodule.torsion (𝓞 K) (HR (baseHom C.f) N q) ≃ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (HR (baseHom C.f) M q) := by
  let a := actualIsoHR C N M e q
  have h1 : ∀ x : HR (baseHom C.f) N q, x ∈ Submodule.torsion (𝓞 K) (HR (baseHom C.f) N q) →
      a x ∈ Submodule.torsion (𝓞 K) (HR (baseHom C.f) M q) := fun x hx => by
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp hx
    refine (Submodule.mem_torsion_iff _).mpr ⟨r, ?_⟩
    rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hr, map_zero]
  have h2 : ∀ y : HR (baseHom C.f) M q, y ∈ Submodule.torsion (𝓞 K) (HR (baseHom C.f) M q) →
      a.symm y ∈ Submodule.torsion (𝓞 K) (HR (baseHom C.f) N q) := fun y hy => by
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp hy
    refine (Submodule.mem_torsion_iff _).mpr ⟨r, ?_⟩
    rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, hr, map_zero]
  exact
    { toFun := fun x => ⟨a x.val, h1 x.val x.property⟩
      invFun := fun y => ⟨a.symm y.val, h2 y.val y.property⟩
      left_inv := fun x => Subtype.ext (a.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (a.apply_symm_apply y.val)
      map_add' := fun x y => Subtype.ext (a.map_add x.val y.val)
      map_smul' := fun r x => Subtype.ext (a.map_smul r x.val) }
include e in
private theorem actualIsoTorsionOrder (q : ℕ) :
    (isoReadback% originalChiTorsionOrder) C M q =
      (isoReadback% originalChiTorsionOrder) C N q := by
  exact_mod_cast (Nat.card_congr (actualIsoTorsion C N M e q).toEquiv).symm

private theorem actualIsoReferenceChi :
    (isoDensity% originalReferenceHaarChi) C M hM -
      (isoDensity% originalReferenceHaarChi) C N hN =
      -Real.log (actualIsoJ C N M hN hM e 0) +
        Real.log (actualIsoJ C N M hN hM e 1) := by
  rw [(isoReadback% originalReferenceHaarChi_unscaled) C M hM,
    (isoReadback% originalReferenceHaarChi_unscaled) C N hN,
    actualIsoPlainVolume C N M hN hM e 0, actualIsoPlainVolume C N M hN hM e 1,
    actualIsoTorsionOrder C N M e 0, actualIsoTorsionOrder C N M e 1,
    ← actualIsoRank C N M e 0, ← actualIsoRank C N M e 1,
    Real.log_mul (actualIsoJ_pos C N M hN hM e 0).ne'
      ((isoReadback% originalChiPlainVolume_ne_zero) C N hN 0),
    Real.log_mul (actualIsoJ_pos C N M hN hM e 1).ne'
      ((isoReadback% originalChiPlainVolume_ne_zero) C N hN 1)]
  ring

private theorem actualIsoJ_weightedLog (q : ℕ) :
    Real.log (actualIsoJ C N M hN hM e q) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log ‖w.embedding (actualIsoMatrix C N M hN hM e q).det‖ := by
  change Real.log |LinearMap.det (originalHRMixedCoordinateMap C M q
    (actualIsoMatrix C N M hN hM e q))| = _
  rw [originalHRMixedCoordinateMap_det]
  simp only [← InfinitePlace.norm_embedding_eq]
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro w _
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).2
      (actualIsoMatrix_det_ne_zero C N M hN hM e q)))

section PointFrame
variable (σ : K →+* ℂ)
local instance : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ N)
    (pullback_locallyRankOne (complexFibreι C σ) N hN) q
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ M) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ M)
    (pullback_locallyRankOne (complexFibreι C σ) M hM) q
local notation "g" q:arg => actualIsoGeneric C N M e q
local notation "bA" q:arg => actualIsoLowerBasis C N M hN e q
local notation "bB" q:arg => (isoCoordinates% originalHRBasis) C M hM q
local notation "D" q:arg => actualIsoMatrix C N M hN hM e q
local notation "eA" q:arg => originalHaarPointScalarExtension C N hN σ q
local notation "eB" q:arg => originalHaarPointScalarExtension C M hM σ q
local notation "pA" q:arg => (isoDensity% originalHRPointTopBasis) C N hN σ q
local notation "pB" q:arg => (isoDensity% originalHRPointTopBasis) C M hM σ q
local notation "F" q:arg => cohomologyEquiv (baseHom (complexFibreMap C σ))
  ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso e) q

private theorem actualIsoPointMap_generic (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x, (F q) ((eA q) x) = (eB q) ((LinearEquiv.baseChange K ℂ _ _ (g q)) x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  exact (actualIsoScalarExtension_naturality C N M hN hM e.hom σ q x).symm

private theorem actualIsoPointMatrix_coordinate (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (((bB q).baseChange ℂ).map (eB q)).det
      (fun i => (eB q) ((1 : ℂ) ⊗ₜ[K] (g q) ((bA q) i))) = σ (D q).det := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hbase := imageDensity_det_baseChange_map (bB q) (eB q)
    (fun i => (g q) ((bA q) i))
  have hk : (bB q).det (fun i => (g q) ((bA q) i)) = (D q).det := by
    rw [Basis.det_apply]
    apply congrArg Matrix.det
    ext i j
    rw [Basis.toMatrix_apply, actualIsoMatrix, LinearMap.toMatrix_apply]
    try rfl
  exact hbase.trans (congrArg (algebraMap K ℂ) hk)

private theorem actualIsoPointMatrix_top (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topExteriorTransport (F q) (topDetVector (((bA q).baseChange ℂ).map (eA q))) =
      σ (D q).det • topDetVector (((bB q).baseChange ℂ).map (eB q)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [topExteriorTransport_topDetVector,
    (isoFrameChange%) _ (((bB q).baseChange ℂ).map (eB q))]
  congr 1
  have hb : ⇑((((bA q).baseChange ℂ).map (eA q)).map (F q)) =
      (fun i => (eB q) ((1 : ℂ) ⊗ₜ[K] (g q) ((bA q) i))) := by
    funext i
    simp only [Basis.map_apply, Basis.baseChange_apply]
    exact actualIsoPointMap_generic C N M hN hM e σ q ((1 : ℂ) ⊗ₜ[K] (bA q) i)
  exact (congrArg (((bB q).baseChange ℂ).map (eB q)).det hb).trans
    (actualIsoPointMatrix_coordinate C N M hN hM e σ q)

/-- The lower Jacobian basis differs from the original chi basis only by its
proved length equality, which is already sign-free on top exterior powers. -/
theorem actualIsoPoint_sourceTop (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topDetVector (((bA q).baseChange ℂ).map (eA q)) = detVector (pA q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b := (isoCoordinates% originalHRBasis) C N hN q
  let hr := actualIsoRank C N M e q
  have hb : ((bA q).baseChange ℂ).map (eA q) =
      ((b.baseChange ℂ).map (eA q)).reindex (finCongr hr) := by
    apply DFunLike.ext
    intro i
    simp only [Basis.map_apply, Basis.baseChange_apply, Basis.reindex_apply]
    apply congrArg (eA q)
    apply congrArg (fun z : K ⊗[𝓞 K] HR (baseHom C.f) N q => (1 : ℂ) ⊗ₜ[K] z)
    unfold actualIsoLowerBasis
    exact Basis.reindex_apply _ _ _
  rw [hb, topDetVector_reindex_finCongr]
  rw [originalHaarPointTopBasis_eq, imageDensityBaseChangedBasis_topDetVector]

/-- The exact scalar on the original chi degree-q exterior generator. -/
theorem actualIsoPoint_top (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topExteriorTransport (F q) (detVector (pA q)) =
      σ (D q).det • detVector (pB q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← actualIsoPoint_sourceTop C N M hN e σ q,
    actualIsoPointMatrix_top]
  rw [originalHaarPointTopBasis_eq, imageDensityBaseChangedBasis_topDetVector]

/-- The literal inverse-dual H1 coordinate supplies the denominator. -/
theorem actualIsoPoint_dual :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (topExteriorTransport (F 1)).symm.dualMap (detCoordinate (pA 1)).toLinearMap =
      (σ (D 1).det)⁻¹ • (detCoordinate (pB 1)).toLinearMap := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let T := topExteriorTransport (F 1)
  have hz : σ (D 1).det ≠ 0 := (map_ne_zero σ).2
    (actualIsoMatrix_det_ne_zero C N M hN hM e 1)
  have hs : T.symm (detVector (pB 1)) = (σ (D 1).det)⁻¹ • detVector (pA 1) := by
    have ht : T (detVector (pA 1)) = σ (D 1).det • detVector (pB 1) :=
      actualIsoPoint_top C N M hN hM e σ 1
    apply T.injective
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul,
      ht, smul_smul, inv_mul_cancel₀ hz, one_smul]
  apply detExterior_linearMap_ext (pB 1)
  change detCoordinate (pA 1) (T.symm (detVector (pB 1))) =
    (σ (D 1).det)⁻¹ * detCoordinate (pB 1) (detVector (pB 1))
  rw [hs, LinearEquiv.map_smul, detCoordinate_detVector, detCoordinate_detVector]
  rfl

local macro "closeActualIsoTensorDegreeTransport" : tactic => do
  let owner := Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsOriginalImageGeneratorCongruence `originalImageProofOwnerHEq)
  `(tactic| run_tac Lean.Elab.Tactic.withMainContext do
    let he ← Lean.Meta.getFVarFromUserName `he
    let heType ← Lean.instantiateMVars (← Lean.Meta.whnf (← Lean.Meta.inferType he))
    let heArgs := heType.getAppArgs
    unless heArgs.size == 3 do throwError "Expected exact tensor equality"
    let rhs := heArgs[2]!
    let rhsArgs := rhs.getAppArgs
    unless rhs.getAppFn.isConstOf ``HSMul.hSMul && rhsArgs.size ≥ 2 do
      throwError "Expected the existing scalar tensor RHS"
    let scalarIndex := rhsArgs.size - 2
    let hs ← Lean.Meta.getFVarFromUserName `scalarEquality
    let scalarCongruence ← Lean.Meta.withLocalDeclD `c
        (← Lean.Meta.inferType rhsArgs[scalarIndex]!) fun c => do
      let f ← Lean.Meta.mkLambdaFVars #[c]
        (Lean.mkAppN rhs.getAppFn (rhsArgs.set! scalarIndex c))
      Lean.Meta.mkCongrArg f hs
    let he ← Lean.Meta.mkEqTrans he scalarCongruence
    let ht ← Lean.instantiateMVars (← Lean.Meta.whnf (← Lean.Meta.inferType he))
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.instantiateMVars (← Lean.Meta.whnf (← goal.getType))
    let mut memo : Std.HashMap (Lean.Expr × Lean.Expr) Lean.Expr := {}
    for name in [`degreeZero, `degreeOne, `complexSemiring] do
      let hd ← Lean.Meta.getFVarFromUserName name
      let dt ← Lean.instantiateMVars (← Lean.Meta.whnf (← Lean.Meta.inferType hd))
      let da := dt.getAppArgs
      unless da.size == 3 do throwError "Expected exact literal data equality"
      let forward ← Lean.Meta.mkHEqOfEq hd
      let backward ← Lean.Meta.mkHEqOfEq (← Lean.Meta.mkEqSymm hd)
      memo := memo.insert (da[1]!, da[2]!) forward
      memo := memo.insert (da[2]!, da[1]!) backward
    let ha := ht.getAppArgs
    let ga := target.getAppArgs
    unless ha.size == 3 && ga.size == 3 do
      throwError "Expected exact tensor equality propositions"
    let aliases := #[``ArithCoh.Archimedean.ComplexPointInsertion.CohomologyLine,
      ``ArithCoh.Archimedean.ComplexPointInsertion.pointLambda,
      ``ArithCoh.Archimedean.ComplexPointInsertion.TopExterior,
      ``ArithCoh.FiniteHermitian.DetLine,
      ``ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology.cohomologyLine,
      ``ArithCoh.Curves.HR, ``ArithCoh.Archimedean.ComplexPointInsertion.pointH]
    let hc ← Lean.Meta.deltaExpand ha[0]! aliases.contains
    let gc ← Lean.Meta.deltaExpand ga[0]! aliases.contains
    let ht' ← Lean.instantiateMVars (← Lean.Meta.deltaExpand
      (Lean.mkAppN ht.getAppFn #[hc, ha[1]!.headBeta, ha[2]!.headBeta]) aliases.contains)
    let gt' ← Lean.instantiateMVars (← Lean.Meta.deltaExpand
      (Lean.mkAppN target.getAppFn #[gc, ga[1]!, ga[2]!]) aliases.contains)
    let hh ← ($owner:ident ht' gt').run' memo
    let hh ← Lean.Meta.mkEqOfHEq hh (check := false)
    goal.assign <| Lean.mkApp4 (Lean.mkConst ``Eq.mp [Lean.Level.zero])
      ht target hh he)
local macro "unfoldActualIsoPointVolume" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    `ArithCoh.Faltings.RiemannRochConstruction.originalPointVolumeElement)
  `(tactic| delta $n)

/-- Evaluation on the original χ volume vector of the literal pulled-back
arithmetic sheaf isomorphism, including inverse-dual H1. -/
private theorem actualIsoPointLambda_volume :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    determinantEquiv (baseHom (complexFibreMap C σ))
      ((Scheme.Modules.pullback (complexFibreι C σ)).mapIso e)
      ((isoDensity% originalPointVolumeElement) C N hN σ) =
      σ ((D 0).det / (D 1).det) •
        (isoDensity% originalPointVolumeElement) C M hM σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have htop := actualIsoPoint_top C N M hN hM e σ 0
  have hdual := actualIsoPoint_dual C N M hN hM e σ
  rw [← cohomologyExteriorTransport_eq_determinantEquiv]
  unfoldActualIsoPointVolume
  dsimp only [detLineVector]
  rw [cohomologyExteriorTransport_tmul]
  simp only [Fin.val_zero, Fin.val_one] at htop hdual ⊢
  have degreeZero : (0 : Fin 2).val = (0 : ℕ) := rfl
  have degreeOne : (1 : Fin 2).val = (1 : ℕ) := rfl
  have complexSemiring : Complex.instSemiring =
      @CommSemiring.toSemiring ℂ Complex.instCommSemiring := rfl
  have he := congrArg₂ (fun a b => TensorProduct.tmul.{0, 0, 0} ℂ a b) htop hdual
  dsimp only at he
  rw [TensorProduct.smul_tmul_smul] at he
  have scalarEquality : σ (D 0).det * (σ (D 1).det)⁻¹ =
      σ ((D 0).det / (D 1).det) := by
    exact ((map_div₀ σ (D 0).det (D 1).det).trans
      (div_eq_mul_inv (σ (D 0).det) (σ (D 1).det))).symm
  closeActualIsoTensorDegreeTransport

end PointFrame

/-- Shared literal fixed-word transport. The arithmetic map is the actual
sheaf iso and the norm is its actual determinant pullback, not two supplied
norms with an isometry premise. The independently chosen original HR bases
cancel through their proved mixed Jacobians. -/
theorem originalPointNormHaarChi_arithmeticIso
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding M) → ℝ)
    (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
    (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x) :
    (isoDensity% originalPointNormHaarChi) C N hN
      (fun w x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso e) x)) =
      (isoDensity% originalPointNormHaarChi) C M hM ν := by
  let νN := fun (w : InfinitePlace K)
      (x : pointLambda C w.embedding (complexLine C w.embedding N)) =>
    ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso e) x)
  have hνNpos : ∀ w x, x ≠ 0 → 0 < νN w x := by
    intro w x hx
    exact hνpos w _ ((LinearEquiv.map_ne_zero_iff _).mpr hx)
  have hlog (w : InfinitePlace K) :
      Real.log (νN w ((isoDensity% originalPointVolumeElement) C N hN w.embedding)) -
        Real.log (ν w ((isoDensity% originalPointVolumeElement) C M hM w.embedding)) =
      Real.log ‖w.embedding (actualIsoMatrix C N M hN hM e 0).det‖ -
        Real.log ‖w.embedding (actualIsoMatrix C N M hN hM e 1).det‖ := by
    have hv := actualIsoPointLambda_volume C N M hN hM e w.embedding
    have hd0 : ‖w.embedding (actualIsoMatrix C N M hN hM e 0).det‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).2
        (actualIsoMatrix_det_ne_zero C N M hN hM e 0))
    have hd1 : ‖w.embedding (actualIsoMatrix C N M hN hM e 1).det‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((map_ne_zero w.embedding).2
        (actualIsoMatrix_det_ne_zero C N M hN hM e 1))
    have hn := (hνpos w _
      ((isoDensity% originalPointVolumeElement_ne_zero) C M hM w.embedding)).ne'
    change Real.log (ν w (determinantEquiv _ _ _)) - _ = _
    erw [hv]
    rw [hν, map_div₀, norm_div, Real.log_mul (div_ne_zero hd0 hd1) hn,
      Real.log_div hd0 hd1]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun w _ => congrArg (fun a : ℝ => (w.mult : ℝ) * a) (hlog w))
  simp only [mul_sub, Finset.sum_sub_distrib] at hs
  rw [← actualIsoJ_weightedLog C N M hN hM e 0,
    ← actualIsoJ_weightedLog C N M hN hM e 1] at hs
  have href := actualIsoReferenceChi C N M hN hM e
  change (isoDensity% originalPointNormHaarChi) C N hN νN = _
  rw [(isoDensity% originalPointNormHaarChi_density) C N hN νN hνNpos,
    (isoDensity% originalPointNormHaarChi_density) C M hM ν hνpos]
  linarith only [href, hs]

end ArithmeticIso
end ArithCoh.Faltings.RiemannRochConstruction
