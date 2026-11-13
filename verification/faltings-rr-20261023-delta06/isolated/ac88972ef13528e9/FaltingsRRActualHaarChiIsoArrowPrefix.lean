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
        simp only [Functor.map_comp, Category.assoc]
      _ = F.map (eA.inv ≫ c) ≫ bN.hom ≫ rN.hom := by rw [hci]
      _ = F.map eA.inv ≫ (F.map c ≫ bN.hom) ≫ rN.hom := by
        simp only [Functor.map_comp, Category.assoc]
      _ = F.map eA.inv ≫ (bA.hom ≫ d) ≫ rN.hom := by rw [hb]
      _ = (F.map eA.inv ≫ bA.hom ≫ rA.hom) ≫ r := by
        simp only [Category.assoc]
        rw [hr]
  exact congrArg (fun v => v x) hh

end ArrowNaturality
end ArithCoh.Faltings.RiemannRochConstruction
