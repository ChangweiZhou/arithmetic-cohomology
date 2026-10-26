import FaltingsRiemannRochBaseChange
import FaltingsRROriginalCechNaturality

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.CechRes CategoryTheory.Abelian
open scoped TensorProduct

local macro "complexFibreSheafCechIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreSheafCechIso)
local macro "complexFibreCechH1" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1)
local macro "originalFullCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechOriginalCycle)
local macro "originalFullPositivePi%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechPositiveHomologyQuotient_π)

local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_cov" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov)
local elab "arithmeticEmbeddingCech_augmentation" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCech_augmentation
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCech_affine" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCech_affine
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none

local macro "deltaOriginalComplexCechH1" : tactic => do
  let n := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1
  `(tactic| delta $(Lean.mkIdent n))

namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem originalCechEqMp_apply
    {X : TopCat.{0}} {R : Type} [CommRing R]
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (ρ : SheafRAction R F) (q : ℕ) {A : Type} [AddCommGroup A] [Module R A]
    {U : TopologicalSpace.Opens X} (h : U = ⊤)
    (p : (A ≃ₗ[R] RH ρ q U) = (A ≃ₗ[R] RH ρ q ⊤))
    (e : A ≃ₗ[R] RH ρ q U) (x : A) :
    (Eq.mp p e) x = (show RH ρ q ⊤ from h ▸ e x) := by
  cases h
  have hp : p = rfl := Subsingleton.elim _ _
  cases hp
  rfl


variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Readback of the literal receiving cycle under the original rectangle H1
map. This applies the same accepted full-Cech quotient calculation as the
arithmetic side; neither the class map nor the augmentation is changed. -/
private theorem complexFibreCechH1_original_cycle_class
    (L : C.X.Modules) (hL : LocallyRankOne L)
    (c : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).cycles 1) :
    complexFibreCechH1 C σ L hL
      ((systemCechComplex (RelativeCech.rectangleSystem C.f
        (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homologyπ 1 c) =
    (show (modAb (directComplexLine C σ L)).H' 1 ⊤ from
      (arithmeticEmbeddingCech_augmentation C σ) ▸
        baseCechClass
          (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
            (directComplexLine C σ L))
          (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
            (arithmeticStandardOpens C) ⊤)
          (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
            (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤) 0
          (originalFullCycle%
            (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
              (directComplexLine C σ L))
            (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
              (arithmeticStandardOpens C) ⊤) 1
            (HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ L).hom 1 c))) := by
  let M := directComplexLine C σ L
  letI : M.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames M
    (pullback_locallyRankOne (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)) L hL)
  let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  let ρ := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom M
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤
  let hacyc := fun I hI j hj =>
    affine_Hq_subsingleton_of_isQuasicoherent M
      (arithmeticEmbeddingCech_affine C σ I hI) j hj
  let A := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
  let B := sheafCechComplex ρ O
  let d := HomologicalComplex.cyclesMap (complexFibreSheafCechIso C σ L).hom 1 c
  have hπ : HomologicalComplex.homologyMap (complexFibreSheafCechIso C σ L).hom 1
      (A.homologyπ 1 c) = B.homologyπ 1 d :=
    congrArg (fun v => v c)
      (HomologicalComplex.homologyπ_naturality (complexFibreSheafCechIso C σ L).hom 1)
  have hclass : fullCechPositiveHomologyEquiv ρ O hcov hacyc 0
      (HomologicalComplex.homologyMap (complexFibreSheafCechIso C σ L).hom 1
        (A.homologyπ 1 c)) =
      baseCechClass ρ O hcov 0 (originalFullCycle% ρ O 1 d) := by
    have hp := congrArg
      (fun y => fullCechPositiveHomologyEquiv ρ O hcov hacyc 0 y) hπ
    refine hp.trans ?_
    change baseCechCohomologyEquiv ρ O hcov hacyc 0
      ((fullCechPositiveHomologyQuotient ρ O 0) (B.homologyπ 1 d)) = _
    have hq := congrArg
      (fun y : baseCechCycles ρ O 2 ⧸ LinearMap.range (baseCechBoundary ρ O 1) =>
        baseCechCohomologyEquiv ρ O hcov hacyc 0 y)
      (originalFullPositivePi% ρ O 0 d)
    have hm : baseCechCohomologyEquiv ρ O hcov hacyc 0
        (Submodule.Quotient.mk (originalFullCycle% ρ O 1 d)) =
      baseCechClass ρ O hcov 0 (originalFullCycle% ρ O 1 d) :=
      baseCechCohomologyEquiv_mk ρ O hcov hacyc 0 (originalFullCycle% ρ O 1 d)
    exact hq.trans hm
  have htop := congrArg
    (fun y : (modAb M).H' 1 (O.O ∅) =>
      (show (modAb M).H' 1 ⊤ from (arithmeticEmbeddingCech_augmentation C σ) ▸ y)) hclass
  have hcast := originalCechEqMp_apply ρ 1
    (arithmeticEmbeddingCech_augmentation C σ)
    (show ((A.homology 1) ≃ₗ[_] RH ρ 1 (O.O ∅)) =
        ((A.homology 1) ≃ₗ[_] RH ρ 1 ⊤) from
      congrArg (fun U => (A.homology 1) ≃ₗ[_] RH ρ 1 U)
        (arithmeticEmbeddingCech_augmentation C σ))
    ((HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 1).toLinearEquiv.trans (fullCechPositiveHomologyEquiv ρ O hcov hacyc 0))
    (A.homologyπ 1 c)
  dsimp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply] at hcast
  -- Only the original Eq.mp-based map definition is exposed. Its generated
  -- type equality is proposition-valued, hence proof irrelevant to this cast.
  deltaOriginalComplexCechH1
  exact hcast.trans htop

#print axioms originalCechEqMp_apply
#print axioms complexFibreCechH1_original_cycle_class
end ArithCoh.Faltings.RiemannRochConstruction
