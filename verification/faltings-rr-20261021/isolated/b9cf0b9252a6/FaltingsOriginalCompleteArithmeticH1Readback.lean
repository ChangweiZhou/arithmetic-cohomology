import FaltingsOriginalCompleteRectangleH1Readback
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.CechRes CategoryTheory.Abelian
open scoped TensorProduct
local macro "arithmeticCechH1" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1)
local macro "arithmeticSheafCechIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSheafCechIso)
local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_affine" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine)
local macro "arithmeticStandardOpens_empty" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_empty)
local macro "arithmeticStandardOpens_cov" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov)
local macro "originalCechEqMp_apply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCompleteRectangleH1Readback
    `ArithCoh.Faltings.RiemannRochConstruction.originalCechEqMp_apply)
local macro "originalFullCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechOriginalCycle)
local macro "originalFullPositivePi%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechPositiveHomologyQuotient_π)
local macro "deltaOriginalArithmeticCechH1" : tactic => do
  let n := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1
  `(tactic| delta $(Lean.mkIdent n))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The original arithmetic H1 comparison evaluates its original cycle to the
accepted Cech-to-Ext class, with only the existing whole-curve augmentation cast. -/
private theorem arithmeticCechH1_original_cycle_class
    (L : C.X.Modules) (hL : LocallyRankOne L)
    (c : (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).cycles 1) :
    arithmeticCechH1 C L hL
        ((systemCechComplex (RelativeCech.curveSystem C.f L
          (arithmeticStandardOpens C))).homologyπ 1 c) =
      (show (modAb L).H' 1 ⊤ from (arithmeticStandardOpens_empty C) ▸
        baseCechClass (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)
          (arithmeticStandardOpens_cov C) 0
          (originalFullCycle% (baseAction (baseHom C.f) L)
            (arithmeticStandardOpens C) 1
            (HomologicalComplex.cyclesMap (arithmeticSheafCechIso C L).hom 1 c))) := by
  letI : L.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames L hL
  let O := arithmeticStandardOpens C
  let ρ := baseAction (baseHom C.f) L
  let hacyc := fun I hI j hj =>
    affine_Hq_subsingleton_of_isQuasicoherent L
      (arithmeticStandardOpens_affine C I hI) j hj
  let A := systemCechComplex (RelativeCech.curveSystem C.f L O)
  let B := sheafCechComplex ρ O
  let d := HomologicalComplex.cyclesMap (arithmeticSheafCechIso C L).hom 1 c
  have hπ : HomologicalComplex.homologyMap (arithmeticSheafCechIso C L).hom 1
      (A.homologyπ 1 c) = B.homologyπ 1 d :=
    congrArg (fun v => v c)
      (HomologicalComplex.homologyπ_naturality (arithmeticSheafCechIso C L).hom 1)
  have hclass : fullCechPositiveHomologyEquiv ρ O
      (arithmeticStandardOpens_cov C) hacyc 0
      (HomologicalComplex.homologyMap (arithmeticSheafCechIso C L).hom 1
        (A.homologyπ 1 c)) =
      baseCechClass ρ O (arithmeticStandardOpens_cov C) 0
        (originalFullCycle% ρ O 1 d) := by
    rw [hπ]
    simp only [fullCechPositiveHomologyEquiv, LinearEquiv.trans_apply]
    have hq := congrArg
      (fun y : baseCechCycles ρ O 2 ⧸ LinearMap.range (baseCechBoundary ρ O 1) =>
        baseCechCohomologyEquiv ρ O (arithmeticStandardOpens_cov C) hacyc 0 y)
      (originalFullPositivePi% ρ O 0 d)
    have hm : baseCechCohomologyEquiv ρ O (arithmeticStandardOpens_cov C) hacyc 0
        (Submodule.Quotient.mk (originalFullCycle% ρ O 1 d)) =
      baseCechClass ρ O (arithmeticStandardOpens_cov C) 0
        (originalFullCycle% ρ O 1 d) :=
      baseCechCohomologyEquiv_mk ρ O (arithmeticStandardOpens_cov C) hacyc 0
        (originalFullCycle% ρ O 1 d)
    exact hq.trans hm
  have htop := congrArg
    (fun y : (modAb L).H' 1 (O.O ∅) =>
      (show (modAb L).H' 1 ⊤ from (arithmeticStandardOpens_empty C) ▸ y)) hclass
  have hcast := originalCechEqMp_apply% ρ 1 (arithmeticStandardOpens_empty C)
    (show ((A.homology 1) ≃ₗ[_] RH ρ 1 (O.O ∅)) =
        ((A.homology 1) ≃ₗ[_] RH ρ 1 ⊤) from
      congrArg (fun U => (A.homology 1) ≃ₗ[_] RH ρ 1 U)
        (arithmeticStandardOpens_empty C))
    ((HomologicalComplex.homologyMapIso (arithmeticSheafCechIso C L) 1).toLinearEquiv.trans
      (fullCechPositiveHomologyEquiv ρ O (arithmeticStandardOpens_cov C) hacyc 0))
    (A.homologyπ 1 c)
  dsimp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply] at hcast
  deltaOriginalArithmeticCechH1
  exact hcast.trans htop

#print axioms arithmeticCechH1_original_cycle_class
end ArithCoh.Faltings.RiemannRochConstruction
