import FaltingsOriginalTensorCechNaturality
import FaltingsOriginalImageGenericRows
import FaltingsRROriginalCechNaturality

/-! Exact existing arithmetic Cech naturality application tail, extracted from
FaltingsRiemannRochBaseChange after its original system-map definitions.
The imported complete owner remains unchanged. The three proof bodies below
are unchanged; only private-owner aliases supply the original constants.
The final two applications use the actual original insertion arrow. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor
open scoped TensorProduct
local macro "arithmeticSheafCechIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSheafCechIso)
local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_empty" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_empty)
local macro "arithmeticStandardOpens_cov" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov)
local macro "arithmeticStandardOpens_affine" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine)
local macro "arithmeticCechH0" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0)
local macro "arithmeticCechH1" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1)
local macro "arithmeticOriginalSystemMap" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalSystemMap)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
section ExistingArithmeticNaturality
variable {L L' : C.X.Modules} (u : L ⟶ L')
private theorem arithmeticSheafCechIso_naturality :
    (arithmeticOriginalSystemMap C u).complexMap ≫ (arithmeticSheafCechIso C L').hom =
      (arithmeticSheafCechIso C L).hom ≫
        sheafCechComplexMap (baseAction (baseHom C.f) L) (arithmeticStandardOpens C)
          (baseAction (baseHom C.f) L') ((SheafOfModules.toSheaf _).map u)
          (toSheaf_map_baseAct_comm (baseHom C.f) u) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext I
  rfl

private theorem arithmeticCechH0_naturality
    (x : (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).homology 0) :
    arithmeticCechH0 C L'
      (HomologicalComplex.homologyMap (arithmeticOriginalSystemMap C u).complexMap 0 x) =
        H'map ((SheafOfModules.toSheaf _).map u) 0 ⊤ (arithmeticCechH0 C L x) := by
  have hc := congrArg (fun v => HomologicalComplex.homologyMap v 0)
    (arithmeticSheafCechIso_naturality C u)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have hx := congrArg (fun v => v x) hc
  simp only [ModuleCat.comp_apply] at hx
  have hn := fullCechZeroHomologyEquiv_naturality
    (baseAction (baseHom C.f) L) (baseAction (baseHom C.f) L')
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C)
    ((SheafOfModules.toSheaf _).map u) (toSheaf_map_baseAct_comm (baseHom C.f) u)
    (HomologicalComplex.homologyMap (arithmeticSheafCechIso C L).hom 0 x)
  change fullCechZeroHomologyEquiv (baseAction (baseHom C.f) L')
      (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C)
      (HomologicalComplex.homologyMap (arithmeticSheafCechIso C L').hom 0
        (HomologicalComplex.homologyMap (arithmeticOriginalSystemMap C u).complexMap 0 x)) = _
  rw [hx]
  exact hn

private theorem arithmeticCechH1_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (x : (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).homology 1) :
    arithmeticCechH1 C L' hL'
      (HomologicalComplex.homologyMap (arithmeticOriginalSystemMap C u).complexMap 1 x) =
        H'map ((SheafOfModules.toSheaf _).map u) 1 ⊤ (arithmeticCechH1 C L hL x) := by
  letI : L.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames L hL
  letI : L'.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames L' hL'
  let hacycL := fun I hI j hj =>
    affine_Hq_subsingleton_of_isQuasicoherent L (arithmeticStandardOpens_affine C I hI) j hj
  let hacycL' := fun I hI j hj =>
    affine_Hq_subsingleton_of_isQuasicoherent L' (arithmeticStandardOpens_affine C I hI) j hj
  have hc := congrArg (fun v => HomologicalComplex.homologyMap v 1)
    (arithmeticSheafCechIso_naturality C u)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have hx := congrArg (fun v => v x) hc
  simp only [ModuleCat.comp_apply] at hx
  have hn := fullCechPositiveHomologyEquiv_naturality
    (baseAction (baseHom C.f) L) (baseAction (baseHom C.f) L')
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) hacycL hacycL'
    ((SheafOfModules.toSheaf _).map u) (toSheaf_map_baseAct_comm (baseHom C.f) u)
    0 (HomologicalComplex.homologyMap (arithmeticSheafCechIso C L).hom 1 x)
  change fullCechPositiveHomologyEquiv (baseAction (baseHom C.f) L')
      (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) hacycL' 0
      (HomologicalComplex.homologyMap (arithmeticSheafCechIso C L').hom 1
        (HomologicalComplex.homologyMap (arithmeticOriginalSystemMap C u).complexMap 1 x)) = _
  rw [hx]
  exact hn

end ExistingArithmeticNaturality

/-- The original arithmetic H0 inclusion, not a substituted row map. -/
private theorem actualArithmeticCechH0_inclusion
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules)
    (x : (systemCechComplex (RelativeCech.curveSystem C.f (twistDown E.ι N)
      (arithmeticStandardOpens C))).homology 0) :
    arithmeticCechH0 C N
      (HomologicalComplex.homologyMap
        (arithmeticOriginalSystemMap C (insertionSequence E.ι N).f).complexMap 0 x) =
    originalImageInclusion C E N 0 (arithmeticCechH0 C (twistDown E.ι N) x) := by
  exact arithmeticCechH0_naturality C (insertionSequence E.ι N).f x

/-- The SAME original arithmetic inclusion in degree one, retaining H1. -/
private theorem actualArithmeticCechH1_inclusion
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : (systemCechComplex (RelativeCech.curveSystem C.f (twistDown E.ι N)
      (arithmeticStandardOpens C))).homology 1) :
    arithmeticCechH1 C N hN
      (HomologicalComplex.homologyMap
        (arithmeticOriginalSystemMap C (insertionSequence E.ι N).f).complexMap 1 x) =
    originalImageInclusion C E N 1
      (arithmeticCechH1 C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) x) := by
  exact arithmeticCechH1_naturality C (insertionSequence E.ι N).f
    (locallyRankOne_twistDown E.ι N E.cartier hN) hN x

#print axioms actualArithmeticCechH0_inclusion
#print axioms actualArithmeticCechH1_inclusion
end ArithCoh.Faltings.RiemannRochConstruction
