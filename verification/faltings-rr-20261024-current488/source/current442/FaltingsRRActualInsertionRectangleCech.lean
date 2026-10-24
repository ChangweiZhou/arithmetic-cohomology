import FaltingsOriginalTensorCechNaturality
import FaltingsOriginalImageGenericRows
import FaltingsOriginalCompleteRectangleH1Readback
import FaltingsRROriginalCechNaturality

/-! Exact existing rectangle-Cech naturality tail, with the original historical
Eq.mp constructor read by the already checked originalCechEqMp_apply. The
source Cech-map and full-Cech naturality proofs are unchanged. The later
uncompiled originalCechTopEquiv is not substituted for the original map.
The final two applications are only the actual original insertion arrow. -/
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
local elab "arithmeticStandardOpens" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticStandardOpens_cov" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "complexFibreSheafCechIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.complexFibreSheafCechIso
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
local macro "deltaOriginalComplexCechH0" : tactic => do
  let n := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0
  `(tactic| delta $(Lean.mkIdent n))
local macro "deltaOriginalComplexCechH1" : tactic => do
  let n := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1
  `(tactic| delta $(Lean.mkIdent n))
local macro "arithmeticRectangleSystemMap" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticRectangleSystemMap)
local macro "originalCechEqMpApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCompleteRectangleH1Readback
    `ArithCoh.Faltings.RiemannRochConstruction.originalCechEqMp_apply)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
section ExistingRectangleNaturality
variable {L L' : C.X.Modules} (u : L ⟶ L')
private theorem complexFibreSheafCechIso_naturality :
    (arithmeticRectangleSystemMap C σ u).complexMap ≫
      (complexFibreSheafCechIso C σ L').hom =
    (complexFibreSheafCechIso C σ L).hom ≫
      sheafCechComplexMap
        (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
          (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L))
        (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
          (arithmeticStandardOpens C) ⊤)
        (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
          (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L'))
        ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.pullback (RelativeRectangle.first C.f
            (complexArithmeticBaseMap K σ))).map u))
        (toSheaf_map_baseAct_comm _ _) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext I
  rfl

-- Equality transport at the original augmentation open commutes with the
-- original cohomology morphism. This changes no comparison map.
private theorem originalCechTopValueTransport
    {X : TopCat.{0}} {R : Type} [CommRing R]
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (ρ : SheafRAction R F) (ρ' : SheafRAction R G) (f : F ⟶ G)
    (q : ℕ) {A B : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (U : TopologicalSpace.Opens X) (h : U = ⊤)
    (e : A ≃ₗ[R] RH ρ q U) (e' : B ≃ₗ[R] RH ρ' q U)
    (g : A → B) (x : A)
    (hn : e' (g x) = H'map f q U (e x)) :
    (show RH ρ' q ⊤ from h ▸ e' (g x)) =
      H'map f q ⊤ (show RH ρ q ⊤ from h ▸ e x) := by
  subst U
  exact hn

private theorem complexFibreCechH0_naturality
    (x : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homology 0) :
    complexFibreCechH0 C σ L'
      (HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap 0 x) =
      H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.pullback (RelativeRectangle.first C.f
            (complexArithmeticBaseMap K σ))).map u)) 0 ⊤ (complexFibreCechH0 C σ L x) := by
  have hc := congrArg (fun v => HomologicalComplex.homologyMap v 0)
    (complexFibreSheafCechIso_naturality C σ u)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have hx := congrArg (fun v => v x) hc
  simp only [ModuleCat.comp_apply] at hx
  have hn := fullCechZeroHomologyEquiv_naturality
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L))
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
      (RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L'))
    (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤)
    (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤)
    ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map u)) (toSheaf_map_baseAct_comm _ _)
    (HomologicalComplex.homologyMap (complexFibreSheafCechIso C σ L).hom 0 x)
  rw [← hx] at hn
  let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  let ρ := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (directComplexLine C σ L)
  let ρ' := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (directComplexLine C σ L')
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤
  let A := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
  let A' := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L' (arithmeticStandardOpens C) ⊤)
  let f := (SheafOfModules.toSheaf _).map
    ((Scheme.Modules.pullback (RelativeRectangle.first C.f
      (complexArithmeticBaseMap K σ))).map u)
  let g := HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap 0
  let e := (HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 0).toLinearEquiv.trans
    (fullCechZeroHomologyEquiv ρ O hcov)
  let e' := (HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L') 0).toLinearEquiv.trans
    (fullCechZeroHomologyEquiv ρ' O hcov)
  have ht := originalCechTopValueTransport ρ ρ' f 0 (O.O ∅)
    (arithmeticEmbeddingCech_augmentation C σ) e e' g x hn
  have hcast := originalCechEqMpApply% ρ 0
    (arithmeticEmbeddingCech_augmentation C σ)
    (congrArg (fun U => (A.homology 0) ≃ₗ[_] RH ρ 0 U)
      (arithmeticEmbeddingCech_augmentation C σ)) e x
  have hcast' := originalCechEqMpApply% ρ' 0
    (arithmeticEmbeddingCech_augmentation C σ)
    (congrArg (fun U => (A'.homology 0) ≃ₗ[_] RH ρ' 0 U)
      (arithmeticEmbeddingCech_augmentation C σ)) e' (g x)
  dsimp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply] at hcast hcast'
  deltaOriginalComplexCechH0
  exact hcast'.trans (ht.trans (congrArg (H'map f 0 ⊤) hcast.symm))

private theorem complexFibreCechH1_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (x : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homology 1) :
    complexFibreCechH1 C σ L' hL'
      (HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap 1 x) =
      H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.pullback (RelativeRectangle.first C.f
            (complexArithmeticBaseMap K σ))).map u)) 1 ⊤ (complexFibreCechH1 C σ L hL x) := by
  let M := RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L
  let M' := RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L'
  let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  letI : M.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames M
    (pullback_locallyRankOne (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)) L hL)
  letI : M'.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames M'
    (pullback_locallyRankOne (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)) L' hL')
  let hacyc := fun I hI j hj => affine_Hq_subsingleton_of_isQuasicoherent M
    (arithmeticEmbeddingCech_affine C σ I hI) j hj
  let hacyc' := fun I hI j hj => affine_Hq_subsingleton_of_isQuasicoherent M'
    (arithmeticEmbeddingCech_affine C σ I hI) j hj
  have hc := congrArg (fun v => HomologicalComplex.homologyMap v 1)
    (complexFibreSheafCechIso_naturality C σ u)
  simp only [HomologicalComplex.homologyMap_comp] at hc
  have hx := congrArg (fun v => v x) hc
  simp only [ModuleCat.comp_apply] at hx
  have hn := fullCechPositiveHomologyEquiv_naturality
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom M)
    (baseAction (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom M')
    O (RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤) hacyc hacyc'
    ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map u)) (toSheaf_map_baseAct_comm _ _)
    0 (HomologicalComplex.homologyMap (complexFibreSheafCechIso C σ L).hom 1 x)
  rw [← hx] at hn
  let ρ := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (directComplexLine C σ L)
  let ρ' := baseAction
    (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)).appTop.hom
    (directComplexLine C σ L')
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤
  let A := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)
  let A' := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L' (arithmeticStandardOpens C) ⊤)
  let f := (SheafOfModules.toSheaf _).map
    ((Scheme.Modules.pullback (RelativeRectangle.first C.f
      (complexArithmeticBaseMap K σ))).map u)
  let g := HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap 1
  let e := (HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L) 1).toLinearEquiv.trans
    (fullCechPositiveHomologyEquiv ρ O hcov hacyc 0)
  let e' := (HomologicalComplex.homologyMapIso (complexFibreSheafCechIso C σ L') 1).toLinearEquiv.trans
    (fullCechPositiveHomologyEquiv ρ' O hcov hacyc' 0)
  have ht := originalCechTopValueTransport ρ ρ' f 1 (O.O ∅)
    (arithmeticEmbeddingCech_augmentation C σ) e e' g x hn
  have hcast := originalCechEqMpApply% ρ 1
    (arithmeticEmbeddingCech_augmentation C σ)
    (congrArg (fun U => (A.homology 1) ≃ₗ[_] RH ρ 1 U)
      (arithmeticEmbeddingCech_augmentation C σ)) e x
  have hcast' := originalCechEqMpApply% ρ' 1
    (arithmeticEmbeddingCech_augmentation C σ)
    (congrArg (fun U => (A'.homology 1) ≃ₗ[_] RH ρ' 1 U)
      (arithmeticEmbeddingCech_augmentation C σ)) e' (g x)
  dsimp only [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply] at hcast hcast'
  deltaOriginalComplexCechH1
  exact hcast'.trans (ht.trans (congrArg (H'map f 1 ⊤) hcast.symm))

end ExistingRectangleNaturality

private theorem actualRectangleCechH0_inclusion
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules)
    (x : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) (twistDown E.ι N)
      (arithmeticStandardOpens C) ⊤)).homology 0) :
    complexFibreCechH0 C σ N
      (HomologicalComplex.homologyMap
        (arithmeticRectangleSystemMap C σ (insertionSequence E.ι N).f).complexMap 0 x) =
    H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map (insertionSequence E.ι N).f)) 0 ⊤
      (complexFibreCechH0 C σ (twistDown E.ι N) x) := by
  exact complexFibreCechH0_naturality C σ (insertionSequence E.ι N).f x

private theorem actualRectangleCechH1_inclusion
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) (twistDown E.ι N)
      (arithmeticStandardOpens C) ⊤)).homology 1) :
    complexFibreCechH1 C σ N hN
      (HomologicalComplex.homologyMap
        (arithmeticRectangleSystemMap C σ (insertionSequence E.ι N).f).complexMap 1 x) =
    H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map (insertionSequence E.ι N).f)) 1 ⊤
      (complexFibreCechH1 C σ (twistDown E.ι N) (locallyRankOne_twistDown E.ι N E.cartier hN) x) := by
  exact complexFibreCechH1_naturality C σ (insertionSequence E.ι N).f (locallyRankOne_twistDown E.ι N E.cartier hN) hN x

#print axioms actualRectangleCechH0_inclusion
#print axioms actualRectangleCechH1_inclusion
end ArithCoh.Faltings.RiemannRochConstruction
