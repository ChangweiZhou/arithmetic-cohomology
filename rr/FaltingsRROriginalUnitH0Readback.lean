import FaltingsRRActualAdjunctionSupportedProduct
import FaltingsOriginalProjectionSquare
import FaltingsOriginalReceivingQuotientSection
import FaltingsOriginalClosedH0SingleUnit
import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition

/-! SOURCE ONLY / UNCOMPILED. Exact unit-section readback of the ORIGINAL
arithmeticPointH0. The arithmetic and rectangle zero-cycle readbacks, tensor
homology readbacks, direct coefficient unit, and derived adjunction unit are
reused from their existing owners. No new cohomology comparison is selected.
The section statement is included solely to expose the same unit computation
for an arbitrary original coefficient section. No compilation was performed.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.DRR.Divisor
open scoped TensorProduct

local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology Z) AddCommGrpCat.{0}))
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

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
local elab "arithmeticStandardOpens_empty" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_empty
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticStandardOpens_affine" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticStandardOpens_quasicoherent" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_quasicoherent
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticSheafCechIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSheafCechIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticCechH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingScalarRing" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingBase" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingExtension_additive" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingExtension_additive
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "embeddingExtension_preservesHomology" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.embeddingExtension_preservesHomology
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCechIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCechHomologyIso" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticEmbeddingCech_augmentation" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCech_augmentation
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
local elab "arithmeticComplexH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "arithmeticPointH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local elab "directToOriginalComplexH" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
local macro "unitSourceCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0_original_cycle)
local macro "unitTargetCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0_original_cycle)
local macro "unitSectionCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0_section_cycle)
local macro "unitTensorClass%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_zero_cycle)
local macro "unitTensorCochain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_zero_cycle_cochain)
local macro "unitFullCycle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCechNaturality
    `ArithCoh.SerreLambda.fullCechOriginalCycle)
local macro "unitDirectCoefficient%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient)
local macro "unitDirectSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
    `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientUnitInferred)
local macro "unitDirectSingle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectSingleApply
    `ArithCoh.Faltings.RiemannRochConstruction.originalDirectH_single_apply)
local macro "unitPushforwardAb%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectOriginalChain
    `ArithCoh.Faltings.RiemannRochConstruction.originalModulePushforwardToAb)
local macro "unitDerivedSingle%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SingleUnit
    `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalH0Adjunction_singleUnit)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

private theorem unitH0_top_cast {X : Scheme} (M : X.Modules)
    {U : X.Opens} (h : U = ⊤) (x : (modAb M).H' 0 U) :
    H0AddEquiv (modAb M) ⊤ (show (modAb M).H' 0 ⊤ from h ▸ x) =
      (show Γ(M, ⊤) from h ▸ H0AddEquiv (modAb M) U x) := by
  cases h
  rfl

private theorem unitSection_top_cast {X : Scheme} (M : X.Modules)
    {U V : X.Opens} (h : U = ⊤) (hVU : V ≤ U) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
      (show Γ(M, ⊤) from h ▸ s) =
    M.presheaf.map (homOfLE hVU).op s := by
  cases h
  rfl

/-- A singleton of the existing zero-cycle is the restriction of its existing
H0 section, including the original augmentation equality transport. -/
private theorem unitFullH0_singleton
    {X : Scheme} {ι : Type} [LinearOrder ι] [Fintype ι]
    {R : Type} [CommRing R] (M : X.Modules)
    (ρ : SheafRAction R (modAb M)) (O : OpenSys X.toTopCat ι)
    (hcov : O.O ∅ ≤ ⨆ k, O.O {k}) (htop : O.O ∅ = ⊤)
    (c : (sheafCechComplex ρ O).cycles 0) (i : ι) :
    M.presheaf.map (homOfLE (show O.O {i} ≤ ⊤ from le_top)).op
      (H0AddEquiv (modAb M) ⊤
        (show (modAb M).H' 0 ⊤ from htop ▸
          fullCechZeroHomologyEquiv ρ O hcov
            ((sheafCechComplex ρ O).homologyπ 0 c))) =
      (unitFullCycle% ρ O 0 c).val.val {i} := by
  rw [unitH0_top_cast, unitSection_top_cast M htop
    (O.anti (Finset.empty_subset {i}))]
  have h := congrArg (fun t : baseCechCycles ρ O 1 => t.val.val {i})
    (unitSectionCycle% ρ O hcov c)
  change (sys (modAb M) O).d (at0 (modAb M) O _) {i} = _ at h
  rw [d_at0_singleton] at h
  exact h

private theorem unitArithmeticCechH0_singleton (L : C.X.Modules)
    (c : (systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).cycles 0) (i : Fin (C.dimension + 1)) :
    L.presheaf.map (homOfLE
      (show (arithmeticStandardOpens C).O {i} ≤ ⊤ from le_top)).op
      (H0AddEquiv (modAb L) ⊤
        (arithmeticCechH0 C L
          ((systemCechComplex (RelativeCech.curveSystem C.f L
            (arithmeticStandardOpens C))).homologyπ 0 c))) =
    (((systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).iCycles 0 c).val {i}) := by
  rw [unitSourceCycle%]
  rw [unitFullH0_singleton]
  have h := congrArg (fun f => (f c).val {i})
    (HomologicalComplex.cyclesMap_i (arithmeticSheafCechIso C L).hom 0)
  exact h

private theorem unitRectangleCechH0_singleton (L : C.X.Modules)
    (c : (systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).cycles 0)
    (i : Fin (C.dimension + 1)) :
    (directComplexLine C σ L).presheaf.map (homOfLE
      (show (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤).O {i} ≤ ⊤ from le_top)).op
      (H0AddEquiv (modAb (directComplexLine C σ L)) ⊤
        (complexFibreCechH0 C σ L
          ((systemCechComplex (RelativeCech.rectangleSystem C.f
            (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).homologyπ 0 c))) =
    (((systemCechComplex (RelativeCech.rectangleSystem C.f
      (complexArithmeticBaseMap K σ) L (arithmeticStandardOpens C) ⊤)).iCycles 0 c).val {i}) := by
  rw [unitTargetCycle%]
  rw [unitFullH0_singleton]
  have h := congrArg (fun f => (f c).val {i})
    (HomologicalComplex.cyclesMap_i (complexFibreSheafCechIso C σ L).hom 0)
  exact h

/-- The direct-fibre H0 comparison sends 1 tensor x to the literal pullback
adjunction unit section. This is read from its original singleton cocycles. -/
private theorem unitArithmeticComplexH0_section (L : C.X.Modules)
    (hL : LocallyRankOne L) (x : HR (baseHom C.f) L 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    H0AddEquiv (modAb (directComplexLine C σ L)) ⊤
      (arithmeticComplexH0 C σ L hL (1 ⊗ₜ[𝓞 K] x)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).unit.app L).app ⊤
        (H0AddEquiv (modAb L) ⊤ x) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let P := systemCechComplex (RelativeCech.curveSystem C.f L O)
  let B := systemCechComplex (RelativeCech.rectangleSystem C.f
    (complexArithmeticBaseMap K σ) L O ⊤)
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  let M := directComplexLine C σ L
  let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app L
  obtain ⟨y, rfl⟩ := (arithmeticCechH0 C L).surjective x
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ 0)).mp inferInstance y
  let k : (P.sc 0).moduleCatLeftHomologyData.K := (P.sc 0).moduleCatCyclesIso.hom c
  let r : B.cycles 0 :=
    HomologicalComplex.cyclesMap (arithmeticEmbeddingCechIso C σ L hL).hom 0
      (((P.sc 0).moduleCatLeftHomologyData.map F).cyclesIso.inv
        ((1 : embeddingScalarRing) ⊗ₜ[𝓞 K] k))
  have hπk : (P.sc 0).moduleCatHomologyIso.inv
      ((P.sc 0).moduleCatLeftHomologyData.π k) = P.homologyπ 0 c := by
    have h := congrArg (fun f => f k) (P.sc 0).moduleCatCyclesIso_inv_π
    simpa only [ModuleCat.comp_apply, k, Iso.hom_inv_id_apply] using h.symm
  have hk : (P.sc 0).moduleCatLeftHomologyData.i k = P.iCycles 0 c := by
    exact congrArg (fun f => f c) (P.sc 0).moduleCatCyclesIso_hom_i
  have hembed := unitTensorClass% C σ L hL (1 : embeddingScalarRing) k
  rw [hπk] at hembed
  have hcomplex : arithmeticComplexH0 C σ L hL
      (1 ⊗ₜ[𝓞 K] arithmeticCechH0 C L (P.homologyπ 0 c)) =
      complexFibreCechH0 C σ L (B.homologyπ 0 r) := by
    change complexFibreCechH0 C σ L
      ((arithmeticEmbeddingCechHomologyIso C σ L hL 0).hom
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv 1 ⊗ₜ[𝓞 K]
          (arithmeticCechH0 C L).symm (arithmeticCechH0 C L (P.homologyπ 0 c)))) = _
    rw [map_one, LinearEquiv.symm_apply_apply]
    exact congrArg (complexFibreCechH0 C σ L) hembed
  rw [hcomplex]
  apply (show (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}
    from modAb M).eq_of_locally_eq'
      (fun i => O'.O {i}) _ (fun i => homOfLE (show O'.O {i} ≤ ⊤ from le_top))
      (by simpa only [O', O, arithmeticEmbeddingCech_augmentation C σ] using
        RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
          (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤)
  intro i
  rw [unitRectangleCechH0_singleton]
  have hr := congrArg (fun v => v.val {i})
    (unitTensorCochain% C σ L hL (1 : embeddingScalarRing) k)
  rw [hk] at hr
  rw [hr]
  have ht := RelativeCech.cochainTensorEquiv_tmul_apply C.f
    (complexArithmeticBaseMap K σ) L O (arithmeticStandardOpens_affine C)
    (arithmeticStandardOpens_quasicoherent C L hL) ⊤ (isAffineOpen_top embeddingBase)
    0 (1 : embeddingScalarRing) (P.iCycles 0 c) {i} (by simp)
  change ((arithmeticEmbeddingCechIso C σ L hL).hom.f 0
    ((1 : embeddingScalarRing) ⊗ₜ[𝓞 K] P.iCycles 0 c)).val {i} = _ at ht
  rw [ht]
  let hU := arithmeticStandardOpens_affine C {i} (Finset.singleton_nonempty i)
  letI : (L.restrict hU.fromSpec).IsQuasicoherent :=
    arithmeticStandardOpens_quasicoherent C L hL {i} (Finset.singleton_nonempty i)
  change RelativeRectangle.tensorModuleEquiv C.f (complexArithmeticBaseMap K σ)
    L (O.O {i}) hU ⊤ (isAffineOpen_top embeddingBase)
      ((1 : embeddingScalarRing) ⊗ₜ[𝓞 K] (P.iCycles 0 c).val {i}) = _
  rw [RelativeRectangle.tensorModuleEquiv_tmul, map_one, one_smul]
  rw [← unitArithmeticCechH0_singleton C L c i]
  let s := H0AddEquiv (modAb L) ⊤ (arithmeticCechH0 C L (P.homologyπ 0 c))
  have hn := ConcreteCategory.congr_hom
    (η.mapPresheaf.naturality (homOfLE (show O.O {i} ≤ ⊤ from le_top)).op) s
  change η.app (O.O {i})
      (L.presheaf.map (homOfLE (show O.O {i} ≤ ⊤ from le_top)).op s) =
    M.presheaf.map (homOfLE (j.preimage_mono
      (show O.O {i} ≤ ⊤ from le_top))).op (η.app ⊤ s) at hn
  rw [hn]
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

section OriginalLineClosedReadback
/- Only the coefficient target is new here: the already constructed derived
adjunction-unit theorem is reused verbatim. The previous closed-H0 consumer
was specialized to restrictQuot; this consumer keeps the original line. -/
local notation "iσ" => (complexFibreDirectIso C σ).hom
local notation "Xσ" => (complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}
local notation "Yσ" => (directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}
private abbrev unitLineReadbackH0L : (Yσ) ⥤ (Xσ) :=
  TopCat.Sheaf.pullback AddCommGrpCat.{0} (iσ).base
private abbrev unitLineReadbackH0R : (Xσ) ⥤ (Yσ) :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{0} (iσ).base
local notation "Lσ" => unitLineReadbackH0L C σ
local notation "Rσ" => unitLineReadbackH0R C σ
local notation "adjσ" => (show (Lσ) ⊣ (Rσ) from
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (iσ).base)
local instance unitLineReadbackH0DerivedX : HasDerivedCategory.{1} (Xσ) :=
  HasDerivedCategory.standard _
local instance unitLineReadbackH0DerivedY : HasDerivedCategory.{1} (Yσ) :=
  HasDerivedCategory.standard _
local notation "A₀" => freeYoneda
  (Opens.grothendieckTopology (directComplexFibre C σ)) (⊤ : (directComplexFibre C σ).Opens)
local instance unitLineReadbackH0PullLimits : PreservesFiniteLimits (Lσ) :=
  pullbackAb_preservesFiniteLimits (iσ).base
local instance unitLineReadbackH0PullAdditive : (Lσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance unitLineReadbackH0PushLimits : PreservesLimits (Rσ) :=
  (adjσ).rightAdjoint_preservesLimits
local instance unitLineReadbackH0PushAdditive : (Rσ).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance unitLineReadbackH0PushColimits : PreservesFiniteColimits (Rσ) :=
  pushforwardAb_preservesFiniteColimits (iσ).base (iσ).isClosedEmbedding


variable (L : C.X.Modules)
local notation "Qσ" => complexLine C σ L
local notation "Fσ" => modAb (Qσ)

/-- The existing exact adjunction at Ext degree zero is the original sheaf
adjunction, on this original line coefficient. -/
private theorem unitLineH0Adjunction_mk₀
    (g : (Lσ).obj (A₀) ⟶ (Fσ)) :
    exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0 (Abelian.Ext.mk₀ g) =
      Abelian.Ext.mk₀ ((adjσ).homEquiv (A₀) (Fσ) g) := by
  apply Abelian.Ext.ext
  rw [exactAdjunctionExtAddEquiv_hom, Abelian.Ext.mk₀_hom, Abelian.Ext.mk₀_hom]
  let SG := (DerivedCategory.singleFunctor (Xσ) 0).map g
  let eR := ((Rσ).mapDerivedCategorySingleFunctor 0).hom
  let RD := (Rσ).mapDerivedCategory
  have hm := ShiftedHom.map_mk₀ (0 : ℤ) rfl SG RD
  dsimp only [ShiftedHom.map] at hm
  have hmt : RD.map (ShiftedHom.mk₀ (0 : ℤ) rfl SG) ≫
      (RD.commShiftIso (0 : ℤ)).hom.app
        ((DerivedCategory.singleFunctor (Xσ) 0).obj (Fσ)) ≫
      (eR.app (Fσ))⟦(0 : ℤ)⟧' =
      ShiftedHom.mk₀ (0 : ℤ) rfl (RD.map SG ≫ eR.app (Fσ)) := by
    rw [← Category.assoc, hm]
    simp only [ShiftedHom.mk₀, Category.assoc]
    rw [← (shiftFunctorZero' (DerivedCategory (Yσ)) (0 : ℤ) rfl).inv.naturality]
    rfl
  have hn := eR.naturality g
  dsimp only [Functor.comp_map] at hn
  simp only [Functor.map_comp, Category.assoc]
  change (exactAdjunctionOnDerived (adjσ)).unit.app
      ((DerivedCategory.singleFunctor (Yσ) 0).obj (A₀)) ≫
    RD.map (((Lσ).mapDerivedCategorySingleFunctor 0).hom.app (A₀)) ≫
      (RD.map (ShiftedHom.mk₀ (0 : ℤ) rfl SG) ≫
        (RD.commShiftIso (0 : ℤ)).hom.app
          ((DerivedCategory.singleFunctor (Xσ) 0).obj (Fσ)) ≫
        (eR.app (Fσ))⟦(0 : ℤ)⟧') = _
  rw [hmt]
  change _ = ShiftedHom.mk₀ (0 : ℤ) rfl
    ((DerivedCategory.singleFunctor (Yσ) 0).map ((adjσ).homEquiv (A₀) (Fσ) g))
  rw [show RD.map SG ≫ eR.app (Fσ) =
      eR.app ((Lσ).obj (A₀)) ≫
        (DerivedCategory.singleFunctor (Yσ) 0).map ((Rσ).map g) from hn]
  simp only [ShiftedHom.mk₀, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  simpa only [Category.assoc] using congrArg (fun v => v ≫
    (DerivedCategory.singleFunctor (Yσ) 0).map ((Rσ).map g) ≫
    (shiftFunctorZero' (DerivedCategory (Yσ)) (0 : ℤ) rfl).inv.app
      ((DerivedCategory.singleFunctor (Yσ) 0).obj ((Rσ).obj (Fσ))))
      (unitDerivedSingle% C σ)

/-- The existing free-Yoneda comparison preserves the original section.
Only the actual original i and the original line coefficient occur. -/
private theorem unitLineFreeYoneda_section
    (g : (Lσ).obj (A₀) ⟶ (Fσ)) :
    homEquivSections ⊤ (Fσ) ((pullbackFreeYonedaIso (iσ).base ⊤).inv ≫ g) =
      homEquivSections ⊤ ((Rσ).obj (Fσ)) ((adjσ).homEquiv (A₀) (Fσ) g) := by
  let e : (sectionsTypeFunctor ((Opens.map (iσ).base).obj ⊤)).CorepresentableBy
      ((Lσ).obj (A₀)) :=
    { homEquiv := fun {G} => ((adjσ).homEquiv (A₀) G).trans
        (homEquivSections ⊤ ((Rσ).obj G))
      homEquiv_comp := by
        intro F G φ ψ
        dsimp only [Equiv.trans_apply]
        rw [Adjunction.homEquiv_naturality_right]
        rfl }
  let e' := sectionsCorepresentable ((Opens.map (iσ).base).obj ⊤)
  change e'.homEquiv ((e.uniqueUpToIso e').inv ≫ g) = e.homEquiv g
  rw [e'.homEquiv_comp]
  change (sectionsTypeFunctor ((Opens.map (iσ).base).obj ⊤)).map g
    (e'.homEquiv (e'.homEquiv.symm (e.homEquiv (𝟙 ((Lσ).obj (A₀)))))) =
      e.homEquiv g
  rw [Equiv.apply_symm_apply, ← e.homEquiv_eq]

/-- The retained closed-embedding derived H0 comparison is exactly the
retained global-section comparison on the original line coefficient. -/
private theorem unitLineClosedH0_sections
    (x : (modAb (pushforward (iσ) (Qσ))).H' 0 ⊤) :
    H0AddEquiv (Fσ) ⊤
      (closedEmbedding_sheafH'_equiv (iσ).base (iσ).isClosedEmbedding
        (Fσ) 0 ⊤ x) =
    globalSectionsEquiv (iσ) (Qσ)
      (H0AddEquiv (modAb (pushforward (iσ) (Qσ))) ⊤ x) := by
  obtain ⟨f, rfl⟩ := Abelian.Ext.homEquiv₀.symm.surjective x
  let g := ((adjσ).homEquiv (A₀) (Fσ)).symm f
  have hg : (exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).symm
      (Abelian.Ext.mk₀ f) = Abelian.Ext.mk₀ g := by
    apply (exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).injective
    rw [AddEquiv.apply_symm_apply, unitLineH0Adjunction_mk₀]
    exact congrArg Abelian.Ext.mk₀ (((adjσ).homEquiv (A₀) (Fσ)).apply_symm_apply f).symm
  change H0AddEquiv (Fσ) ⊤
    ((Abelian.Ext.mk₀ (pullbackFreeYonedaIso (iσ).base ⊤).inv).comp
      ((exactAdjunctionExtAddEquiv (adjσ) (A₀) (Fσ) 0).symm
        (Abelian.Ext.mk₀ f)) (zero_add 0)) =
    H0AddEquiv ((Rσ).obj (Fσ)) ⊤ (Abelian.Ext.mk₀ f)
  rw [hg, Abelian.Ext.mk₀_comp_mk₀]
  change homEquivSections ⊤ (Fσ)
      (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀
        ((pullbackFreeYonedaIso (iσ).base ⊤).inv ≫ g))) =
    homEquivSections ⊤ ((Rσ).obj (Fσ))
      (Abelian.Ext.homEquiv₀ (Abelian.Ext.mk₀ f))
  simp only [← Abelian.Ext.homEquiv₀_symm_apply, Equiv.apply_symm_apply]
  rw [unitLineFreeYoneda_section]
  exact congrArg (homEquivSections ⊤ ((Rσ).obj (Fσ)))
    (((adjσ).homEquiv (A₀) (Fσ)).apply_symm_apply f)


end OriginalLineClosedReadback

/-- Reassociate, without replacing, the three factors of the original
cohomology transport into its original pushforward coefficient map. -/
private theorem unitDirectH0_coefficient (L : C.X.Modules)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) 0) :
    directToOriginalComplexH C σ L 0 x =
      closedEmbedding_sheafH'_equiv (complexFibreDirectIso C σ).hom.base
        (complexFibreDirectIso C σ).hom.isClosedEmbedding (modAb (complexLine C σ L)) 0 ⊤
        (H'map ((SheafOfModules.toSheaf _).map (unitDirectCoefficient% C σ L)) 0 ⊤ x) := by
  let i := (complexFibreDirectIso C σ).hom
  let a := ((Scheme.Modules.restrictFunctorIsoPullback i).app
    (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom
  let η := (Scheme.Modules.restrictAdjunction i).unit.app (directComplexLine C σ L)
  have hn := closedEmbedding_sheafH'_equiv_naturality i.base i.isClosedEmbedding
    ((SheafOfModules.toSheaf _).map a) 0 ⊤
    (H'map ((SheafOfModules.toSheaf _).map η) 0 ⊤ x)
  rw [← unitPushforwardAb% i a] at hn
  rw [unitDirectSingle% C σ L 0 x]
  change H'map ((SheafOfModules.toSheaf _).map a) 0 ⊤
      (closedImmersion_sheafH_equiv i ((directComplexLine C σ L).restrict i) 0
        (H'map ((SheafOfModules.toSheaf _).map η) 0 ⊤ x)) =
    closedEmbedding_sheafH'_equiv i.base i.isClosedEmbedding (modAb (complexLine C σ L)) 0 ⊤
      (H'map ((SheafOfModules.toSheaf _).map
        (η ≫ (Scheme.Modules.pushforward i).map a)) 0 ⊤ x)
  simpa only [Functor.map_comp, H'map_comp, closedImmersion_sheafH_equiv] using hn.symm

/-- The exact section value of the original arithmetic H0 map on 1 tensor x.
This is the same calculation as the unit case, not a new comparison. -/
theorem originalArithmeticPointH0_section (L : C.X.Modules)
    (hL : LocallyRankOne L) (x : HR (baseHom C.f) L 0) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    H0AddEquiv (modAb (complexLine C σ L)) ⊤
      (arithmeticPointH0 C σ L hL (1 ⊗ₜ[𝓞 K] x)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).unit.app L).app ⊤
      (H0AddEquiv (modAb L) ⊤ x) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  change H0AddEquiv (modAb (complexLine C σ L)) ⊤
    (directToOriginalComplexH C σ L 0
      (arithmeticComplexH0 C σ L hL (1 ⊗ₜ[𝓞 K] x))) = _
  rw [unitDirectH0_coefficient, unitLineClosedH0_sections]
  rw [H'map_apply, H0AddEquiv_comp_mk₀]
  rw [unitArithmeticComplexH0_section]
  have h := unitDirectSection% C σ L (H0AddEquiv (modAb L) ⊤ x)
  dsimp only [ArithCoh.ClosedImmersion.pushforward, directComplexLine,
    complexLineDirectBaseChangeIso, directComplexFibre, RelativeRectangle.first,
    Functor.id_obj, Functor.comp_obj, Scheme.Opens,
    AlgebraicGeometry.SheafedSpace.instTopologicalSpaceCarrierCarrier] at h ⊢
  exact h

/-- The original arithmetic unit is carried to the original pulled-back unit,
with the canonical pullback-unit inverse still present on the right. -/
theorem originalArithmeticPointH0_unit (C : LCIProjectiveFlatRelativeCurve K)
    (σ : K →+* ℂ) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticPointH0 C.toProjectiveFlatRelativeCurve σ
      (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)
      (1 ⊗ₜ[𝓞 K]
        ((H0AddEquiv (modAb (SheafOfModules.unit C.X.ringCatSheaf)) ⊤).symm
          (Scheme.Modules.unitSection (⊤ : C.X.Opens)))) =
      originalAdjunctionPointUnitH0 C σ := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  apply (H0AddEquiv (modAb (complexLine C.toProjectiveFlatRelativeCurve σ
    (SheafOfModules.unit C.X.ringCatSheaf))) ⊤).injective
  rw [originalArithmeticPointH0_section]
  change ((Scheme.Modules.pullbackPushforwardAdjunction
      (complexFibreι C.toProjectiveFlatRelativeCurve σ)).unit.app
        (SheafOfModules.unit C.X.ringCatSheaf)).app ⊤
      (H0AddEquiv (modAb (SheafOfModules.unit C.X.ringCatSheaf)) ⊤
        ((H0AddEquiv (modAb (SheafOfModules.unit C.X.ringCatSheaf)) ⊤).symm
          (Scheme.Modules.unitSection (⊤ : C.X.Opens)))) =
    H0AddEquiv (modAb (complexLine C.toProjectiveFlatRelativeCurve σ
      (SheafOfModules.unit C.X.ringCatSheaf))) ⊤
      ((H0AddEquiv (modAb (complexLine C.toProjectiveFlatRelativeCurve σ
        (SheafOfModules.unit C.X.ringCatSheaf))) ⊤).symm
        ((pullbackUnitIso' (complexFibreι C.toProjectiveFlatRelativeCurve σ)).inv.app ⊤
          (Scheme.Modules.unitSection
            (⊤ : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens))))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  change ((Scheme.Modules.pullbackPushforwardAdjunction
      (complexFibreι C.toProjectiveFlatRelativeCurve σ)).unit.app
        (SheafOfModules.unit C.X.ringCatSheaf)).app ⊤ (1 : Γ(C.X, ⊤)) =
    (pullbackUnitIso (complexFibreι C.toProjectiveFlatRelativeCurve σ)).inv.app ⊤
      (1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, ⊤))
  exact (pullbackUnitIso_inv_top_one (complexFibreι C.toProjectiveFlatRelativeCurve σ)).symm

end ArithCoh.Faltings.RiemannRochConstruction
