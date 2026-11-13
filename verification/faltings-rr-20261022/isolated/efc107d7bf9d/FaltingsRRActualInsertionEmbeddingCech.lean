import FaltingsOriginalTensorCechNaturality
import FaltingsOriginalImageGenericRows

/-! Exact existing original embedding-Cech naturality tail. Both proof bodies
are unchanged. The inherited 400000-heartbeat override is omitted so the
central 200000 cap remains in force. Private aliases use the original complete
owner and the accepted tensor-system owner; no comparison is reconstructed. -/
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
local macro "arithmeticOriginalSystemMap" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalSystemMap)
local macro "arithmeticRectangleSystemMap" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticRectangleSystemMap)
local macro "arithmeticIntersectionTensor_naturality" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticIntersectionTensor_naturality)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
section ExistingEmbeddingNaturality
variable {L L' : C.X.Modules} (u : L ⟶ L')
/-- Only the original off-degree concentrated-cochain branch. Naming the two
actual images fixes all arguments before reading their existing zero property. -/
private theorem arithmeticEmbeddingCechIso_offDegree
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (q : ℕ) (a : embeddingScalarRing)
    (c : (systemCechComplex
      (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))).X q)
    (I : Finset (Fin (C.dimension + 1))) (hI : I.card ≠ q + 1) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    (RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L'
      (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
      (arithmeticStandardOpens_quasicoherent C L' hL') ⊤
      (isAffineOpen_top embeddingBase) q
      (a ⊗ₜ[𝓞 K] (arithmeticOriginalSystemMap C u).concentrated (q + 1) c)).val I =
    (arithmeticRectangleSystemMap C σ u).app I
      ((RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L
        (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
        (arithmeticStandardOpens_quasicoherent C L hL) ⊤
        (isAffineOpen_top embeddingBase) q (a ⊗ₜ[𝓞 K] c)).val I) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let d' := RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L'
    (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
    (arithmeticStandardOpens_quasicoherent C L' hL') ⊤
    (isAffineOpen_top embeddingBase) q
    (a ⊗ₜ[𝓞 K] (arithmeticOriginalSystemMap C u).concentrated (q + 1) c)
  let d := RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L
    (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
    (arithmeticStandardOpens_quasicoherent C L hL) ⊤
    (isAffineOpen_top embeddingBase) q (a ⊗ₜ[𝓞 K] c)
  change d'.val I = (arithmeticRectangleSystemMap C σ u).app I (d.val I)
  have hl := d'.property I hI
  have hr := congrArg ((arithmeticRectangleSystemMap C σ u).app I) (d.property I hI)
  have hz := ((arithmeticRectangleSystemMap C σ u).app I).map_zero
  exact hl.trans (hr.trans hz).symm

set_option maxRecDepth 4096 in
private theorem arithmeticEmbeddingCechIso_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L') :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    ((ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (arithmeticOriginalSystemMap C u).complexMap ≫
        (arithmeticEmbeddingCechIso C σ L' hL').hom =
      (arithmeticEmbeddingCechIso C σ L hL).hom ≫
        (arithmeticRectangleSystemMap C σ u).complexMap := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a c =>
      apply Subtype.ext
      funext I
      by_cases hI : I.card = q + 1
      · have hne : I.Nonempty := Finset.card_pos.mp (by omega)
        change
          (RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L'
            (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
            (arithmeticStandardOpens_quasicoherent C L' hL') ⊤
            (isAffineOpen_top embeddingBase) q
            (a ⊗ₜ[𝓞 K] (arithmeticOriginalSystemMap C u).concentrated (q + 1) c)).val I =
          (arithmeticRectangleSystemMap C σ u).app I
            ((RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L
              (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
              (arithmeticStandardOpens_quasicoherent C L hL) ⊤
              (isAffineOpen_top embeddingBase) q (a ⊗ₜ[𝓞 K] c)).val I)
        rw [RelativeCech.cochainTensorEquiv_tmul_apply C.f (complexArithmeticBaseMap K σ) L'
          (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
          (arithmeticStandardOpens_quasicoherent C L' hL') ⊤ (isAffineOpen_top embeddingBase)
          q a ((arithmeticOriginalSystemMap C u).concentrated (q + 1) c) I hI,
          RelativeCech.cochainTensorEquiv_tmul_apply C.f (complexArithmeticBaseMap K σ) L
          (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
          (arithmeticStandardOpens_quasicoherent C L hL) ⊤ (isAffineOpen_top embeddingBase)
          q a c I hI]
        exact (arithmeticIntersectionTensor_naturality C σ u hL hL' I hne a (c.val I)).symm
      · change
          (RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L'
            (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
            (arithmeticStandardOpens_quasicoherent C L' hL') ⊤
            (isAffineOpen_top embeddingBase) q
            (a ⊗ₜ[𝓞 K] (arithmeticOriginalSystemMap C u).concentrated (q + 1) c)).val I =
          (arithmeticRectangleSystemMap C σ u).app I
            ((RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L
              (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
              (arithmeticStandardOpens_quasicoherent C L hL) ⊤
              (isAffineOpen_top embeddingBase) q (a ⊗ₜ[𝓞 K] c)).val I)
        exact arithmeticEmbeddingCechIso_offDegree C σ u hL hL' q a c I hI

  | add x y hx hy => simp only [map_add, hx, hy]


set_option maxRecDepth 4096 in
private theorem arithmeticEmbeddingCechHomologyIso_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (q : ℕ) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    (ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).map
        (HomologicalComplex.homologyMap (arithmeticOriginalSystemMap C u).complexMap q) ≫
      (arithmeticEmbeddingCechHomologyIso C σ L' hL' q).hom =
        (arithmeticEmbeddingCechHomologyIso C σ L hL q).hom ≫
          HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap q := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  letI := embeddingExtension_additive σ
  letI := embeddingExtension_preservesHomology σ
  let F := ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)
  have hpres := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat (𝓞 K)) (ComplexShape.up ℕ) q).map
      (arithmeticOriginalSystemMap C u).complexMap) F
  have hchain := congrArg (fun v => HomologicalComplex.homologyMap v q)
    (arithmeticEmbeddingCechIso_naturality C σ u hL hL')
  simp only [HomologicalComplex.homologyMap_comp] at hchain
  change F.map (HomologicalComplex.homologyMap (arithmeticOriginalSystemMap C u).complexMap q) ≫
      (((systemCechComplex (RelativeCech.curveSystem C.f L'
        (arithmeticStandardOpens C))).sc q).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L' hL').hom q =
      (((systemCechComplex (RelativeCech.curveSystem C.f L
        (arithmeticStandardOpens C))).sc q).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap (arithmeticEmbeddingCechIso C σ L hL).hom q ≫
          HomologicalComplex.homologyMap (arithmeticRectangleSystemMap C σ u).complexMap q
  rw [← Category.assoc]
  erw [hpres]
  rw [Category.assoc]
  exact congrArg (fun v =>
    (((systemCechComplex (RelativeCech.curveSystem C.f L
      (arithmeticStandardOpens C))).sc q).mapHomologyIso F).inv ≫ v) hchain

end ExistingEmbeddingNaturality

/-- The original scalar-extended Cech inclusion square, in both needed degrees
and without a kappa or connecting-map assumption. -/
private theorem actualEmbeddingCechHomologyIso_inclusion
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (q : ℕ) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    (ModuleCat.extendScalars (algebraMap (𝓞 K) embeddingScalarRing)).map
      (HomologicalComplex.homologyMap
        (arithmeticOriginalSystemMap C (insertionSequence E.ι N).f).complexMap q) ≫
      (arithmeticEmbeddingCechHomologyIso C σ N hN q).hom =
    (arithmeticEmbeddingCechHomologyIso C σ (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) q).hom ≫
      HomologicalComplex.homologyMap
        (arithmeticRectangleSystemMap C σ (insertionSequence E.ι N).f).complexMap q := by
  exact arithmeticEmbeddingCechHomologyIso_naturality C σ (insertionSequence E.ι N).f
    (locallyRankOne_twistDown E.ι N E.cartier hN) hN q

#print axioms arithmeticEmbeddingCechIso_offDegree
#print axioms actualEmbeddingCechHomologyIso_inclusion
end ArithCoh.Faltings.RiemannRochConstruction
