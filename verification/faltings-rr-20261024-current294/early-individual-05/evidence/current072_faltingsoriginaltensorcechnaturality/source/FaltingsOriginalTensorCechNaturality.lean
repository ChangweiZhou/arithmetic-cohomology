import FaltingsRiemannRochBaseChange

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.CechRes CategoryTheory.Abelian
open scoped TensorProduct

local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_affine" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine)
local macro "embeddingScalarRing" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing)
local macro "embeddingBase" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingBase)

local macro "arithmeticStandardOpens_quasicoherent" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_quasicoherent)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {L L' : C.X.Modules} (u : L ⟶ L')

/- Narrow application cache: the following two original system maps and two
naturality bodies are verbatim from the original source. The existing accepted
arithmetic chain comparison and affine/quasicoherence owner are imported, not
reproved. Only the inherited larger heartbeat override is omitted. -/

private def arithmeticOriginalSystemMap :
    CechSystemMap (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C))
      (RelativeCech.curveSystem C.f L' (arithmeticStandardOpens C)) where
  app I := by
    letI := C.f.sectionsAlgebra ((arithmeticStandardOpens C).O I)
    letI : Module (𝓞 K) Γ(L, (arithmeticStandardOpens C).O I) :=
      Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I))
    letI : Module (𝓞 K) Γ(L', (arithmeticStandardOpens C).O I) :=
      Module.compHom _ (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I))
    exact
      { toFun := u.app ((arithmeticStandardOpens C).O I)
        map_add' := map_add _
        map_smul' := fun r x =>
          (u.val.app (op ((arithmeticStandardOpens C).O I))).hom.map_smul
            (algebraMap (𝓞 K) Γ(C.X, (arithmeticStandardOpens C).O I) r) x }
  naturality h x := by
    exact congrArg (fun v => v x) (u.mapPresheaf.naturality
      (homOfLE ((arithmeticStandardOpens C).anti h)).op)

private def arithmeticRectangleSystemMap :
    CechSystemMap
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
        L (arithmeticStandardOpens C) ⊤)
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ)
        L' (arithmeticStandardOpens C) ⊤) where
  app I := by
    let U := RelativeRectangle.rectangle C.f (complexArithmeticBaseMap K σ)
      ((arithmeticStandardOpens C).O I) ⊤
    let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
    let a := (p.appLE ⊤ U inf_le_right).hom
    letI : Module embeddingScalarRing Γ(RelativeRectangle.coefficient C.f
      (complexArithmeticBaseMap K σ) L, U) := Module.compHom _ a
    letI : Module embeddingScalarRing Γ(RelativeRectangle.coefficient C.f
      (complexArithmeticBaseMap K σ) L', U) := Module.compHom _ a
    exact
      { toFun := ((Scheme.Modules.pullback
          (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u).app U
        map_add' := map_add _
        map_smul' := fun r x =>
          (((Scheme.Modules.pullback
            (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u).val.app (op U)).hom.map_smul
              (a r) x }
  naturality h x := by
    exact congrArg (fun v => v x)
      (((Scheme.Modules.pullback
        (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u).mapPresheaf.naturality
        (homOfLE (inf_le_inf
          ((RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)).preimage_mono
            ((arithmeticStandardOpens C).anti h)) le_rfl)).op)

set_option maxRecDepth 4096 in
private theorem arithmeticIntersectionTensor_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (I : Finset (Fin (C.dimension + 1))) (hI : I.Nonempty)
    (a : embeddingScalarRing)
    (x : (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C)).M I) :
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
    (arithmeticRectangleSystemMap C σ u).app I
      (RelativeCech.intersectionTensorEquiv C.f (complexArithmeticBaseMap K σ) L
        (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
        (arithmeticStandardOpens_quasicoherent C L hL) ⊤
        (isAffineOpen_top embeddingBase) I hI (a ⊗ₜ[𝓞 K] x)) =
      RelativeCech.intersectionTensorEquiv C.f (complexArithmeticBaseMap K σ) L'
        (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
        (arithmeticStandardOpens_quasicoherent C L' hL') ⊤
        (isAffineOpen_top embeddingBase) I hI
        (a ⊗ₜ[𝓞 K] (arithmeticOriginalSystemMap C u).app I x) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let U := (arithmeticStandardOpens C).O I
  let i := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
  let U' := RelativeRectangle.rectangle C.f (complexArithmeticBaseMap K σ) U ⊤
  let v := (Scheme.Modules.pullback i).map u
  letI := C.f.sectionsAlgebra U
  letI : Module (𝓞 K) Γ(L,U) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X,U))
  letI : Module (𝓞 K) Γ(L',U) := Module.compHom _ (algebraMap (𝓞 K) Γ(C.X,U))
  letI := arithmeticStandardOpens_quasicoherent C L hL I hI
  letI := arithmeticStandardOpens_quasicoherent C L' hL' I hI
  dsimp only [RelativeCech.intersectionTensorEquiv]
  erw [RelativeRectangle.tensorModuleEquiv_tmul C.f (complexArithmeticBaseMap K σ)
      L U (arithmeticStandardOpens_affine C I hI) ⊤ (isAffineOpen_top embeddingBase) a x,
    RelativeRectangle.tensorModuleEquiv_tmul C.f (complexArithmeticBaseMap K σ)
      L' U (arithmeticStandardOpens_affine C I hI) ⊤ (isAffineOpen_top embeddingBase) a
      ((arithmeticOriginalSystemMap C u).app I x)]
  change v.app U' (_ • _) = _ • _
  rw [Scheme.Modules.Hom.app_smul]
  congr 1
  have hunit := congrArg (fun z => z.app U x)
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.naturality u)
  dsimp only [Functor.id_map, Functor.comp_map] at hunit
  have hres := congrArg
    (fun z => z (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).app U x))
    (v.mapPresheaf.naturality (homOfLE (show U' ≤ i ⁻¹ᵁ U from inf_le_left)).op)
  exact hres.trans (congrArg
    ((RelativeRectangle.coefficient C.f (complexArithmeticBaseMap K σ) L').presheaf.map
      (homOfLE (show U' ≤ i ⁻¹ᵁ U from inf_le_left)).op) hunit.symm)


#print axioms arithmeticIntersectionTensor_naturality
end ArithCoh.Faltings.RiemannRochConstruction
