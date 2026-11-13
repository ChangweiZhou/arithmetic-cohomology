import FaltingsOriginalTensorCechNaturality

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SerreLambda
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
local macro "arithmeticIntersectionTensor_naturality" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalTensorCechNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticIntersectionTensor_naturality)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- One named value of the original concentrated tensor comparison. The
map, pure tensor, affine proof and coefficient instances are exactly the
existing ones; this prevents re-elaboration of a second copy at .property. -/
private def arithmeticPositiveTensorImage
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    ArithCoh.PNSerre.concentratedCochains
      (RelativeCech.rectangleSystem C.f (complexArithmeticBaseMap K σ) L
        (arithmeticStandardOpens C) ⊤) (n+1) := by
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra (⊤ : Scheme.Opens embeddingBase)
  let cc : ArithCoh.PNSerre.concentratedCochains
      (RelativeCech.curveSystem C.f L (arithmeticStandardOpens C)) (n+1) :=
    ⟨toCoch (arithmeticStandardOpens C) (n+1) c,
      toCoch_conc (arithmeticStandardOpens C) (n+1) c⟩
  exact RelativeCech.cochainTensorEquiv C.f (complexArithmeticBaseMap K σ) L
    (arithmeticStandardOpens C) (arithmeticStandardOpens_affine C)
    (arithmeticStandardOpens_quasicoherent C L hL) ⊤
    (isAffineOpen_top embeddingBase) n (a ⊗ₜ[𝓞 K] cc)

private def arithmeticPositiveTensorCochain
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    (sys (modAb (directComplexLine C σ L))
      (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤)).Cochain :=
  (arithmeticPositiveTensorImage C σ L hL n a c).val

private theorem arithmeticPositiveTensorCochain_conc
    (L : C.X.Modules) (hL : LocallyRankOne L) (n : ℕ)
    (a : embeddingScalarRing) (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) (n+1) ⟶ modAb L) :
    (sys (modAb (directComplexLine C σ L))
      (RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
        (arithmeticStandardOpens C) ⊤)).Conc (n+1)
      (arithmeticPositiveTensorCochain C σ L hL n a c) := by
  intro I hI
  exact (arithmeticPositiveTensorImage C σ L hL n a c).property I hI

#print axioms arithmeticPositiveTensorImage
#print axioms arithmeticPositiveTensorCochain_conc
end ArithCoh.Faltings.RiemannRochConstruction
