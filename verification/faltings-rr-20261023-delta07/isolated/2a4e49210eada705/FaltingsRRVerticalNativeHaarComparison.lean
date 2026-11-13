import FaltingsRRVerticalHaarScalarNaturalityReceiver

/-! exact fixed-native-head application.
This uses the original row, original arithmeticPoint maps, the specific existing
native/fixed/unit iso, and the actual finite norm-list tail. No arbitrary norm
family, isometry or RR recurrence is a premise. The final fixed-list native/fixed
arithmetic carrier comparison and the canonical/local-intersection readbacks are
not asserted by the head arithmetic equality below. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Faltings.Calculus
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct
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
local macro "headLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headFiniteNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "headUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section NativeComparison
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (headLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "v" => (headLines% actualRRVerticalPlace) C p hp
local notation "hx" => (headLines% actualRRVerticalPlace_image) C p hp
local notation "A" => N
local notation "hA" => hN
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx N hN
local notation "u" => (directVerticalOriginalRow C hregular hdim p v hx N hN).f
local notation "fA" q:arg => (headIndex% verticalF) C hregular hdim p v hx N hN q
local notation "uσ" => (Scheme.Modules.pullback
  (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))).map u
local notation "φσ" => baseHom (complexFibreMap C σ)

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.:"
  err.flush

local instance : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.:"
  err.flush


local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.(q"
  err.flush

local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ N)
    (pullback_locallyRankOne (complexFibreι C σ) N hN) q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.(q"
  err.flush

local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ M) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ M)
    (pullback_locallyRankOne (complexFibreι C σ) M hM) q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadScalarExtension_naturality"
  err.flush


/-- The actual double scalar extension used by the Haar frame, not a newly
chosen base-change comparison. -/
private theorem verticalHeadScalarExtension_naturality (q : Fin 2) :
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
  · dsimp only
    exact verticalHeadScalarExtension_naturality_zero C σ N hN M hM
      (fA 0)
      (cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 0)
      (verticalHeadPointH0_naturality C hregular hdim p hp N hN σ) x
  · dsimp only
    exact verticalHeadScalarExtension_naturality_one C σ N hN M hM
      (fA 1)
      (cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 1)
      (verticalHeadPointH1_naturality C hregular hdim p hp N hN σ) x

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadHaarPointMap_eq"
  err.flush


/-- The original Haar cohomology map is literally the original pulled-back
native row arrow in both degrees. No degreewise L2 metric is invoked. -/
theorem verticalHeadHaarPointMap_eq (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalVerticalHaarPointMap C hregular hdim p v hx N hN σ q).toLinearMap =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) q := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext x
  change originalHaarPointScalarExtension C M hM σ q
      (((fA q).baseChange K).baseChange ℂ
        ((originalHaarPointScalarExtension C N hN σ q).symm x)) = _
  simpa only [LinearEquiv.apply_symm_apply] using
    verticalHeadScalarExtension_naturality C hregular hdim p hp N hN σ q
      ((originalHaarPointScalarExtension C N hN σ q).symm x)

open ArithCoh.FiniteHermitian

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadTopTransport_symm"
  err.flush


/-- Only the inverse law of existing exterior transport, evaluated on its
existing finite basis; no new determinant construction. -/
private theorem verticalHeadTopTransport_symm
    {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (e : X ≃ₗ[ℂ] Y) :
    topExteriorTransport e.symm = (topExteriorTransport e).symm := by
  apply LinearEquiv.toLinearMap_injective
  apply detExterior_linearMap_ext (Module.finBasis ℂ Y)
  change topExteriorTransport e.symm (topDetVector (Module.finBasis ℂ Y)) =
    (topExteriorTransport e).symm (topDetVector (Module.finBasis ℂ Y))
  apply (topExteriorTransport e).injective
  rw [LinearEquiv.apply_symm_apply, topExteriorTransport_topDetVector,
    topExteriorTransport_topDetVector]
  have hb : ((Module.finBasis ℂ Y).map e.symm).map e = Module.finBasis ℂ Y := by
    ext i
    simp only [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [hb]

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadCohomologyTransport_symm"
  err.flush


private theorem verticalHeadCohomologyTransport_symm
    {X0 X1 Y0 Y1 : Type}
    [AddCommGroup X0] [Module ℂ X0] [FiniteDimensional ℂ X0]
    [AddCommGroup X1] [Module ℂ X1] [FiniteDimensional ℂ X1]
    [AddCommGroup Y0] [Module ℂ Y0] [FiniteDimensional ℂ Y0]
    [AddCommGroup Y1] [Module ℂ Y1] [FiniteDimensional ℂ Y1]
    (e0 : X0 ≃ₗ[ℂ] Y0) (e1 : X1 ≃ₗ[ℂ] Y1) :
    (cohomologyExteriorTransport e0 e1).symm =
      cohomologyExteriorTransport e0.symm e1.symm := by
  simp only [cohomologyExteriorTransport, TensorProduct.congr_symm,
    LinearEquiv.dualMap_symm, verticalHeadTopTransport_symm,
    LinearEquiv.symm_symm]

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedHeadIncrement.verticalHeadHaarPointLambda_inverse_unit"
  err.flush


/-- The requested SAME native-to-fixed tensor/unit map is exactly inverse
to the original Haar determinant arrow, including inverse-dual H1. -/
theorem verticalHeadHaarPointLambda_inverse_unit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalVerticalHaarPointLambda C hregular hdim p v hx N hN σ).symm =
      determinantEquiv φσ (verticalNativePositiveComplexIso C hregular hdim p hp N hN σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) 0) :=
    complexFibre_line_cohomology_finite C σ (complexLine C σ N)
      (pullback_locallyRankOne (complexFibreι C σ) N hN) 0
  letI : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) 1) :=
    complexFibre_line_cohomology_finite C σ (complexLine C σ N)
      (pullback_locallyRankOne (complexFibreι C σ) N hN) 1
  letI : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) (Fin.val (0 : Fin 2))) :=
    complexFibre_line_cohomology_finite C σ (complexLine C σ N)
      (pullback_locallyRankOne (complexFibreι C σ) N hN) (Fin.val (0 : Fin 2))
  letI : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) (Fin.val (1 : Fin 2))) :=
    complexFibre_line_cohomology_finite C σ (complexLine C σ N)
      (pullback_locallyRankOne (complexFibreι C σ) N hN) (Fin.val (1 : Fin 2))
  let U := verticalNativePositiveComplexIso C hregular hdim p hp N hN σ
  have hu : (Scheme.Modules.pullback (complexFibreι C σ)).map u = U.inv := by
    apply (cancel_mono U.hom).1
    exact (verticalNativePositiveComplexIso_row C hregular hdim p hp N hN σ).trans
      U.inv_hom_id.symm
  have he (q : Fin 2) :
      originalVerticalHaarPointMap C hregular hdim p v hx N hN σ q =
        (cohomologyEquiv φσ U q).symm := by
    apply LinearEquiv.toLinearMap_injective
    rw [verticalHeadHaarPointMap_eq C hregular hdim p hp N hN σ q, hu]
    rfl
  change (cohomologyExteriorTransport
    (originalVerticalHaarPointMap C hregular hdim p v hx N hN σ 0)
    (originalVerticalHaarPointMap C hregular hdim p v hx N hN σ 1)).symm = _
  rw [he 0, he 1, verticalHeadCohomologyTransport_symm,
    LinearEquiv.symm_symm, LinearEquiv.symm_symm]
  exact cohomologyExteriorTransport_eq_determinantEquiv φσ U

end NativeComparison

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadScalarExtension_naturality
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointMap_eq
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadTopTransport_symm
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadCohomologyTransport_symm
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointLambda_inverse_unit
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadScalarExtension_naturality,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointMap_eq,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadTopTransport_symm,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadCohomologyTransport_symm,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalHeadHaarPointLambda_inverse_unit] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "EXACT NATIVE HAAR DECLARATION SLICE AUDIT COMPLETE"
