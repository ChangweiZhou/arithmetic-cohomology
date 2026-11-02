import FaltingsRRActualHaarChiIsoArrowCohomology
import RequestProject.Archimedean.ComplexLineCohomologyFinite
import RequestProject.Faltings.OriginalHaarPointFrames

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

local macro "actualIsoEmbeddingH0_naturality" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHaarChiIsoArrowPrefix
    `ArithCoh.Faltings.RiemannRochConstruction.actualIsoEmbeddingH0_naturality)

local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ N) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ N)
    (pullback_locallyRankOne (complexFibreι C σ) N hN) q
local instance (q : ℕ) : FiniteDimensional ℂ (pointH C σ (complexLine C σ M) q) :=
  complexFibre_line_cohomology_finite C σ (complexLine C σ M)
    (pullback_locallyRankOne (complexFibreι C σ) M hM) q

/-- The actual double scalar extension used by the Haar frame, not a newly
chosen base-change comparison. -/
private theorem actualIsoScalarExtension_naturality (q : Fin 2) :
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
  · change arithmeticPointH0 C σ M hM
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) M 0) (((fA 0).baseChange K).baseChange ℂ x)) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 0
        (arithmeticPointH0 C σ N hN
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) N 0) x))
    rw [LinearMap.baseChange_baseChange]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 0) x))
      (actualIsoPointH0_naturality C N M hN hM u σ)
  · change arithmeticPointH1 C σ M hM
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
          (HR (baseHom C.f) M 1) (((fA 1).baseChange K).baseChange ℂ x)) =
      cohomologyLinearMap φσ ((Scheme.Modules.pullback (complexFibreι C σ)).map u) 1
        (arithmeticPointH1 C σ N hN
          (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
            (HR (baseHom C.f) N 1) x))
    rw [LinearMap.baseChange_baseChange]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact congrArg (fun f => f
      (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ
        (HR (baseHom C.f) N 1) x))
      (actualIsoPointH1_naturality C N M hN hM u σ)

end ArrowNaturality

end ArithCoh.Faltings.RiemannRochConstruction
