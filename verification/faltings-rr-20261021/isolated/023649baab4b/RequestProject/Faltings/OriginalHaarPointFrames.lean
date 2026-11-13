import RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
import FaltingsImageDensityFrames
import FaltingsImageRowBaseChange
import FaltingsOriginalImageGeneratorCongruence

/-! The literal scalar-extension maps and frames already used by arithmetic χ.
Only the existing cancelBaseChange and arithmeticPointH0/H1 are composed.
H0 followed by inverse-dual H1 is unchanged, so this frame transport introduces
no block permutation. Original insertion-arrow and support-norm compatibility
are separate applications, not hypotheses of this file. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.Archimedean ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct Classical
local macro "haarFrameCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "haarFrameDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "unfoldHaarPointVolume" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    `ArithCoh.Faltings.RiemannRochConstruction.originalPointVolumeElement)
  `(tactic| unfold $id:ident)
local macro "closeHaarFrameProofOwner" : tactic => do
  let owner := Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsOriginalImageGeneratorCongruence `originalImageProofOwnerHEq)
  `(tactic| run_tac Lean.Elab.Tactic.withMainContext do
    let he ← Lean.Meta.getFVarFromUserName `he
    let ht ← Lean.Meta.whnf (← Lean.Meta.inferType he)
    let goal ← Lean.Elab.Tactic.getMainGoal
    let target ← Lean.Meta.whnf (← goal.getType)
    let ha := ht.getAppArgs
    let ga := target.getAppArgs
    unless ha.size == 3 && ga.size == 3 do
      throwError "Expected the two exact equality propositions"
    let aliases := #[``ArithCoh.Archimedean.ComplexPointInsertion.CohomologyLine,
      ``ArithCoh.Archimedean.ComplexPointInsertion.pointLambda,
      ``ArithCoh.Archimedean.ComplexPointInsertion.TopExterior,
      ``ArithCoh.FiniteHermitian.DetLine]
    let hc ← Lean.Meta.deltaExpand ha[0]! aliases.contains
    let gc ← Lean.Meta.deltaExpand ga[0]! aliases.contains
    let ht' := Lean.mkAppN ht.getAppFn #[hc, ha[1]!, ha[2]!]
    let gt' := Lean.mkAppN target.getAppFn #[gc, ga[1]!, ga[2]!]
    let hh ← ($owner:ident ht' gt').run' {}
    let hh ← Lean.Meta.mkEqOfHEq hh (check := false)
    goal.assign <| Lean.mkApp4 (Lean.mkConst ``Eq.mp [Lean.Level.zero])
      ht target hh he)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)

/-- This is exactly the composition occurring in the checked χ frame. -/
def originalHaarPointScalarExtension (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[𝓞 K] HR (baseHom C.f) L q)) ≃ₗ[ℂ]
      pointH C σ (complexLine C σ L) q := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : (ℂ ⊗[𝓞 K] HR (baseHom C.f) L q) ≃ₗ[ℂ]
      pointH C σ (complexLine C σ L) q := by
    refine Fin.cases (motive := fun j : Fin 2 =>
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) L j) ≃ₗ[ℂ]
        pointH C σ (complexLine C σ L) j)
      (arithmeticPointH0 C σ L hL) (fun j => ?_) q
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact arithmeticPointH1 C σ L hL
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange
    (𝓞 K) K ℂ ℂ (HR (baseHom C.f) L q)).trans e

/-- The only reindexing is equality of finite lengths, not a new frame. -/
theorem originalHaarPointTopBasis_eq (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (haarFrameDensity% originalHRPointTopBasis) C L hL σ q =
      imageDensityBaseChangedBasis
        ((haarFrameCoordinates% originalHRBasis) C L hL q)
        (originalHaarPointScalarExtension C L hL σ q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

/-- The same generic frame, before the actual original cohomology comparison. -/
def originalHaarComplexTopBasis (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Basis (Fin (Module.finrank ℂ (ℂ ⊗[K] (K ⊗[𝓞 K] HR (baseHom C.f) L q)))) ℂ
      (ℂ ⊗[K] (K ⊗[𝓞 K] HR (baseHom C.f) L q)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (((haarFrameCoordinates% originalHRBasis) C L hL q).baseChange ℂ).reindex
    (finCongr (basisLength_eq_finrank
      (((haarFrameCoordinates% originalHRBasis) C L hL q).baseChange ℂ)))

theorem originalHaarPointTopBasis_transport (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    imageDensityTransportedBasis (originalHaarPointScalarExtension C L hL σ q)
        (originalHaarComplexTopBasis C L hL σ q) =
      (haarFrameDensity% originalHRPointTopBasis) C L hL σ q := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalHaarPointTopBasis_eq]
  apply DFunLike.ext
  intro i
  simp only [imageDensityTransportedBasis, imageDensityBaseChangedBasis,
    originalHaarComplexTopBasis, Basis.reindex_apply, Basis.map_apply]
  apply congrArg (originalHaarPointScalarExtension C L hL σ q)
  apply congrArg (((haarFrameCoordinates% originalHRBasis) C L hL q).baseChange ℂ)
  apply Fin.ext
  rfl

/-- Literal determinant transport, preserving the inverse-dual H1 factor. -/
def originalHaarPointLambdaScalarExtension :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  cohomologyExteriorTransport (originalHaarPointScalarExtension C L hL σ 0)
    (originalHaarPointScalarExtension C L hL σ 1)

/-- The single frame application needed by the original image-insertion norm
law. Neither a scalar-adjusted determinant map nor a metric square is supplied. -/
theorem originalHaarPointLambdaScalarExtension_volume :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalHaarPointLambdaScalarExtension C L hL σ
        (detLineVector (originalHaarComplexTopBasis C L hL σ 0)
          (originalHaarComplexTopBasis C L hL σ 1)) =
      (haarFrameDensity% originalPointVolumeElement) C L hL σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := imageDensity_cohomologyTransport_vector.{0, 0, 0, 0}
    (originalHaarPointScalarExtension C L hL σ 0)
    (originalHaarPointScalarExtension C L hL σ 1)
    (originalHaarComplexTopBasis C L hL σ 0)
    (originalHaarComplexTopBasis C L hL σ 1)
  have h0 := originalHaarPointTopBasis_transport C L hL σ 0
  have h1 := originalHaarPointTopBasis_transport C L hL σ 1
  let pair :
      Basis (Fin (Module.finrank ℂ (pointH C σ (complexLine C σ L) 0))) ℂ
        (pointH C σ (complexLine C σ L) 0) →
      Basis (Fin (Module.finrank ℂ (pointH C σ (complexLine C σ L) 1))) ℂ
        (pointH C σ (complexLine C σ L) 1) →
      pointLambda C σ (complexLine C σ L) := fun a b => detLineVector.{0, 0} a b
  have hv := congrArg₂ pair h0 h1
  refine Eq.trans (b := pair
    (imageDensityTransportedBasis (originalHaarPointScalarExtension C L hL σ 0)
      (originalHaarComplexTopBasis C L hL σ 0))
    (imageDensityTransportedBasis (originalHaarPointScalarExtension C L hL σ 1)
      (originalHaarComplexTopBasis C L hL σ 1))) ?_ ?_
  · have he := h
    dsimp only [pair, originalHaarPointLambdaScalarExtension]
    simp only [Fin.val_zero, Fin.val_one] at he ⊢
    closeHaarFrameProofOwner
  · have he := hv
    dsimp only [pair] at he ⊢
    unfoldHaarPointVolume
    simp only [Fin.val_zero, Fin.val_one] at he ⊢
    closeHaarFrameProofOwner

#print axioms originalHaarPointTopBasis_eq
#print axioms originalHaarPointTopBasis_transport
#print axioms originalHaarPointLambdaScalarExtension_volume
end ArithCoh.Faltings.RiemannRochConstruction
