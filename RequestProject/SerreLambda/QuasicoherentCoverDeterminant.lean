module

public import RequestProject.SerreLambda.IntegralCoverDeterminant
public import RequestProject.SerreLambda.CechRefinementHomotopy
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent

/-! Actual refinement transport for quasicoherent sheaves on arbitrary finite
affine covers. No whole-chart trivialization is assumed for the anchor cover.
The refinement map is the original restriction map on sections and cocycles. -/

@[expose] public section
noncomputable section
universe u v

namespace ArithCoh.SerreLambda
open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.ProjectiveFiniteness

variable {X : Scheme.{u}} (L : X.Modules) [L.IsQuasicoherent]

/-- Actual sheaf H¹ computed on an arbitrary finite affine cover; affine
acyclicity follows from quasicoherence, not a chosen free line frame. -/
def quasicoherentCoverH1Equiv (𝔘 : FiniteAffineCover X) :
    TwoTermH1 (cechComplex L 𝔘) ≃+ (modAb L).H' 1 ⊤ :=
  (cokerIntEquiv _).trans
    (cechH1_equiv_sheafH1 (X := X.toTopCat) (F := modAb L) 𝔘.le_top' 𝔘.top_le
      (fun i => affine_Hq_subsingleton_of_isQuasicoherent L (𝔘.isAffine i) 1 zero_lt_one))

theorem quasicoherentCechRefine_isQuasiIso {𝔘 𝔙 : FiniteAffineCover X}
    (τ : 𝔙.ι → 𝔘.ι) (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j)) :
    IsQuasiIso (cechRefine (L := L) τ hτ) := by
  constructor
  · have key : ∀ s, (cechRefine (L := L) τ hτ).H0map
        ((cechComplex_H0_sheaf L 𝔘).symm s) = (cechComplex_H0_sheaf L 𝔙).symm s := by
      intro s
      apply Subtype.ext
      change refine0 (X := X.toTopCat) τ hτ (modAb L)
        (toCechH0 (F := modAb L) 𝔘.le_top' _ : _) =
          (toCechH0 (F := modAb L) 𝔙.le_top' _ : _)
      exact refine0_toCechH0 (X := X.toTopCat) 𝔘.le_top' 𝔙.le_top' τ hτ _
    have h : ((cechRefine (L := L) τ hτ).H0map : _ → _) =
        (cechComplex_H0_sheaf L 𝔙).symm ∘ (cechComplex_H0_sheaf L 𝔘) := by
      funext x
      have hx := key (cechComplex_H0_sheaf L 𝔘 x)
      rw [AddEquiv.symm_apply_apply] at hx
      exact hx
    rw [h]
    exact (cechComplex_H0_sheaf L 𝔙).symm.bijective.comp
      (cechComplex_H0_sheaf L 𝔘).bijective
  · have key : ∀ x, quasicoherentCoverH1Equiv L 𝔙
        ((cechRefine (L := L) τ hτ).H1map x) = quasicoherentCoverH1Equiv L 𝔘 x := by
      intro x
      induction x using Submodule.Quotient.induction_on with | _ z =>
      exact cechH1_equiv_sheafH1_refine (X := X.toTopCat) (F := modAb L)
        𝔘.le_top' 𝔘.top_le 𝔙.le_top' 𝔙.top_le τ hτ
        (fun i => affine_Hq_subsingleton_of_isQuasicoherent L (𝔘.isAffine i) 1 zero_lt_one)
        (fun j => affine_Hq_subsingleton_of_isQuasicoherent L (𝔙.isAffine j) 1 zero_lt_one)
        (QuotientAddGroup.mk z)
    have h : ((cechRefine (L := L) τ hτ).H1map : _ → _) =
        (quasicoherentCoverH1Equiv L 𝔙).symm ∘ (quasicoherentCoverH1Equiv L 𝔘) := by
      funext x
      rw [Function.comp_apply, ← key, AddEquiv.symm_apply_apply]
    rw [h]
    exact (quasicoherentCoverH1Equiv L 𝔙).symm.bijective.comp
      (quasicoherentCoverH1Equiv L 𝔘).bijective

variable {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- This is the same actual refinement, with its original base-ring action. -/
theorem quasicoherentCechRefineR_isQuasiIso {𝔘 𝔙 : FiniteAffineCover X}
    (τ : 𝔙.ι → 𝔘.ι) (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j)) :
    IsQuasiIso (cechRefineR φ τ hτ (L := L)) :=
  (TwoTermHom.isQuasiIso_restrictZ_iff _).1
    (quasicoherentCechRefine_isQuasiIso L τ hτ)

variable {K : Type v} [Field K] [Algebra R K] [FaithfulSMul R K]
  {𝔘 𝔙 : FiniteAffineCover X}
  (M : FiniteProjectiveModel R (cechComplexR φ L 𝔘))
  (N : FiniteProjectiveModel R (cechComplexR φ L 𝔙))
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)

def quasicoherentCoverDeterminant
    (τ : 𝔙.ι → 𝔘.ι) (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j)) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  modelDeterminantAlong M N p0 p1 q0 q1 (cechRefineR φ τ hτ)
    (quasicoherentCechRefineR_isQuasiIso L φ τ hτ)

/-- Refinement indices do not change the actual integral line comparison.
The proof uses the literal cocycle homotopy, so torsion is retained. -/
theorem quasicoherentCoverDeterminant_index_independent
    (τ σ : 𝔙.ι → 𝔘.ι)
    (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j)) (hσ : ∀ j, 𝔙.U j ≤ 𝔘.U (σ j)) :
    quasicoherentCoverDeterminant L φ M N p0 p1 q0 q1 τ hτ =
      quasicoherentCoverDeterminant L φ M N p0 p1 q0 q1 σ hσ :=
  modelDeterminantAlong_homotopic M N p0 p1 q0 q1
    (coverRefinementHomotopy φ τ σ hτ hσ)
    (quasicoherentCechRefineR_isQuasiIso L φ τ hτ)
    (quasicoherentCechRefineR_isQuasiIso L φ σ hσ)

/-- A genuine common refinement of two finite affine covers. -/
def affineCommonRefinement [X.IsSeparated] (𝔘 𝔙 : FiniteAffineCover X) :
    FiniteAffineCover X where
  ι := 𝔘.ι × 𝔙.ι
  U ij := 𝔘.U ij.1 ⊓ 𝔙.U ij.2
  isAffine ij := isAffineOpen_inf_of_isSeparated (𝔘.isAffine ij.1) (𝔙.isAffine ij.2)
  covers := by simp only [iSup_prod, ← inf_iSup_eq, 𝔙.covers, inf_top_eq, 𝔘.covers]

end ArithCoh.SerreLambda
