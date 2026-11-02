import RequestProject.Faltings.OriginalSupportedQuotientFlagIdealHaar
import Mathlib.LinearAlgebra.Span.TensorProduct

/-! The rank-one frame for the actual flag ideal is induced by its literal
inclusion in K. It is normalized to coordinate 1, so the checked ideal Haar
formula and the exact-row determinant formula use identical coordinates. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct nonZeroDivisors Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private theorem originalQuotientFlagIdeal_span
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    Submodule.span K (originalQuotientFlagIdeal C E N hN i : Set K) = ⊤ := by
  obtain ⟨a, ha, hane⟩ :=
    (Submodule.ne_bot_iff _).mp (originalQuotientFlagIdeal_ne_bot C E N hN i)
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx := (Submodule.span K (originalQuotientFlagIdeal C E N hN i : Set K)).smul_mem
    (x / a) (Submodule.subset_span ha)
  simpa only [smul_eq_mul, div_mul_cancel₀ _ hane] using hx

/-- The scalar-extension map is the original ideal inclusion, not a chosen isomorphism. -/
def originalQuotientFlagIdealGenericEquiv
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    (K ⊗[𝓞 K] originalQuotientFlagIdeal C E N hN i) ≃ₗ[K] K :=
  ((originalQuotientFlagIdeal C E N hN i).tensorEquivSpan K).trans
    ((LinearEquiv.ofEq _ _ (originalQuotientFlagIdeal_span C E N hN i)).trans
      Submodule.topEquiv)

theorem originalQuotientFlagIdealGenericEquiv_tmul
    (i : Fin (originalSupportedQDetData C E N hN).rank)
    (k : K) (x : originalQuotientFlagIdeal C E N hN i) :
    originalQuotientFlagIdealGenericEquiv C E N hN i (k ⊗ₜ[𝓞 K] x) = k * (x : K) := rfl

def originalQuotientFlagIdealBasis
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    Basis (Fin 1) K (K ⊗[𝓞 K] originalQuotientFlagIdeal C E N hN i) :=
  (Basis.singleton (Fin 1) K).map (originalQuotientFlagIdealGenericEquiv C E N hN i).symm

private theorem originalQuotientFlagIdealBasis_det
    (i : Fin (originalSupportedQDetData C E N hN).rank)
    (v : Fin 1 → K ⊗[𝓞 K] originalQuotientFlagIdeal C E N hN i) :
    (originalQuotientFlagIdealBasis C E N hN i).det v =
      originalQuotientFlagIdealGenericEquiv C E N hN i (v 0) := by
  rw [originalQuotientFlagIdealBasis, Basis.det_map]
  simp only [LinearEquiv.symm_symm, Basis.det_apply, Matrix.det_unique,
    Basis.toMatrix_apply, Basis.singleton_repr, Fin.default_eq_zero, Function.comp_apply]

/-- The determinant image in this normalized frame is the original ideal itself. -/
theorem originalQuotientFlagIdeal_detIdeal
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    detIdeal (originalQuotientFlagIdealBasis C E N hN i)
      (canLattice (𝓞 K) K (originalQuotientFlagIdeal C E N hN i)) =
        originalQuotientFlagIdeal C E N hN i := by
  unfold detIdeal
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    change (originalQuotientFlagIdealBasis C E N hN i).det
      (fun j => (v j).val) ∈ originalQuotientFlagIdeal C E N hN i
    rw [originalQuotientFlagIdealBasis_det]
    obtain ⟨x, hx⟩ := (v 0).property
    change (1 : K) ⊗ₜ[𝓞 K] x = (v 0).val at hx
    rw [← hx, originalQuotientFlagIdealGenericEquiv_tmul, one_mul]
    exact x.property
  · intro x hx
    apply Submodule.subset_span
    refine ⟨fun _ => ⟨(1 : K) ⊗ₜ[𝓞 K] (⟨x, hx⟩ : originalQuotientFlagIdeal C E N hN i),
      ⟨⟨x, hx⟩, rfl⟩⟩, ?_⟩
    change (originalQuotientFlagIdealBasis C E N hN i).det
      (fun _ => (1 : K) ⊗ₜ[𝓞 K]
        (⟨x, hx⟩ : originalQuotientFlagIdeal C E N hN i)) = x
    rw [originalQuotientFlagIdealBasis_det, originalQuotientFlagIdealGenericEquiv_tmul, one_mul]

/-- Exact rank-one determinant data for applying the retained integral row split. -/
def originalQuotientFlagIdealDetData
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    IntegralDeterminantData (𝓞 K) K (originalQuotientFlagIdeal C E N hN i) where
  rank := 1
  basis := originalQuotientFlagIdealBasis C E N hN i
  lattice := originalQuotientFlagIdealUnit C E N hN i
  lattice_eq := (originalQuotientFlagIdeal_isUnit C E N hN i).unit_spec.trans
    (originalQuotientFlagIdeal_detIdeal C E N hN i).symm

#print axioms originalQuotientFlagIdealGenericEquiv_tmul
#print axioms originalQuotientFlagIdeal_detIdeal
#print axioms originalQuotientFlagIdealDetData
end ArithCoh.Faltings.RiemannRochConstruction
