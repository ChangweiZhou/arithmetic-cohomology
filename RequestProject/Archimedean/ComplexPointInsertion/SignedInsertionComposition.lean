import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion

/-- Scalar/tensor composition of already proved naturality, transitivity and
quotient exchange identities. -/
theorem signedInsertionComparison
    {Z Q W Z' Q' W' : Type*}
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z'] [Module ℂ Z']
    [AddCommGroup Q'] [Module ℂ Q'] [AddCommGroup W'] [Module ℂ W']
    {T : (Z ⊗[ℂ] Q) ≃ₗ[ℂ] W} {T' : (Z' ⊗[ℂ] Q') ≃ₗ[ℂ] W'}
    {eZ : Z ≃ₗ[ℂ] Z'} {eQ : Q ≃ₗ[ℂ] Q'} {eW : W ≃ₗ[ℂ] W'}
    {z : Z} {x : Q} {x' : Q'} {w : W} {w' : W'} {ε η κ : ℂ}
    (hNat : T.trans eW = (TensorProduct.congr eZ eQ).trans T')
    (hFirst : T (z ⊗ₜ[ℂ] x) = ε • w)
    (hSecond : T' (eZ z ⊗ₜ[ℂ] x') = η • w')
    (hRow : eQ x = κ • x') :
    ε • eW w = κ • (η • w') := by
  have H := congrArg (fun F => F (z ⊗ₜ[ℂ] x)) hNat
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul] at H
  rw [hFirst, map_smul, hRow, TensorProduct.tmul_smul, map_smul, hSecond] at H
  exact H
end ArithCoh.Archimedean.ComplexPointInsertion
