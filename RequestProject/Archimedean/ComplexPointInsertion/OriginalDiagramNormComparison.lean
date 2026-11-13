import RequestProject.Archimedean.ComplexPointInsertion.OriginalDiagramSignedComparison
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion

/-- Homogeneity removes three explicit unit-modulus signs and an identity map. -/
theorem homogeneousSignedComparison
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ν : W → ℝ) (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    {e : W ≃ₗ[ℂ] W} {w w' : W} {r s t : ℕ}
    (he : e = LinearEquiv.refl ℂ W)
    (H : (-1 : ℂ)^r • e w = (-1 : ℂ)^s • ((-1 : ℂ)^t • w')) :
    ν w = ν w' := by
  have h := congrArg ν H
  rw [he] at h
  simpa only [LinearEquiv.refl_apply, hν, norm_pow, norm_neg, norm_one,
    one_pow, one_mul] using h

section GenericComparison
variable {A0 B0 N0 Q1 Q2 QT A1 B1 N1 A0p B0p Q1p Q2p QTp A1p B1p : Type*}
  [AddCommGroup A0] [Module ℂ A0] [FiniteDimensional ℂ A0]
  [AddCommGroup B0] [Module ℂ B0] [FiniteDimensional ℂ B0]
  [AddCommGroup N0] [Module ℂ N0] [FiniteDimensional ℂ N0]
  [AddCommGroup Q1] [Module ℂ Q1] [FiniteDimensional ℂ Q1]
  [AddCommGroup Q2] [Module ℂ Q2] [FiniteDimensional ℂ Q2]
  [AddCommGroup QT] [Module ℂ QT] [FiniteDimensional ℂ QT]
  [AddCommGroup A1] [Module ℂ A1] [FiniteDimensional ℂ A1]
  [AddCommGroup B1] [Module ℂ B1] [FiniteDimensional ℂ B1]
  [AddCommGroup N1] [Module ℂ N1] [FiniteDimensional ℂ N1]
  [AddCommGroup A0p] [Module ℂ A0p] [FiniteDimensional ℂ A0p]
  [AddCommGroup B0p] [Module ℂ B0p] [FiniteDimensional ℂ B0p]
  [AddCommGroup Q1p] [Module ℂ Q1p] [FiniteDimensional ℂ Q1p]
  [AddCommGroup Q2p] [Module ℂ Q2p] [FiniteDimensional ℂ Q2p]
  [AddCommGroup QTp] [Module ℂ QTp] [FiniteDimensional ℂ QTp]
  [AddCommGroup A1p] [Module ℂ A1p] [FiniteDimensional ℂ A1p]
  [AddCommGroup B1p] [Module ℂ B1p] [FiniteDimensional ℂ B1p]
  (D : OriginalInsertionDiagram A0 B0 N0 Q1 Q2 QT A1 B1 N1)
  (D' : OriginalInsertionDiagram A0p B0p N0 Q1p Q2p QTp A1p B1p N1)
  (eA0 : A0 ≃ₗ[ℂ] A0p) (eN0 : N0 ≃ₗ[ℂ] N0) (eQ : QT ≃ₗ[ℂ] QTp)
  (eA1 : A1 ≃ₗ[ℂ] A1p) (eN1 : N1 ≃ₗ[ℂ] N1)
  (a : Q1 ≃ₗ[ℂ] Q2p) (b : Q1p ≃ₗ[ℂ] Q2)
  (sf : eN0.toLinearMap.comp D.fT = D'.fT.comp eA0.toLinearMap)
  (sq : eQ.toLinearMap.comp D.qT = D'.qT.comp eN0.toLinearMap)
  (sδ : eA1.toLinearMap.comp D.δT = D'.δT.comp eQ.toLinearMap)
  (sh : eN1.toLinearMap.comp D.hT = D'.hT.comp eA1.toLinearMap)
  (ha : D'.E.q.comp (eQ.toLinearMap.comp D.E.i) = a.toLinearMap)
  (hb : D.E.q.comp (eQ.symm.toLinearMap.comp D'.E.i) = b.toLinearMap)

/-- Original-diagram norm comparison; signs disappear by complex homogeneity. -/
def normOriginalInsertionComparison
    (ν : CohomologyLine N0 N1 → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (he : cohomologyExteriorTransport eN0 eN1 = LinearEquiv.refl ℂ (CohomologyLine N0 N1))
    (z : CohomologyLine A0 A1) (u : TopExterior Q1) (v : TopExterior Q2) :=
  homogeneousSignedComparison ν hν he
    (signedOriginalInsertionComparison D D' eA0 eN0 eQ eA1 eN1 a b
      sf sq sδ sh ha hb z u v)

end GenericComparison
end ArithCoh.Archimedean.ComplexPointInsertion
