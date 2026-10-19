import RequestProject.Archimedean.ComplexPointInsertion.OriginalDiagramNormComparison
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion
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


include eQ sf sq sδ sh ha hb
theorem originalDiagram_normProduct
    (ν : CohomologyLine N0 N1 → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (he : cohomologyExteriorTransport eN0 eN1 = LinearEquiv.refl ℂ (CohomologyLine N0 N1))
    (νB : CohomologyLine B0 B1 → ℝ) (νA : CohomologyLine A0 A1 → ℝ)
    (νBp : CohomologyLine B0p B1p → ℝ) (νAp : CohomologyLine A0p A1p → ℝ)
    (κ1 : TopExterior Q1 → ℝ) (κ2 : TopExterior Q2 → ℝ)
    (κ1p : TopExterior Q1p → ℝ) (κ2p : TopExterior Q2p → ℝ)
    (h1 : ∀ z u, νB (imageFiveTermInsertion D.f D.q1 D.δ1 D.h D.hf D.hfq1 D.hex1 D.hexH D.hh (z ⊗ₜ[ℂ] u)) = νA z * κ1 u)
    (h2 : ∀ z u, ν (imageFiveTermInsertion D.i D.q2 D.δ2 D.g D.hi D.hiq2 D.hex2 D.hexG D.hg (z ⊗ₜ[ℂ] u)) = νB z * κ2 u)
    (h1p : ∀ z u, νBp (imageFiveTermInsertion D'.f D'.q1 D'.δ1 D'.h D'.hf D'.hfq1 D'.hex1 D'.hexH D'.hh (z ⊗ₜ[ℂ] u)) = νAp z * κ1p u)
    (h2p : ∀ z u, ν (imageFiveTermInsertion D'.i D'.q2 D'.δ2 D'.g D'.hi D'.hiq2 D'.hex2 D'.hexG D'.hg (z ⊗ₜ[ℂ] u)) = νBp z * κ2p u)

    (z : CohomologyLine A0 A1) (u : TopExterior Q1) (v : TopExterior Q2) :
    (νA z * κ1 u) * κ2 v =
      (νAp (cohomologyExteriorTransport eA0 eA1 z) *
        κ1p (topExteriorTransport b.symm v)) * κ2p (topExteriorTransport a u) := by
  have H := normOriginalInsertionComparison D D' eA0 eN0 eQ eA1 eN1 a b
    sf sq sδ sh ha hb ν hν he z u v
  rw [h2, h1, h2p, h1p] at H
  exact H
end GenericComparison
end ArithCoh.Archimedean.ComplexPointInsertion
