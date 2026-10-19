import RequestProject.Archimedean.ComplexPointInsertion.GenericTotalMapTransitivity
import RequestProject.Archimedean.ComplexPointInsertion.SignedInsertionComposition
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorOppositeRows
noncomputable section
open scoped TensorProduct
open ArithCoh.DRR.InsertionMaps
namespace ArithCoh.Archimedean.ComplexPointInsertion

/-- Only original linear arrows, exactness, and their vector-space squares. -/
structure OriginalInsertionDiagram
  (A0 B0 N0 Q1 Q2 QT A1 B1 N1 : Type*)
  [AddCommGroup A0] [Module ℂ A0]
  [AddCommGroup B0] [Module ℂ B0]
  [AddCommGroup N0] [Module ℂ N0]
  [AddCommGroup Q1] [Module ℂ Q1]
  [AddCommGroup Q2] [Module ℂ Q2]
  [AddCommGroup QT] [Module ℂ QT]
  [AddCommGroup A1] [Module ℂ A1]
  [AddCommGroup B1] [Module ℂ B1]
  [AddCommGroup N1] [Module ℂ N1] where
  E : ExactRow ℂ Q1 QT Q2
  f : A0 →ₗ[ℂ] B0
  i : B0 →ₗ[ℂ] N0
  q1 : B0 →ₗ[ℂ] Q1
  q2 : N0 →ₗ[ℂ] Q2
  qT : N0 →ₗ[ℂ] QT
  δ1 : Q1 →ₗ[ℂ] A1
  δ2 : Q2 →ₗ[ℂ] B1
  δT : QT →ₗ[ℂ] A1
  h : A1 →ₗ[ℂ] B1
  g : B1 →ₗ[ℂ] N1
  fT : A0 →ₗ[ℂ] N0
  hT : A1 →ₗ[ℂ] N1
  hf : Function.Injective f
  hi : Function.Injective i
  hfq1 : Function.Exact f q1
  hiq2 : Function.Exact i q2
  hfiqT : Function.Exact fT qT
  hex1 : Function.Exact q1 δ1
  hex2 : Function.Exact q2 δ2
  hexT : Function.Exact qT δT
  hexH : Function.Exact δ1 h
  hexG : Function.Exact δ2 g
  hexHT : Function.Exact δT hT
  hh : Function.Surjective h
  hg : Function.Surjective g
  hmid : qT.comp i = E.i.comp q1
  hquot : E.q.comp qT = q2
  hfirst : δT.comp E.i = δ1
  hsecond : h.comp δT = δ2.comp E.q
  efT : fT = i.comp f
  ehT : hT = g.comp h
  hfT : Function.Injective fT
  hhT : Function.Surjective hT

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

/-- Signed successive insertion comparison constructed from the original
linear diagrams. No determinant or exterior compatibility is a premise. -/
def signedOriginalInsertionComparison
    (z : CohomologyLine A0 A1) (u : TopExterior Q1) (v : TopExterior Q2) :=
  signedInsertionComparison
    (Z := CohomologyLine A0 A1) (Q := TopExterior QT)
    (W := CohomologyLine N0 N1)
    (Z' := CohomologyLine A0p A1p) (Q' := TopExterior QTp)
    (W' := CohomologyLine N0 N1)
    (imageFiveTermInsertion_naturality
      (A0 := A0) (B0 := N0) (Q := QT) (A1 := A1) (B1 := N1)
      (A0' := A0p) (B0' := N0) (Q' := QTp) (A1' := A1p) (B1' := N1)
      D.fT D.qT D.δT D.hT D'.fT D'.qT D'.δT D'.hT
      D.hfT D.hfiqT D.hexT D.hexHT D.hhT
      D'.hfT D'.hfiqT D'.hexT D'.hexHT D'.hhT
      eA0 eN0 eQ eA1 eN1 sf sq sδ sh)
    (finiteImageInsertion_transitivity_total_maps
      D.fT D.hT D.E D.f D.i D.q1 D.q2 D.qT D.δ1 D.δ2 D.δT D.h D.g
      D.hf D.hi D.hfq1 D.hiq2 D.hfiqT D.hex1 D.hex2 D.hexT
      D.hexH D.hexG D.hexHT D.hh D.hg D.hmid D.hquot D.hfirst D.hsecond
      D.efT D.ehT D.hfT D.hhT z u v)
    (finiteImageInsertion_transitivity_total_maps
      D'.fT D'.hT D'.E D'.f D'.i D'.q1 D'.q2 D'.qT D'.δ1 D'.δ2 D'.δT D'.h D'.g
      D'.hf D'.hi D'.hfq1 D'.hiq2 D'.hfiqT D'.hex1 D'.hex2 D'.hexT
      D'.hexH D'.hexG D'.hexHT D'.hh D'.hg D'.hmid D'.hquot D'.hfirst D'.hsecond
      D'.efT D'.ehT D'.hfT D'.hhT (cohomologyExteriorTransport eA0 eA1 z)
      (topExteriorTransport b.symm v) (topExteriorTransport a u))
    (rowExterior_opposite_tmul D.E D'.E eQ a b ha hb u v)

end GenericComparison
end ArithCoh.Archimedean.ComplexPointInsertion
