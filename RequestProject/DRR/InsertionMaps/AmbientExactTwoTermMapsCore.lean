module

public import RequestProject.DRR.InsertionMaps.ExactTwoTermCore
public import RequestProject.Arith.TwoTermQuasiIsoCore

/-! Original actual smart-truncation row maps on the unchanged geometric quotients.
Verification status is recorded by source-bound receipts under verification/.
Finite-model normalization and signed determinant coherence remain separate. -/

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.DRR.InsertionMaps.ExtensionModel
variable {R : Type u} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC)

def ambientInjection : TwoTermHom dA dB where
  f0 := E.row0.i
  f1 := E.row1.i
  comm := E.square_i.symm

/-- The original ambient quotient map. -/
def ambientProjection : TwoTermHom dB dC where
  f0 := E.row0.q
  f1 := E.row1.q
  comm := E.square_q.symm


end ArithCoh.DRR.InsertionMaps.ExtensionModel
