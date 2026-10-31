module

public import RequestProject.DRR.InsertionMaps.ExactTwoTermCore
public import RequestProject.Arith.TwoTermQuasiIsoCore
public import Mathlib.Algebra.Module.SnakeLemma

/-! Source-only recovery candidate; uncompiled. Original proof bodies are retained with narrow
imports. The full geometric receiver and determinant coherence are not claimed by this cut. -/

@[expose] public section
noncomputable section

namespace ArithCoh.DRR.InsertionMaps.ExactTwoTerm

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC)

def connecting : TwoTermH0 dC →ₗ[R] TwoTermH1 dA :=
  SnakeLemma.δ' dA dB dC E.row0.i E.row0.q E.row0.exact E.row1.i E.row1.q E.row1.exact
    E.square_i E.square_q (LinearMap.ker dC).subtype (LinearMap.exact_subtype_ker_map dC)
    (LinearMap.range dA).mkQ (LinearMap.exact_map_mkQ_range dA)
    E.row0.surjective E.row1.injective

end ArithCoh.DRR.InsertionMaps.ExactTwoTerm
