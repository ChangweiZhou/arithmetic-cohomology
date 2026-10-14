module

public import RequestProject.DRR.PairingMaps.EvaluationCore

/-! Exact canonical quotient mate and normalized generator proof used by the original
positive finite norm. No norm map is replaced and no curve geometry is imported. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.FiniteNormSquare

section CanonicalTensorDualCancellation

variable {R X Y Z : Type*} [CommRing R]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Module.Invertible R Y]
  [AddCommGroup Z] [Module R Z] [Module.Invertible R Z]

/-- The canonical "mate" of an integral determinant norm square.
It is assembled exclusively from the given square, symmetric-monoidal
tensor associativity, native inverse-line evaluation, and the existing
canonical cancellation of an invertible line. -/
def ratioFromNormSquare
    (s : X ⊗[R] Z ≃ₗ[R] Y ⊗[R] Y) :
    X ⊗[R] Module.Dual R Y ≃ₗ[R]
      Y ⊗[R] Module.Dual R Z := by
  let i : Z ⊗[R] X ≃ₗ[R] Y ⊗[R] Y :=
    (TensorProduct.comm R Z X).trans s
  let q : Module.Dual R Z ⊗[R] (Y ⊗[R] Y) ≃ₗ[R] X :=
    ArithCoh.DRR.PairingMaps.quotient i
  let evY : Y ⊗[R] Module.Dual R Y ≃ₗ[R] R :=
    (TensorProduct.comm R Y (Module.Dual R Y)).trans
      (Module.Invertible.linearEquiv R Y)
  let a₁ := (q.rTensor (Module.Dual R Y)).symm
  let a₂ := TensorProduct.assoc R (Module.Dual R Z)
    (Y ⊗[R] Y) (Module.Dual R Y)
  let a₃ := (TensorProduct.assoc R Y Y (Module.Dual R Y)).lTensor
    (Module.Dual R Z)
  let a₄ := (evY.lTensor Y).lTensor (Module.Dual R Z)
  let a₅ := (TensorProduct.rid R Y).lTensor (Module.Dual R Z)
  let a₆ := TensorProduct.comm R (Module.Dual R Z) Y
  exact (((((a₁.trans a₂).trans a₃).trans a₄).trans a₅).trans a₆)

end CanonicalTensorDualCancellation

section ActualPositiveRatioUnitNormalization

variable {R X Y Z : Type*}
  [CommRing R]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Module.Invertible R Y]
  [AddCommGroup Z] [Module R Z] [Module.Invertible R Z]

/-- Actual normalized element formula for the constructed POSITIVE
quotient-line mate of the genuine multiplication norm square.
Both dual functionals are genuine R-linear maps, not dual
generators chosen after rationalizing. -/
theorem ratioFromNormSquare_generator
    (s : X ⊗[R] Z ≃ₗ[R] Y ⊗[R] Y)
    (x : X) (y : Y) (z : Z)
    (fY : Module.Dual R Y) (fZ : Module.Dual R Z)
    (hs : s (x ⊗ₜ[R] z) = y ⊗ₜ[R] y)
    (hy : fY y = 1) (hz : fZ z = 1) :
    ratioFromNormSquare s (x ⊗ₜ[R] fY) =
      y ⊗ₜ[R] fZ := by
  let i : Z ⊗[R] X ≃ₗ[R] Y ⊗[R] Y :=
    (TensorProduct.comm R Z X).trans s
  let q : Module.Dual R Z ⊗[R] (Y ⊗[R] Y) ≃ₗ[R] X :=
    ArithCoh.DRR.PairingMaps.quotient i
  have hi : i (z ⊗ₜ[R] x) = y ⊗ₜ[R] y := by
    change s (x ⊗ₜ[R] z) = y ⊗ₜ[R] y
    exact hs
  have hq : q (fZ ⊗ₜ[R] (y ⊗ₜ[R] y)) = x := by
    calc
      q (fZ ⊗ₜ[R] (y ⊗ₜ[R] y)) =
          q (fZ ⊗ₜ[R] i (z ⊗ₜ[R] x)) := by rw [hi]
      _ = fZ z • x :=
        ArithCoh.DRR.PairingMaps.quotient_tmul_insert i z fZ x
      _ = x := by rw [hz, one_smul]
  have hInv :
      (q.rTensor (Module.Dual R Y)).symm (x ⊗ₜ[R] fY) =
        (fZ ⊗ₜ[R] (y ⊗ₜ[R] y)) ⊗ₜ[R] fY := by
    apply (q.rTensor (Module.Dual R Y)).injective
    simp only [LinearEquiv.apply_symm_apply,
      LinearEquiv.rTensor_tmul, hq]
  have hEval :
      ((TensorProduct.comm R Y (Module.Dual R Y)).trans
        (Module.Invertible.linearEquiv R Y))
          (y ⊗ₜ[R] fY) = 1 := by
    change (Module.Invertible.linearEquiv R Y)
      (fY ⊗ₜ[R] y) = 1
    change fY y = 1
    exact hy
  simp only [ratioFromNormSquare, LinearEquiv.trans_apply]
  rw [hInv]
  simp only [TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul,
    TensorProduct.comm_tmul, hEval, TensorProduct.rid_tmul,
    one_smul]

end ActualPositiveRatioUnitNormalization

end ArithCoh.Mumford.FiniteNormSquare
