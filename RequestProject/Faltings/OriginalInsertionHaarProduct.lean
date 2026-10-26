import RequestProject.Faltings.OriginalInsertionFirstBoundaryVolume
import RequestProject.Faltings.OriginalInsertionLastBoundaryHaarVolume
import RequestProject.Faltings.OriginalInsertionTorsionCancellation

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual five-term volume cancellation. All volume and index
identities are theorem calls on the original row; none is an input assumption.
The remaining archimedean comparison must identify this exact three-row factor
with the original imageFiveTermInsertion scalar, not a chosen scalar. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped TensorProduct BigOperators Classical
local macro "productFirst%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "productMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "productLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastHaarVolume
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "productFirstImage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionFirstMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "productLastImage%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "productDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "productActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private def originalInsertionFirstHaarFactor : ℝ :=
  ∏ w : InfinitePlace K, (w ((productFirstImage% originalFirstMatrix) C E N hN).det) ^ w.mult
private def originalInsertionMiddleHaarFactor : ℝ := by
  letI := (productActual% actualMiddleQ_finite) C E N hN
  letI := (productActual% actualMiddleQ_projective) C E N hN
  exact ∏ w : InfinitePlace K,
    (w ((productDiagnostic% originalMiddleMatrix) C E N hN).det) ^ w.mult
private def originalInsertionLastHaarFactor : ℝ :=
  ∏ w : InfinitePlace K, (w ((productLastImage% originalLastMatrix) C E N hN).det) ^ w.mult

/-- The exact original five-term Haar product, retaining both H1 torsion
orders and the same Jsat/Kfree frames in the adjacent rows. -/
theorem originalInsertionHaarProduct :
    ZLattice.covolume ((productFirst% originalFirstVolumeLattice) C N hN) volume *
      ZLattice.covolume ((productLast% originalLastVolumeLattice) C E N hN) volume *
      (Nat.card (originalLastTorB C N) : ℝ) =
    (originalInsertionFirstHaarFactor C E N hN * originalInsertionLastHaarFactor C E N hN /
      originalInsertionMiddleHaarFactor C E N hN) *
      ZLattice.covolume ((productFirst% originalFirstVolumeJ) C E N hN) volume *
      ZLattice.covolume ((productLast% originalLastVolumeK) C N hN) volume *
      (Nat.card (originalLastTorA C E N) : ℝ) *
      ZLattice.covolume ((productMiddle% originalMiddleVolumeLattice) C E N hN) volume := by
  letI := (productActual% actualMiddleQ_finite) C E N hN
  letI := (productActual% actualMiddleQ_projective) C E N hN
  let F := originalInsertionFirstHaarFactor C E N hN
  let M := originalInsertionMiddleHaarFactor C E N hN
  let L := originalInsertionLastHaarFactor C E N hN
  let a₀ := ZLattice.covolume ((productFirst% originalFirstVolumeJ) C E N hN) volume
  let b₀ := ZLattice.covolume ((productFirst% originalFirstVolumeLattice) C N hN) volume
  let a₁ := ZLattice.covolume ((productLast% originalLastVolumeLattice) C E N hN) volume
  let b₁ := ZLattice.covolume ((productLast% originalLastVolumeK) C N hN) volume
  let q := ZLattice.covolume ((productMiddle% originalMiddleVolumeLattice) C E N hN) volume
  let j := ZLattice.covolume ((productFirst% originalFirstVolumeK) C E N hN) volume
  let js := ZLattice.covolume ((productMiddle% originalMiddleVolumeJ) C E N hN) volume
  let k := ZLattice.covolume ((productMiddle% originalMiddleVolumeK) C E N hN) volume
  let s := ZLattice.covolume ((productLast% originalLastVolumeJ) C E N hN) volume
  let n : ℝ := Nat.card (ActualRR.integralH1Torsion (originalImageRestriction C E N))
  let m : ℝ := Nat.card (ActualRR.integralH1Torsion (originalLastFreeConnecting C E N hN))
  let ta : ℝ := Nat.card (originalLastTorA C E N)
  let tb : ℝ := Nat.card (originalLastTorB C N)
  have hf : b₀ = F * a₀ * j := originalFirstHaarVolume C E N hN
  have hm : q = M * js * k := originalMiddleHaarVolume C E N hN
  have hl : a₁ = L * s * b₁ := originalLastHaarVolume C E N hN
  have hj : j = n * js := originalFirstBoundaryHaarVolume C E N hN
  have hk : k = m * s := originalLastBoundaryHaarVolume C E N hN
  have ht : m * ta = n * tb := by
    have ht := originalInsertion_boundary_indices_cancel C E N hN
    rw [ActualRR.integralBoundary_index, ActualRR.integralBoundary_index] at ht
    change Nat.card (ActualRR.integralH1Torsion
        (originalLastFreeConnecting C E N hN)) * Nat.card (originalLastTorA C E N) =
      Nat.card (ActualRR.integralH1Torsion (originalImageRestriction C E N)) *
        Nat.card (originalLastTorB C N) at ht
    change (Nat.card (ActualRR.integralH1Torsion
        (originalLastFreeConnecting C E N hN)) : ℝ) *
        (Nat.card (originalLastTorA C E N) : ℝ) =
      (Nat.card (ActualRR.integralH1Torsion (originalImageRestriction C E N)) : ℝ) *
        (Nat.card (originalLastTorB C N) : ℝ)
    exact_mod_cast ht
  have hM : M ≠ 0 := by
    change (∏ w : InfinitePlace K,
      (w ((productDiagnostic% originalMiddleMatrix) C E N hN).det) ^ w.mult) ≠ 0
    rw [← (productDiagnostic% originalMiddle_matrix_jacobian) C E N hN]
    exact abs_ne_zero.mpr ((productMiddle% originalMiddleVolumeReal_det_ne_zero) C E N hN)
  change b₀ * a₁ * tb = (F * L / M) * a₀ * b₁ * ta * q
  rw [hf, hl, hm, hj, hk]
  calc
    (F * a₀ * (n * js)) * (L * s * b₁) * tb =
        (F * L * a₀ * js * s * b₁) * (n * tb) := by ring
    _ = (F * L * a₀ * js * s * b₁) * (m * ta) := by rw [ht]
    _ = (F * L / M) * a₀ * b₁ * ta * (M * js * (m * s)) := by
      symm
      calc
        _ = ((F * L / M) * M) * a₀ * b₁ * ta * js * m * s := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hM]; ring

#print axioms originalInsertionHaarProduct
end ArithCoh.Faltings.RiemannRochConstruction
