module

public import RequestProject.Archimedean.MellinZeta_Split

/-!
# Mellin/zeta — analytic continuation and `ζ(0)` (PROVED)

Definitions for the continued zeta function. The split formula and
`ζ(0) = a₁ − h` are proved in `MellinZeta_ContValueProof.lean`
(the integral manipulations are lengthy); this file holds the
definitions and the interface.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace ArithCoh.Archimedean

section ContValueDefs

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Mellin of the remainder on `(0,1]`. -/
def remainderMellin (K : HeatKernelMPData D H α μ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioc 0 1, (t:ℂ)^(s-1) * ((heatRemainder K t : ℝ):ℂ)

/-- Mellin of the tail on `(1,∞)`. -/
def tailMellin (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi 1, (t:ℂ)^(s-1) * thetaSubH H t

/-- Holomorphic factor: `E(s) = a₀/(s−1) + R(s) + T(s)`. -/
def zetaContE (K : HeatKernelMPData D H α μ) (s : ℂ) : ℂ :=
  K.mpCoeff 0 / (s - 1) + remainderMellin K s + tailMellin (H := H) s

/-- The analytically continued zeta: `ζ_cont(s) = [(a₁−h) + s·E(s)]/Γ(s+1)`. -/
def zetaCont (K : HeatKernelMPData D H α μ) (s : ℂ) : ℂ :=
  ((K.mpCoeff 1 - (H.kerDim : ℝ)) + s * zetaContE K s) / Complex.Gamma (s + 1)

/-- `ζ(0) = a₁ − h` (PROVED, direct from the definition). -/
theorem zetaCont_zero (K : HeatKernelMPData D H α μ) :
    zetaCont K 0 = K.mpCoeff 1 - (H.kerDim : ℝ) := by
  simp only [zetaCont]
  rw [zero_mul, add_zero]
  -- ((a₁ - h) + 0) / Γ(0+1) = (a₁ - h) / Γ(1) = a₁ - h
  rw [zero_add, Complex.Gamma_one, div_one]

end ContValueDefs

end ArithCoh.Archimedean
