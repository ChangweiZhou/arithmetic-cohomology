module

public import RequestProject.DRR.Divisor.AffineChartSectionsCore
public import RequestProject.DRR.Divisor.H0LinearSectionsCore

/-! Exact original scalar-restricted chart sections, invertibility and multiplication equivalence. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.DRR.Divisor

section Chart

variable {Y : Scheme.{0}} {ι : Type} {V : ι → Y.Opens}

/-- Sections of a chart module are its chart sections, as `Γ(Y, ⊤)`-modules. -/
def chartSecEquiv (k : ChartCocycle V) : Γ(chartModule V k, ⊤) ≃ₗ[Γ(Y, ⊤)] ChartSec V k ⊤ :=
  LinearEquiv.refl _ _

variable (R : Type) [CommRing R] [Algebra R Γ(Y, ⊤)] [Fintype ι] [IsAffine Y]
  (hcov : (⨆ i, V i) = ⊤) (hV : ∀ i, IsCompact (V i).1)

include hcov hV in
/-- Global sections of a chart line bundle on an affine scheme form an invertible module. -/
theorem rs_chartSec_invertible (k : ChartCocycle V) :
    Module.Invertible Γ(Y, ⊤) (RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k, ⊤)) := by
  haveI := chartSec_invertible hcov hV (fun _ => IsQuasiSeparated.of_quasiSeparatedSpace _)
    (fun i j => (hV i).inter_of_isOpen (hV j) (V i).2 (V j).2) k
  exact Module.Invertible.congr
    ((chartSecEquiv k).symm.trans (rsLinearEquiv R Γ(Y, ⊤) Γ(chartModule V k, ⊤)).symm)

/-- **Multiplication of global sections of chart line bundles**, as an equivalence. -/
def chartMulEquiv {k₁ k₂ k : ChartCocycle V}
    (hk : ∀ i j, k.transition i j = k₁.transition i j * k₂.transition i j) :
    RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k₁, ⊤) ⊗[Γ(Y, ⊤)]
        RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k₂, ⊤) ≃ₗ[Γ(Y, ⊤)]
      RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k, ⊤) :=
  (TensorProduct.congr ((rsLinearEquiv R Γ(Y, ⊤) _).trans (chartSecEquiv k₁))
      ((rsLinearEquiv R Γ(Y, ⊤) _).trans (chartSecEquiv k₂))).trans
    ((LinearEquiv.ofBijective (chartMul hk) (chartMul_bijective hk hcov hV
      (fun _ => IsQuasiSeparated.of_quasiSeparatedSpace _)
      (fun i j => (hV i).inter_of_isOpen (hV j) (V i).2 (V j).2))).trans
      ((chartSecEquiv k).symm.trans (rsLinearEquiv R Γ(Y, ⊤) _).symm))

end Chart

end ArithCoh.DRR.Divisor
