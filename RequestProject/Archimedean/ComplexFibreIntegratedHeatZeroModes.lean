module

public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicKernel
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZetaContinuation

/-! The zero-index multiplicity of the actual integrated Laplacian is
the dimension of its genuine closed Dolbeault graph kernel. The actual
resolvent basis is indexed by a finite orthonormal basis in each eigenspace;
its zero Laplacian indices are precisely the fiber at resolvent eigenvalue
one. This also gives the harmonic-dimension form of the constructed zeta
value at zero, without a smooth or coherent cohomology comparison. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedHeatZeroModesPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "V" => complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "Harm" => complexFibreIntegratedHarmonicKernel C σ hSmooth L P A H

/-- Zero Laplacian eigenvalue means resolvent eigenvalue one in the actual basis. -/
theorem complexFibreIntegratedResolventBasisLaplacianEigenvalue_zero_iff (i : I) :
    eigenvalue i = 0 ↔ i.1 = 1 := by
  constructor
  · intro hi
    change i.1.re⁻¹ - 1 = 0 at hi
    have hre : i.1.re = 1 := inv_eq_one.mp (sub_eq_zero.mp hi)
    have hr := complexFibreIntegratedResolventEigenvalue_real C σ hSmooth L P A H
      (Module.End.hasEigenvalue_of_hasEigenvector
        (complexFibreIntegratedResolventHilbertBasis_hasEigenvector C σ hSmooth L P A H i))
    rw [hre] at hr
    simpa only [Complex.ofReal_one] using hr.symm
  · intro hi
    simp only [complexFibreIntegratedResolventBasisLaplacianEigenvalue,hi,
      Complex.one_re,inv_one,sub_self]

/-- The zero indices are exactly the finite basis fiber at eigenvalue one. -/
def complexFibreIntegratedHeatZeroIndexEquivResolventOne :
    HeatZetaBridge.ZeroIndex eigenvalue ≃ Fin (Module.finrank ℂ (V 1)) :=
  (Equiv.subtypeEquivRight (fun i : I =>
    complexFibreIntegratedResolventBasisLaplacianEigenvalue_zero_iff C σ hSmooth L P A H i)).trans
      (Equiv.sigmaSubtype
        (β := fun μ : ℂ => Fin (Module.finrank ℂ (V μ))) (1 : ℂ))

theorem complexFibreIntegratedHeatZeroIndex_card_resolventOne :
    Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) = Module.finrank ℂ (V 1) := by
  calc
    Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) =
        Nat.card (Fin (Module.finrank ℂ (V 1))) :=
      Nat.card_congr (complexFibreIntegratedHeatZeroIndexEquivResolventOne C σ hSmooth L P A H)
    _ = Module.finrank ℂ (V 1) := Nat.card_fin _

/-- The actual spectral zero-mode correction is the actual harmonic dimension. -/
theorem complexFibreIntegratedHeatZeroIndex_card_harmonicKernel :
    Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) = Module.finrank ℂ Harm := by
  rw [complexFibreIntegratedHeatZeroIndex_card_resolventOne C σ hSmooth L P A H,
    complexFibreIntegratedHarmonicKernel_finrank C σ hSmooth L P A H]

/-- The constructed original spectral zeta at zero, with its geometric
zero-mode multiplicity expressed as the dimension of the closed graph kernel. -/
theorem complexFibreIntegratedSpectralZeta_zero_harmonicKernel :
    complexFibreIntegratedSpectralZeta C σ hSmooth L P A H 0 =
      ((-(complexFibrePartitionHeatAreaLogIntegral C σ hSmooth L P A).re / (24*Real.pi) -
        (complexFibrePartitionHeatLineLogIntegral C σ hSmooth L P H).re / (8*Real.pi) -
        (Module.finrank ℂ Harm : ℝ)) : ℂ) := by
  rw [complexFibreIntegratedSpectralZeta_zero C σ hSmooth L P A H,
    complexFibreIntegratedHeatZeroIndex_card_harmonicKernel C σ hSmooth L P A H]

end ArithCoh.Archimedean

