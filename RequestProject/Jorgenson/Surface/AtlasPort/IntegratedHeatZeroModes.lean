module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHarmonicKernel
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatZetaContinuation

/-! The zero-index multiplicity of the actual integrated Laplacian is
the dimension of its genuine closed Dolbeault graph kernel. The actual
resolvent basis is indexed by a finite orthonormal basis in each eigenspace;
its zero Laplacian indices are precisely the fiber at resolvent eigenvalue
one. This also gives the harmonic-dimension form of the constructed zeta
value at zero, without a smooth or coherent cohomology comparison. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace


namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "V" => complexFibreIntegratedResolventEigenspace 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "Harm" => complexFibreIntegratedHarmonicKernel 𝔛 P A H

/-- Zero Laplacian eigenvalue means resolvent eigenvalue one in the actual basis. -/
theorem complexFibreIntegratedResolventBasisLaplacianEigenvalue_zero_iff (i : I) :
    eigenvalue i = 0 ↔ i.1 = 1 := by
  constructor
  · intro hi
    change i.1.re⁻¹ - 1 = 0 at hi
    have hre : i.1.re = 1 := inv_eq_one.mp (sub_eq_zero.mp hi)
    have hr := complexFibreIntegratedResolventEigenvalue_real 𝔛 P A H
      (Module.End.hasEigenvalue_of_hasEigenvector
        (complexFibreIntegratedResolventHilbertBasis_hasEigenvector 𝔛 P A H i))
    rw [hre] at hr
    simpa only [Complex.ofReal_one] using hr.symm
  · intro hi
    simp only [complexFibreIntegratedResolventBasisLaplacianEigenvalue,hi,
      Complex.one_re,inv_one,sub_self]

/-- The zero indices are exactly the finite basis fiber at eigenvalue one. -/
def complexFibreIntegratedHeatZeroIndexEquivResolventOne :
    HeatZetaBridge.ZeroIndex eigenvalue ≃ Fin (Module.finrank ℂ (V 1)) :=
  (Equiv.subtypeEquivRight (fun i : I =>
    complexFibreIntegratedResolventBasisLaplacianEigenvalue_zero_iff 𝔛 P A H i)).trans
      (Equiv.sigmaSubtype
        (β := fun μ : ℂ => Fin (Module.finrank ℂ (V μ))) (1 : ℂ))

theorem complexFibreIntegratedHeatZeroIndex_card_resolventOne :
    Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) = Module.finrank ℂ (V 1) := by
  calc
    Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) =
        Nat.card (Fin (Module.finrank ℂ (V 1))) :=
      Nat.card_congr (complexFibreIntegratedHeatZeroIndexEquivResolventOne 𝔛 P A H)
    _ = Module.finrank ℂ (V 1) := Nat.card_fin _

/-- The actual spectral zero-mode correction is the actual harmonic dimension. -/
theorem complexFibreIntegratedHeatZeroIndex_card_harmonicKernel :
    Nat.card (HeatZetaBridge.ZeroIndex eigenvalue) = Module.finrank ℂ Harm := by
  rw [complexFibreIntegratedHeatZeroIndex_card_resolventOne 𝔛 P A H,
    complexFibreIntegratedHarmonicKernel_finrank 𝔛 P A H]

/-- The constructed original spectral zeta at zero, with its geometric
zero-mode multiplicity expressed as the dimension of the closed graph kernel. -/
theorem complexFibreIntegratedSpectralZeta_zero_harmonicKernel :
    complexFibreIntegratedSpectralZeta 𝔛 P A H 0 =
      ((-(complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re / (24*Real.pi) -
        (complexFibrePartitionHeatLineLogIntegral 𝔛 P H).re / (8*Real.pi) -
        (Module.finrank ℂ Harm : ℝ)) : ℂ) := by
  rw [complexFibreIntegratedSpectralZeta_zero 𝔛 P A H,
    complexFibreIntegratedHeatZeroIndex_card_harmonicKernel 𝔛 P A H]

end ArithCoh.Archimedean.AtlasPort