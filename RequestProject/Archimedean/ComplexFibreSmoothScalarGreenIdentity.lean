module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian

/-!
# Global smooth Green and energy identities for the actual scalar Laplacian

The actual scalar adjoint graph, proved by compact-test integration by parts
and smooth graph density, gives the global sesquilinear Green identity. Its
left side is the genuine scalar Borel-area integral on the original complex
fibre; its right side is the independently specified scalar-form integral.
The literal positive T* T and its exact `2/π` Faltings scaling have those
identities on every original global smooth scalar, with no domain premise.

This is the closed-surface Green identity, not a Green inverse. Canonical
area, connectedness and constants, inverse normalization, and logarithmic
singularity remain later gates. The smooth-domain input retains its exact
publication-held chart-test decomposition dependency.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothScalarGreenPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance smoothScalarGreenPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance smoothScalarGreenPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "T" => complexFibreScalarClosedDbar C σ hSmooth P A
local notation "Lscalar" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "J" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
local notation "B" => complexFibreSmoothScalarFormToL2 C σ hSmooth P
local notation "D" => complexFibreGlobalScalarDbar C σ hSmooth
local notation "L" => complexFibreSmoothScalarLaplacian C σ hSmooth A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- Genuine scalar L2 Green identity, deduced from the actual adjoint graph
and the actual smooth dbar graph, with both functions globally smooth. -/
theorem complexFibreSmoothScalarLaplacian_green_inner
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ⟪J f, J (L g)⟫_ℂ = ⟪B (D f), B (D g)⟫_ℂ := by
  have hg := complexFibreScalarDbarAdjoint_graph_ofSmooth C σ hSmooth P A (D g)
  change (B (D g), J (L g)) ∈ (T).adjoint.graph at hg
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint
      (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A),
    Submodule.mem_adjoint_iff] at hg
  have hf : (J f, B (D f)) ∈ (T).graph := by
    rw [complexFibreScalarClosedDbar_graph]
    exact complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A f
  exact (sub_eq_zero.mp (hg (J f) (B (D f)) hf)).symm

/-- The actual T* T pairing equals the original form pairing on its proved
smooth domain. No abstract pairing compatibility or second-domain premise
is supplied by the caller. -/
theorem complexFibreScalarPositiveDbar_smooth_green
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ⟪J f, Lscalar ⟨J g,
      complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A g⟩⟫_ℂ =
      complexFibreIntegratedScalarFormPairing C σ hSmooth P (D f) (D g) := by
  rw [complexFibreScalarPositiveDbar_smooth_laplacian,
    complexFibreSmoothScalarLaplacian_green_inner,
    complexFibreSmoothScalarFormToL2_inner]

/-- Global integration by parts over the actual original complex fibre,
using its genuine scalar area measure and literal scalar-form chart integral. -/
theorem complexFibreSmoothScalarLaplacian_green_integral
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, star (f.val p) * (L g).val p ∂μ) =
      complexFibreIntegratedScalarFormPairing C σ hSmooth P (D f) (D g) := by
  rw [← complexFibreIntegratedLinePairing_global_scalar C σ hSmooth P A f (L g),
    ← complexFibreSmoothScalarToAreaL2_inner C σ hSmooth P A f (L g),
    complexFibreSmoothScalarLaplacian_green_inner,
    complexFibreSmoothScalarFormToL2_inner]

/-- The precise Faltings scaling of the global smooth Green identity. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_green_integral
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, star (f.val p) * (LF g).val p ∂μ) =
      (2 / (Real.pi : ℂ)) *
        complexFibreIntegratedScalarFormPairing C σ hSmooth P (D f) (D g) := by
  rw [← complexFibreIntegratedLinePairing_global_scalar C σ hSmooth P A f (LF g),
    ← complexFibreSmoothScalarToAreaL2_inner C σ hSmooth P A f (LF g),
    complexFibreSmoothScalarFaltingsLaplacian, map_smul, inner_smul_right,
    complexFibreSmoothScalarLaplacian_green_inner,
    complexFibreSmoothScalarFormToL2_inner]

/-- The actual scaled T* T, rather than just its differential expression,
has the same exact global scalar/form Green pairing. -/
theorem complexFibreScalarPositiveDbar_smooth_faltings_green
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ⟪J f, (2 / (Real.pi : ℂ)) • Lscalar ⟨J g,
      complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A g⟩⟫_ℂ =
      (2 / (Real.pi : ℂ)) *
        complexFibreIntegratedScalarFormPairing C σ hSmooth P (D f) (D g) := by
  rw [inner_smul_right, complexFibreScalarPositiveDbar_smooth_green]

/-- The unscaled scalar Green integral is exactly the real literal dbar
energy, including its vanishing imaginary part. -/
theorem complexFibreSmoothScalarLaplacian_energy_integral
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, star (f.val p) * (L f).val p ∂μ) =
      (complexFibreScalarDbarEnergy C σ hSmooth P f : ℂ) := by
  rw [complexFibreSmoothScalarLaplacian_green_integral,
    complexFibreIntegratedScalarFormPairing_dbar_self]

/-- The Faltings energy has exactly the `2/π` multiplier of the original
half-normalized dbar energy. -/
theorem complexFibreSmoothScalarFaltingsLaplacian_energy_integral
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, star (f.val p) * (LF f).val p ∂μ) =
      (2 / (Real.pi : ℂ)) * (complexFibreScalarDbarEnergy C σ hSmooth P f : ℂ) := by
  rw [complexFibreSmoothScalarFaltingsLaplacian_green_integral,
    complexFibreIntegratedScalarFormPairing_dbar_self]

/-- Positivity of the actual area integral follows from the proved literal
form-completion norm, with no independent energy-positivity assumption. -/
theorem complexFibreSmoothScalarLaplacian_energy_nonneg
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    0 ≤ (∫ p, star (f.val p) * (L f).val p ∂μ).re := by
  rw [complexFibreSmoothScalarLaplacian_energy_integral]
  change 0 ≤ complexFibreScalarDbarEnergy C σ hSmooth P f
  rw [← complexFibreSmoothScalarDbar_norm_sq C σ hSmooth P f]
  exact sq_nonneg _

end ArithCoh.Archimedean
