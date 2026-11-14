module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingLaplacianEigen

/-!
# M2: reverse transport of genuine unbounded Laplacian eigenvectors

The forward theorem constructs true domain-exact eigenvector transport under
a constant geometric area scaling. This module proves the reverse implication
using the same original closed dbar and adjoint (not a diagonal surrogate).
It is a separate compiler gate: no spectral enumeration, metric anomaly, or
GAGA input is hidden in the statement.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory TopologicalSpace Set

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale 𝔛 A c hc
local notation "E0" => ComplexFibreLineL2 𝔛 P A H
local notation "E1" => ComplexFibreLineL2 𝔛 P A1 H
local notation "F" => ComplexFibreFormL2 𝔛 P H
local notation "T0" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "T1" => complexFibreIntegratedDbarOperator 𝔛 P A1 H
local notation "U" => complexFibreLineL2AreaScaleUnitary 𝔛 P A H c hc
local notation "alpha" => (Real.sqrt c : ℂ)⁻¹
local notation "L0" => complexFibreIntegratedWeakLaplacianEigenspace 𝔛 P A H
local notation "L1" => complexFibreIntegratedWeakLaplacianEigenspace 𝔛 P A1 H

/-- The reverse adjoint factors are exactly c, not merely proportional to c. -/
theorem complexFibreAreaScaleAlpha_inv_mul_self (c0 : ℝ) (hc0 : 0 < c0) :
    ((Real.sqrt c0 : ℂ)⁻¹)⁻¹ * ((Real.sqrt c0 : ℂ)⁻¹)⁻¹ =
      (c0 : ℂ) := by
  have hsq : (Real.sqrt c0 : ℂ) ^ 2 = (c0 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt hc0.le
  simpa only [inv_inv, ← pow_two] using hsq

/-- Every genuine eigenvector of T_(cA)* T_(cA) with eigenvalue lam
returns through the original Hilbert unitary to an eigenvector of
T_A* T_A with eigenvalue c*lam; both unbounded domain witnesses are
derived, not supplied. -/
theorem complexFibreIntegratedWeakLaplacianEigen_areaScale_reverse
    (lam : ℂ) (x1 : E1) (hx : x1 ∈ L1 lam) :
    (U).symm x1 ∈ L0 ((c : ℂ) * lam) := by
  obtain ⟨hx1, hy1, he1⟩ :=
    (complexFibreIntegratedWeakLaplacianEigenspace_mem
      𝔛 P A1 H lam x1).mp hx
  let x0 : E0 := (U).symm x1
  have hU : U x0 = x1 := (U).apply_symm_apply x1
  have hx0 : x0 ∈ (T0).domain := by
    apply (complexFibreIntegratedDbarOperator_domain_areaScale_iff
      𝔛 P A H c hc x0).mpr
    rw [hU]
    exact hx1
  have hTval :
      T1 ⟨x1, hx1⟩ = alpha • T0 ⟨x0, hx0⟩ := by
    have ht :=
      complexFibreIntegratedDbarOperator_areaScale_apply
        𝔛 P A H c hc x0 hx0
    have hz :
        (⟨U x0,
          (complexFibreIntegratedDbarOperator_domain_areaScale_iff
            𝔛 P A H c hc x0).mp hx0⟩ : (T1).domain) =
            ⟨x1, hx1⟩ := Subtype.ext hU
    simpa only [hz] using ht
  let y : F := T1 ⟨x1, hx1⟩
  obtain ⟨hy0, hA0⟩ :=
    complexFibreIntegratedDbarAdjoint_areaScale_reverse
      𝔛 P A H c hc y hy1
  have hT0 : T0 ⟨x0, hx0⟩ = alpha⁻¹ • y := by
    have hα : alpha ≠ 0 := complexFibreAreaScaleAlpha_ne_zero c hc
    calc
      T0 ⟨x0, hx0⟩ =
          (alpha⁻¹ * alpha) • T0 ⟨x0, hx0⟩ := by
            rw [inv_mul_cancel₀ hα, one_smul]
      _ = alpha⁻¹ • (alpha • T0 ⟨x0, hx0⟩) := by rw [smul_smul]
      _ = alpha⁻¹ • y := by rw [← hTval]
  have hdom0 : T0 ⟨x0, hx0⟩ ∈ (T0).adjoint.domain := by
    rw [hT0]
    exact ((T0).adjoint.domain).smul_mem alpha⁻¹ hy0
  have hz :
      (⟨T0 ⟨x0, hx0⟩, hdom0⟩ : (T0).adjoint.domain) =
        alpha⁻¹ • (⟨y, hy0⟩ : (T0).adjoint.domain) :=
    Subtype.ext hT0
  have heq :
      (T0).adjoint ⟨T0 ⟨x0, hx0⟩, hdom0⟩ =
        ((c : ℂ) * lam) • x0 := by
    calc
      (T0).adjoint ⟨T0 ⟨x0, hx0⟩, hdom0⟩ =
          (T0).adjoint (alpha⁻¹ • (⟨y, hy0⟩ : (T0).adjoint.domain)) :=
        congrArg (fun z : (T0).adjoint.domain => (T0).adjoint z) hz
      _ = alpha⁻¹ • (T0).adjoint ⟨y, hy0⟩ :=
        LinearPMap.map_smul _ _ _
      _ = alpha⁻¹ • (alpha⁻¹ • (U).symm ((T1).adjoint ⟨y, hy1⟩)) := by
        rw [hA0]
      _ = alpha⁻¹ • (alpha⁻¹ • (U).symm (lam • x1)) := by
        rw [he1]
      _ = ((c : ℂ) * lam) • x0 := by
        calc
          _ = (alpha⁻¹ * (alpha⁻¹ * lam)) • x0 := by
            rw [((U).symm).map_smul, smul_smul, smul_smul, mul_assoc]
          _ = (((c : ℂ) * lam)) • x0 := by
            calc
              (alpha⁻¹ * (alpha⁻¹ * lam)) • x0 =
                  ((alpha⁻¹ * alpha⁻¹) * lam) • x0 := by rw [mul_assoc]
              _ = (((c : ℂ) * lam)) • x0 := by
                rw [complexFibreAreaScaleAlpha_inv_mul_self c hc]
  exact (complexFibreIntegratedWeakLaplacianEigenspace_mem
    𝔛 P A H ((c : ℂ) * lam) x0).mpr
      ⟨hx0, hdom0, heq⟩

end ArithCoh.Archimedean.AtlasPort