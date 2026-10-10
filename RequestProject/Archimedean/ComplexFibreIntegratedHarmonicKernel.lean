module

public import RequestProject.Archimedean.ComplexFibreIntegratedResolventSpectrum

/-! The zero-derivative subspace of the actual completed Dolbeault graph
is isometrically the eigenspace at one of its genuine weak resolvent.
The graph input and the Riesz weak solution are the two inverse maps.
Compactness of the actual resolvent therefore makes this harmonic kernel
finite dimensional. No smooth or coherent cohomology comparison is used. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedHarmonicKernelPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "S" => complexFibreIntegratedWeakSolution C σ hSmooth L P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth L P A H
local notation "Eig₁" => complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H (1 : ℂ)

/-- Harmonic elements in the genuine closed differential graph. -/
def complexFibreIntegratedHarmonicKernel : Submodule ℂ G :=
  LinearMap.ker (D).toLinearMap

local notation "Harm" => complexFibreIntegratedHarmonicKernel C σ hSmooth L P A H

theorem complexFibreIntegratedHarmonicKernel_mem (u : G) :
    u ∈ Harm ↔ D u = 0 := Iff.rfl

/-- A zero-derivative graph element already solves the weak equation for its input. -/
theorem complexFibreIntegratedWeakSolution_input_of_derivative_zero
    (u : G) (hu : D u = 0) : S (J u) = u := by
  symm
  apply complexFibreIntegratedWeakSolution_unique C σ hSmooth L P A H (J u) u
  intro v
  rw [hu,inner_zero_left,add_zero]

theorem complexFibreIntegratedWeakResolvent_input_of_derivative_zero
    (u : G) (hu : D u = 0) : R (J u) = J u := by
  change J (S (J u)) = J u
  rw [complexFibreIntegratedWeakSolution_input_of_derivative_zero C σ hSmooth L P A H u hu]

/-- The resolvent energy identity forces the differential of a fixed weak solution to vanish. -/
theorem complexFibreIntegratedWeakSolution_derivative_zero_of_fixed
    (f : E) (hf : R f = f) : D (S f) = 0 := by
  have he := complexFibreIntegratedWeakResolvent_energy C σ hSmooth L P A H f
  rw [hf] at he
  have hself : (inner ℂ f f).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [hself] at he
  have hz : ‖D (S f)‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem complexFibreIntegratedWeakResolvent_fixed_iff_graph_harmonic (f : E) :
    R f = f ↔ ∃ u : G, D u = 0 ∧ J u = f := by
  constructor
  · intro hf
    exact ⟨S f,complexFibreIntegratedWeakSolution_derivative_zero_of_fixed
      C σ hSmooth L P A H f hf,hf⟩
  · rintro ⟨u,hu,rfl⟩
    exact complexFibreIntegratedWeakResolvent_input_of_derivative_zero C σ hSmooth L P A H u hu

/-- The inclusion and weak solution give an isometry between the actual harmonic graph
kernel and the actual resolvent eigenspace at one. -/
def complexFibreIntegratedHarmonicKernelEquivResolventOne : Harm ≃ₗᵢ[ℂ] Eig₁ where
  toLinearEquiv :=
    { toFun := fun u => ⟨J u.val,by
        apply Module.End.mem_eigenspace_iff.mpr
        simpa only [one_smul] using
          complexFibreIntegratedWeakResolvent_input_of_derivative_zero C σ hSmooth L P A H
            u.val u.property⟩
      invFun := fun f => ⟨S f.val,by
        apply complexFibreIntegratedWeakSolution_derivative_zero_of_fixed C σ hSmooth L P A H f.val
        simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp f.property⟩
      left_inv := by
        intro u
        apply Subtype.ext
        exact complexFibreIntegratedWeakSolution_input_of_derivative_zero C σ hSmooth L P A H
          u.val u.property
      right_inv := by
        intro f
        apply Subtype.ext
        change R f.val = f.val
        simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp f.property
      map_add' := by
        intro u v
        apply Subtype.ext
        exact map_add J u.val v.val
      map_smul' := by
        intro c u
        apply Subtype.ext
        exact map_smul J c u.val }
  norm_map' := by
    intro u
    change ‖J u.val‖ = ‖u.val‖
    have hs := complexFibreIntegratedGlobalGraph_norm_sq C σ hSmooth L P A H u.val
    have hu : D u.val = 0 := u.property
    rw [hu,norm_zero,zero_pow two_ne_zero,add_zero] at hs
    nlinarith [norm_nonneg (J u.val),norm_nonneg u.val]

@[simp] theorem complexFibreIntegratedHarmonicKernelEquivResolventOne_apply (u : Harm) :
    ((complexFibreIntegratedHarmonicKernelEquivResolventOne C σ hSmooth L P A H u) : E) = J u.val := rfl

@[simp] theorem complexFibreIntegratedHarmonicKernelEquivResolventOne_symm_apply (f : Eig₁) :
    (((complexFibreIntegratedHarmonicKernelEquivResolventOne C σ hSmooth L P A H).symm f) : G) = S f.val := rfl

/-- Finite dimensionality is inherited from the nonzero eigenspace of the compact resolvent. -/
theorem complexFibreIntegratedHarmonicKernel_finiteDimensional : FiniteDimensional ℂ Harm := by
  letI : FiniteDimensional ℂ Eig₁ :=
    complexFibreIntegratedResolventEigenspace_finiteDimensional C σ hSmooth L P A H 1 one_ne_zero
  let e := complexFibreIntegratedHarmonicKernelEquivResolventOne C σ hSmooth L P A H
  exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

theorem complexFibreIntegratedHarmonicKernel_finrank :
    Module.finrank ℂ Harm = Module.finrank ℂ Eig₁ :=
  (complexFibreIntegratedHarmonicKernelEquivResolventOne C σ hSmooth L P A H).toLinearEquiv.finrank_eq

end ArithCoh.Archimedean
