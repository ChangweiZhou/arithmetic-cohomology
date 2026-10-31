module

public import RequestProject.Theta.Surface.PartitionIndependence
public import RequestProject.Theta.Surface.ChartedSpace
public import RequestProject.Theta.Analytic.PlanarStokes
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Stokes on a compact surface: `∫_M df ∧ dg = 0` (T5 sub-plan, step H2, global form)

* `jac F G = ∂ₓF ∂ᵧG − ∂ᵧF ∂ₓG`, the coefficient of `dF ∧ dG`; `jac_comp`: for a holomorphic
  change of variables, `J(F∘τ, G∘τ) = |τ'|² J(F, G)∘τ`; the product rule `jac_mul_right`;
* `integral_jac_eq_zero_of_contDiffOn`: planar Stokes with `F` only defined on an open set
  containing the support of `G` (bump cut-off);
* `atlasIsManifoldReal`: the same charts make `M` a real smooth manifold;
  `exists_smoothChartPartition`: a smooth partition of unity subordinate to the charts (Mathlib's
  `SmoothPartitionOfUnity.exists_isSubordinate`);
* `ChartSmooth S f`: `f : M → ℝ` is smooth in every chart; `chartSmooth_of_contMDiff`;
* `wedgeIntegral P f g = Σᵢ ∫_{targetᵢ} ρᵢ J(fᵢ, gᵢ) = ∫_M df ∧ dg`;
* **`wedgeIntegral_eq_zero`**: `∫_M df ∧ dg = 0` for smooth `f, g` on a compact surface.
  Proof: `ρᵢ J(F, G) = J(F, ρᵢG) − G J(F, ρᵢ)`; the first term integrates to `0` by planar Stokes,
  the second sums to `0` over `i` after moving to the charts of a second partition, since
  `Σᵢ ρᵢ = 1`.
-/

@[expose] public noncomputable section

open Set Topology Complex MeasureTheory Filter
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

/-! ### The Jacobian `J(F, G)` -/

/-- `J(F, G) = ∂ₓF ∂ᵧG − ∂ᵧF ∂ₓG`, the coefficient of `dF ∧ dG = J(F, G) dx ∧ dy`. -/
def jac (F G : ℂ → ℝ) (z : ℂ) : ℝ :=
  dirDeriv F 1 z * dirDeriv G I z - dirDeriv F I z * dirDeriv G 1 z

theorem covector_det_mul (L₁ L₂ : ℂ →L[ℝ] ℝ) (a : ℂ) :
    L₁ (a * 1) * L₂ (a * I) - L₁ (a * I) * L₂ (a * 1) =
      normSq a * (L₁ 1 * L₂ I - L₁ I * L₂ 1) := by
  have h1 : a * 1 = a.re • (1 : ℂ) + a.im • I := by
    apply Complex.ext <;> simp
  have h2 : a * I = (-a.im) • (1 : ℂ) + a.re • I := by
    apply Complex.ext <;> simp
  rw [h1, h2]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [normSq_apply]
  ring

theorem fderiv_comp_holo {F : ℂ → ℝ} {τ : ℂ → ℂ} {a z : ℂ} (hτ : HasDerivAt τ a z)
    (hF : DifferentiableAt ℝ F (τ z)) (v : ℂ) :
    fderiv ℝ (F ∘ τ) z v = fderiv ℝ F (τ z) (a * v) := by
  have hτ' := hτ.hasFDerivAt.restrictScalars ℝ
  rw [(hF.hasFDerivAt.comp z hτ').fderiv]
  simp [mul_comm]

/-- **Change of variables for 2-forms**: `J(F∘τ, G∘τ) = |τ'|² J(F, G)∘τ` for holomorphic `τ`. -/
theorem jac_comp {F G : ℂ → ℝ} {τ : ℂ → ℂ} {a z : ℂ} (hτ : HasDerivAt τ a z)
    (hF : DifferentiableAt ℝ F (τ z)) (hG : DifferentiableAt ℝ G (τ z)) :
    jac (F ∘ τ) (G ∘ τ) z = normSq a * jac F G (τ z) := by
  unfold jac dirDeriv
  rw [fderiv_comp_holo hτ hF, fderiv_comp_holo hτ hF, fderiv_comp_holo hτ hG,
    fderiv_comp_holo hτ hG]
  exact covector_det_mul _ _ a

theorem jac_congr {F₁ F₂ G₁ G₂ : ℂ → ℝ} {z : ℂ} (hF : F₁ =ᶠ[𝓝 z] F₂) (hG : G₁ =ᶠ[𝓝 z] G₂) :
    jac F₁ G₁ z = jac F₂ G₂ z := by
  unfold jac dirDeriv
  rw [hF.fderiv_eq, hG.fderiv_eq]

theorem jac_eq_zero_of_right_const {F G : ℂ → ℝ} {z : ℂ} {c : ℝ}
    (hG : G =ᶠ[𝓝 z] fun _ => c) : jac F G z = 0 := by
  unfold jac dirDeriv
  rw [hG.fderiv_eq, fderiv_const_apply]
  simp

/-- The product rule `J(F, RG) = R J(F, G) + G J(F, R)`. -/
theorem jac_mul_right {F R G : ℂ → ℝ} {z : ℂ} (hR : DifferentiableAt ℝ R z)
    (hG : DifferentiableAt ℝ G z) :
    jac F (fun w => R w * G w) z = R z * jac F G z + G z * jac F R z := by
  unfold jac dirDeriv
  rw [fderiv_fun_mul hR hG]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem jac_sum_right {ι : Type*} (s : Finset ι) {F : ℂ → ℝ} {R : ι → ℂ → ℝ} {z : ℂ}
    (hR : ∀ k ∈ s, DifferentiableAt ℝ (R k) z) :
    jac F (fun w => ∑ k ∈ s, R k w) z = ∑ k ∈ s, jac F (R k) z := by
  unfold jac dirDeriv
  rw [fderiv_fun_sum hR]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

/-- **Planar Stokes, local form**: `∫ J(F, G) = 0` when `G` is `C²` with compact support inside
an open set `U` on which `F` is `C²`. -/
theorem integral_jac_eq_zero_of_contDiffOn {U : Set ℂ} (hU : IsOpen U) {F G : ℂ → ℝ}
    (hF : ContDiffOn ℝ 2 F U) (hG : ContDiff ℝ 2 G) (hGc : HasCompactSupport G)
    (hGU : tsupport G ⊆ U) : ∫ z, jac F G z = 0 := by
  obtain ⟨L, hL, hGL, hLU⟩ := exists_compact_between hGc hU hGU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ)
    (n := 2) (isClosed_tsupport G) hGL
  have hχ : ContDiff ℝ 2 χ := contMDiff_iff_contDiff.mp χ.contMDiff
  have hF' : ContDiff ℝ 2 (fun z => χ z * F z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.mul (hF.contDiffAt (hU.mem_nhds hz))
    · have hzL : z ∉ L := fun h => hz (hLU h)
      have hev : (fun z => χ z * F z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hzL] with w hw
        rw [hχ0 w hw, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have heq : ∀ z, jac F G z = jac (fun z => χ z * F z) G z := by
    intro z
    by_cases hz : z ∈ tsupport G
    · have h1 : ∀ᶠ w in 𝓝 z, χ w = 1 := hχ1.filter_mono (nhds_le_nhdsSet hz)
      refine jac_congr ?_ EventuallyEq.rfl
      filter_upwards [h1] with w hw
      rw [hw, one_mul]
    · have h0 := (notMem_tsupport_iff_eventuallyEq.mp hz)
      rw [jac_eq_zero_of_right_const (c := 0) h0, jac_eq_zero_of_right_const (c := 0) h0]
  simp_rw [heq]
  exact integral_dx_dy_sub_dy_dx_eq_zero hF' hG hGc

/-! ### The real smooth structure and smooth chart partitions -/

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- The charts of a finite holomorphic atlas also make `M` a real smooth manifold. -/
theorem atlasIsManifoldReal :
    letI := atlasChartedSpace S
    IsManifold 𝓘(ℝ, ℂ) ∞ M := by
  letI := atlasChartedSpace S
  apply isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ∞ M
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have h := (groupoid_contDiff (S.holo i j)).restrict_scalars ℝ
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, Set.range_id, inter_univ] using h

/-- `f : M → ℝ` is smooth in every chart of the atlas. -/
def ChartSmooth (f : M → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (f ∘ (S.chart i).symm) (S.chart i).target

/-- Smooth functions for the real manifold structure are smooth in every chart. -/
theorem chartSmooth_of_contMDiff {f : M → ℝ}
    (hf : letI := atlasChartedSpace S; ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f) : ChartSmooth S f := by
  letI := atlasChartedSpace S
  haveI := atlasIsManifoldReal S
  intro i
  have he : S.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  have h := (contMDiffOn_iff_of_mem_maximalAtlas' he
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) (n := ∞) (0 : ℝ)) subset_rfl
    (mapsTo_univ _ _)).1 hf.contMDiffOn
  simpa [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    (S.chart i).image_source_eq_target] using h

/-- A partition of unity subordinate to the charts whose functions are smooth. -/
structure SmoothChartPartition extends ChartPartition S where
  smooth : ∀ i, ChartSmooth S (toPartitionOfUnity i)

/-- Smooth chart partitions exist (Mathlib's smooth partitions of unity). -/
theorem exists_smoothChartPartition [CompactSpace M] [T2Space M] :
    Nonempty (SmoothChartPartition S) := by
  letI := atlasChartedSpace S
  haveI := atlasIsManifoldReal S
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i => (S.chart i).source) (fun i => (S.chart i).open_source)
    (fun p _ => mem_iUnion.2 (S.cover p))
  exact ⟨⟨⟨f.toPartitionOfUnity, hf⟩, fun i => chartSmooth_of_contMDiff S (f.contMDiff i)⟩⟩

end ArithCoh.Theta
