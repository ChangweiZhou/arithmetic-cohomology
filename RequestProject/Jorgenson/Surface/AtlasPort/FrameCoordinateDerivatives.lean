module

public import RequestProject.Jorgenson.Surface.AtlasPort.Core
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Actual frame-coordinate derivative cocycles

Analyticity is already proved for the curve's chart transitions. Their literal
inverse and composition laws now imply the derivative cocycle, inverse-product
identity, and nonvanishing. These are the coordinate factors needed for area
densities and global patch measure comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreFrameTransition_hasDerivAt
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    HasDerivAt
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j))
      (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) z :=
  ((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j) z hz).differentiableAt.hasDerivAt

theorem complexFibreFrameTransition_deriv_self
    (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 i)) z = 1 := by
  let φ := complexFibreLineFrameChart 𝔛 i
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ φ.target := φ.open_target.mem_nhds hz
  have heq : (φ.symm.trans φ : ℂ → ℂ) =ᶠ[𝓝 z] id :=
    hmem.mono (fun w hw => φ.right_inv hw)
  exact ((hasDerivAt_id z).congr_of_eventuallyEq heq).deriv

theorem complexFibreFrameTransition_deriv_cocycle
    (i j k : 𝔛.ι) {z : ℂ}
    (hij : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source)
    (hik : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k)).source) :
    deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k)) z =
      deriv ((complexFibreLineFrameChart 𝔛 j).symm.trans
        (complexFibreLineFrameChart 𝔛 k))
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z) *
      deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z := by
  let φ := complexFibreLineFrameChart 𝔛
  let T := fun a b => (φ a).symm.trans (φ b)
  have hpj : (φ i).symm z ∈ (φ j).source := hij.2
  have hpk : (φ i).symm z ∈ (φ k).source := hik.2
  have hjk : T i j z ∈ (T j k).source := by
    refine ⟨(φ j).map_source hpj, ?_⟩
    change (φ j).symm ((φ j) ((φ i).symm z)) ∈ (φ k).source
    rw [(φ j).left_inv hpj]
    exact hpk
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ (T i j).source ∩ (T i k).source :=
    ((T i j).open_source.inter (T i k).open_source).mem_nhds ⟨hij, hik⟩
  have heq : (T i k : ℂ → ℂ) =ᶠ[𝓝 z] (T j k ∘ T i j) := by
    filter_upwards [hmem] with w hw
    have hpjw : (φ i).symm w ∈ (φ j).source := hw.1.2
    change (φ k) ((φ i).symm w) = (φ k) ((φ j).symm ((φ j) ((φ i).symm w)))
    rw [(φ j).left_inv hpjw]
  have hd := (complexFibreFrameTransition_hasDerivAt 𝔛 j k hjk).comp z
    (complexFibreFrameTransition_hasDerivAt 𝔛 i j hij)
  exact (hd.congr_of_eventuallyEq heq).deriv

theorem complexFibreFrameTransition_deriv_inverse_product
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    deriv ((complexFibreLineFrameChart 𝔛 j).symm.trans
      (complexFibreLineFrameChart 𝔛 i))
        (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) *
      deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z = 1 := by
  have h := complexFibreFrameTransition_deriv_cocycle 𝔛 i j i hz
    ⟨hz.1, (complexFibreLineFrameChart 𝔛 i).map_target hz.1⟩
  rw [complexFibreFrameTransition_deriv_self 𝔛 i hz.1] at h
  exact h.symm

theorem complexFibreFrameTransition_deriv_ne_zero
    (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) z ≠ 0 := by
  intro hzero
  have h := complexFibreFrameTransition_deriv_inverse_product 𝔛 i j hz
  rw [hzero, mul_zero] at h
  exact zero_ne_one h

end ArithCoh.Archimedean.AtlasPort