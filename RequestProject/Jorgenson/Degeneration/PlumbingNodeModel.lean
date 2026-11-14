module

public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The local semistable total-space model zw = τ

This is the local neck model for the existing plumbing family, including
τ=0. Its nonzero fibers are identified with the already constructed neck;
it does not replace the global carrier `Plumbing.Fiber`.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- Parameter disk including the nodal value zero. -/
def nodeParameterDisk : Opens ℂ := ⟨Metric.ball 0 (1 / 16), Metric.isOpen_ball⟩

def Parameter.toNodeParameter (τ : Parameter) : nodeParameterDisk :=
  ⟨τ.value, by simpa [nodeParameterDisk, Metric.mem_ball, dist_zero_right] using τ.small⟩

def nodeZero : nodeParameterDisk := ⟨0, by norm_num [nodeParameterDisk, Metric.mem_ball]⟩

/-- Open local total space: two node coordinates with small product. -/
def nodeTotalDomain : Opens (ℂ × ℂ) :=
  ⟨{p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1 ∧ ‖p.1 * p.2‖ < 1 / 16},
    (isOpen_lt (continuous_fst.norm) continuous_const).inter
      ((isOpen_lt (continuous_snd.norm) continuous_const).inter
        (isOpen_lt ((continuous_fst.mul continuous_snd).norm) continuous_const))⟩

def nodeProjection (p : nodeTotalDomain) : nodeParameterDisk :=
  ⟨p.val.1 * p.val.2, by simpa [nodeParameterDisk, Metric.mem_ball, dist_zero_right] using p.property.2.2⟩

theorem nodeProjection_continuous : Continuous nodeProjection :=
  ((continuous_fst.comp continuous_subtype_val).mul
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The fiber of the actual product projection in the local total space. -/
abbrev NodeFiber (τ : nodeParameterDisk) := {p : nodeTotalDomain // nodeProjection p = τ}

/-- The product projection is holomorphic as an actual map on ℂ². -/
theorem nodeProduct_holomorphic : ContDiff ℂ ∞ (fun p : ℂ × ℂ => p.1 * p.2) :=
  contDiff_fst.mul contDiff_snd

/-- The central fiber is precisely the union of the two coordinate axes
inside the open local total space. -/
theorem node_central_fiber_iff (p : nodeTotalDomain) :
    nodeProjection p = nodeZero ↔ p.val.1 = 0 ∨ p.val.2 = 0 := by
  rw [Subtype.ext_iff]
  exact mul_eq_zero

/-- An old annular neck point determines its two actual node coordinates. -/
def neckToNodeFiber (τ : Parameter) (z : τ.neck) : NodeFiber τ.toNodeParameter := by
  have hz0 : (z : ℂ) ≠ 0 := norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt z.property.1)
  have hprod : (z : ℂ) * (τ.value / z) = τ.value := by field_simp
  refine ⟨⟨((z : ℂ), τ.value / z), ⟨z.property.2, (neckSwap_mem τ z.property).2, ?_⟩⟩, ?_⟩
  · rw [hprod]
    exact τ.small
  · exact Subtype.ext hprod

/-- Nonzero product forces both local node coordinates to be nonzero. -/
theorem nodeFiber_fst_ne_zero (τ : Parameter) (p : NodeFiber τ.toNodeParameter) : p.val.val.1 ≠ 0 := by
  have he : p.val.val.1 * p.val.val.2 = τ.value := congrArg Subtype.val p.property
  intro h
  rw [h, zero_mul] at he
  exact τ.nonzero he.symm

def nodeFiberToNeck (τ : Parameter) (p : NodeFiber τ.toNodeParameter) : τ.neck := by
  have he : p.val.val.1 * p.val.val.2 = τ.value := congrArg Subtype.val p.property
  refine ⟨p.val.val.1, ?_, p.val.property.1⟩
  rw [← he, norm_mul]
  have hn : 0 < ‖p.val.val.1‖ := norm_pos_iff.mpr (nodeFiber_fst_ne_zero τ p)
  nlinarith [p.val.property.2.1]

theorem neckToNodeFiber_continuous (τ : Parameter) : Continuous (neckToNodeFiber τ) := by
  have hd : Continuous (fun z : τ.neck => τ.value / (z : ℂ)) :=
    continuous_const.div continuous_subtype_val (fun z =>
      norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt z.property.1))
  exact ((continuous_subtype_val.prodMk hd).subtype_mk _).subtype_mk _

theorem nodeFiberToNeck_continuous (τ : Parameter) : Continuous (nodeFiberToNeck τ) :=
  (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- The local nonzero fiber is the existing neck, by an explicit
homeomorphism, rather than a second assumed plumbing annulus. -/
def neckNodeFiberHomeomorph (τ : Parameter) : τ.neck ≃ₜ NodeFiber τ.toNodeParameter where
  toFun := neckToNodeFiber τ
  invFun := nodeFiberToNeck τ
  left_inv z := Subtype.ext rfl
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change τ.value / p.val.val.1 = p.val.val.2
      apply (div_eq_iff (nodeFiber_fst_ne_zero τ p)).mpr
      have he : p.val.val.1 * p.val.val.2 = τ.value := congrArg Subtype.val p.property
      rw [mul_comm]
      exact he.symm
  continuous_toFun := neckToNodeFiber_continuous τ
  continuous_invFun := nodeFiberToNeck_continuous τ

/-- Actual differential of the polynomial total-space projection. -/
theorem nodeProduct_hasFDerivAt (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => q.1 * q.2)
      (p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
  hasFDerivAt_fst.mul hasFDerivAt_snd

/-- The product projection has its only critical point at the node. -/
theorem nodeProduct_deriv_eq_zero_iff (p : ℂ × ℂ) :
    fderiv ℂ (fun q : ℂ × ℂ => q.1 * q.2) p = 0 ↔ p = (0, 0) := by
  rw [(nodeProduct_hasFDerivAt p).fderiv]
  constructor
  · intro h
    have hf := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (1, 0)) h
    have hs := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (0, 1)) h
    apply Prod.ext
    · simpa using hs
    · simpa using hf
  · rintro rfl
    change (0 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ +
      (0 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ = 0
    apply ContinuousLinearMap.ext
    intro q
    change (0 : ℂ) * q.2 + (0 : ℂ) * q.1 = 0
    ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
