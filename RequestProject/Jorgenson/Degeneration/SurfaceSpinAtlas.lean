module
public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentials
public import Mathlib.Topology.VectorBundle.Basic

/-! Genuine holomorphic spin transition data on the SAME finite surface atlas.
The square law is the original covector derivative law. The resulting line is
constructed as a Mathlib vector bundle; existence of spin data is not asserted here. -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface Conformal
universe u
variable {M : Type u} [TopologicalSpace M]

structure SpinAtlas (S : FiniteHolAtlas M) where
  change : S.ι → S.ι → M → ℂ
  holomorphic : ∀ i j, DifferentiableOn ℂ (fun z => change i j ((S.chart j).symm z))
    (transition S.chart j i).source
  self : ∀ i x, x ∈ (S.chart i).source → change i i x = 1
  comp : ∀ i j k x, x ∈ (S.chart i).source ∩ (S.chart j).source ∩ (S.chart k).source →
    change j k x * change i j x = change i k x
  square : ∀ i j x, x ∈ (S.chart i).source ∩ (S.chart j).source →
    change i j x ^ 2 = deriv (transition S.chart j i) ((S.chart j) x)

namespace SpinAtlas
variable {S : FiniteHolAtlas M} (P : SpinAtlas S)

theorem change_continuousOn (i j : S.ι) :
    ContinuousOn (P.change i j) ((S.chart i).source ∩ (S.chart j).source) := by
  have hc : ContinuousOn (S.chart j) ((S.chart i).source ∩ (S.chart j).source) :=
    (S.chart j).continuousOn.mono (fun _ h => h.2)
  have hm : MapsTo (S.chart j) ((S.chart i).source ∩ (S.chart j).source)
      (transition S.chart j i).source := by
    intro x hx
    refine ⟨(S.chart j).map_source hx.2,?_⟩
    change (S.chart j).symm ((S.chart j) x) ∈ (S.chart i).source
    rw [(S.chart j).left_inv hx.2]
    exact hx.1
  have h := (P.holomorphic i j).continuousOn.comp hc hm
  apply h.congr
  intro x hx
  change P.change i j x = P.change i j ((S.chart j).symm ((S.chart j) x))
  rw [(S.chart j).left_inv hx.2]

def bundleCore : VectorBundleCore ℂ M ℂ S.ι where
  baseSet i := (S.chart i).source
  isOpen_baseSet i := (S.chart i).open_source
  indexAt x := (S.cover x).choose
  mem_baseSet_at x := (S.cover x).choose_spec
  coordChange i j x := P.change i j x • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x hx v := by simp only [P.self i x hx,one_smul,ContinuousLinearMap.id_apply]
  continuousOn_coordChange i j := (P.change_continuousOn i j).smul continuousOn_const
  coordChange_comp i j k x hx v := by
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
    rw [← mul_assoc,P.comp i j k x hx]

abbrev Fiber := P.bundleCore.Fiber

/-- Exact square of the actual constructed line coordinate change, at every
original atlas overlap point and every genuine scalar fibre coordinate. -/
theorem bundleCore_change_square (i j : S.ι) (x : M)
    (hx : x ∈ (S.chart i).source ∩ (S.chart j).source) (v : ℂ) :
    (P.bundleCore.coordChange i j x v) ^ 2 =
      deriv (transition S.chart j i) ((S.chart j) x) * v ^ 2 := by
  change (P.change i j x * v) ^ 2 = _
  rw [mul_pow,P.square i j x hx]

end SpinAtlas
end ArithCoh.Jorgenson.Degeneration.SpinGeometry
