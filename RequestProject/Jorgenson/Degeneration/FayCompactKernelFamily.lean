module

public import RequestProject.Jorgenson.Degeneration.FayWeakHolomorphicCircle
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.CompactOpen

/-! # Compact scalar kernel families as actual Banach-valued functions

Currying a jointly continuous scalar kernel on a compact parameter space gives
norm continuity. Scalar holomorphy then gives Banach holomorphy by the proved
vector Cauchy formula. Values outside the continuity locus are totalized by zero.
-/

@[expose] public noncomputable section

open Set Topology
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

universe u v
variable {K : Type u} [TopologicalSpace K] [CompactSpace K]

def compactKernelFamily (H : ℂ → K → ℂ) (z : ℂ) : K →ᵇ ℂ :=
  ContinuousMap.linearIsometryBoundedOfCompact K ℂ ℂ (ContinuousMap.mkD (H z) 0)

theorem compactKernelFamily_apply (H : ℂ → K → ℂ) {U : Set ℂ}
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ univ)) {z : ℂ} (hz : z ∈ U) (t : K) :
    compactKernelFamily H z t = H z t := by
  have hc : Continuous (H z) := hH.comp_continuous (Continuous.prodMk_right z)
    (fun _ => ⟨hz, mem_univ _⟩)
  change (ContinuousMap.mkD (H z) 0) t = H z t
  exact ContinuousMap.mkD_apply_of_continuous hc

theorem compactKernelFamily_continuousOn (H : ℂ → K → ℂ) {U : Set ℂ}
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ univ)) :
    ContinuousOn (compactKernelFamily H) U := by
  exact (ContinuousMap.linearIsometryBoundedOfCompact K ℂ ℂ).continuous.comp_continuousOn
    (ContinuousMap.continuousOn_mkD_of_uncurry H 0 hH)

theorem compactKernelFamily_holomorphic (H : ℂ → K → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hH : ContinuousOn (Function.uncurry H) (U ×ˢ univ))
    (hs : ∀ t, DifferentiableOn ℂ (fun z => H z t) U) :
    DifferentiableOn ℂ (compactKernelFamily H) U := by
  apply boundedFamily_holomorphic_open _ hU (compactKernelFamily_continuousOn H hH)
  intro t
  apply (hs t).congr
  intro z hz
  exact compactKernelFamily_apply H hH hz t

variable {L : Type v} [TopologicalSpace L]

/-- Fixed continuous precomposition is a bounded linear map on the actual
bounded-function Banach spaces. -/
def precomposeBoundedCLM (g : C(L, K)) : (K →ᵇ ℂ) →L[ℂ] (L →ᵇ ℂ) where
  toFun f := f.compContinuous g
  map_add' f h := by ext t; rfl
  map_smul' c f := by ext t; rfl
  cont := BoundedContinuousFunction.continuous_compContinuous g

omit [CompactSpace K] in
@[simp] theorem precomposeBoundedCLM_apply (g : C(L, K)) (f : K →ᵇ ℂ) (t : L) :
    precomposeBoundedCLM g f t = f (g t) := rfl

end ArithCoh.Jorgenson.Degeneration.Fay
