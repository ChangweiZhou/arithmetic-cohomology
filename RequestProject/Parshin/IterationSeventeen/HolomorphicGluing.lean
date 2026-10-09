import RequestProject.Parshin.IterationSeventeen.PolynomialCenters
import Mathlib.Analysis.Calculus.ImplicitContDiff

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Filter Set
open scoped Topology
namespace ArithCoh.Parshin.IterationSeventeen

/-- A nonzero actual partial derivative supplies the bijectivity input of
the complex implicit function theorem. -/
theorem implicit_data_of_partial (f : ℂ × ℂ → ℂ) (x y d : ℂ)
    (hc : ContDiffAt ℂ 1 f (x,y))
    (hd : HasDerivAt (fun z => f (x,z)) d y) (hne : d≠0) :
    IsContDiffImplicitAt 1 f (fderiv ℂ f (x,y)) (x,y) := by
  have hf := hc.differentiableAt (by norm_num : (1:WithTop ℕ∞) ≠ 0)
  have hp : HasFDerivAt (fun z : ℂ => (x,z))
      (ContinuousLinearMap.inr ℂ ℂ ℂ) y := by
    convert (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y) using 1 <;>
      ext z <;> simp
  have hpart := hf.hasFDerivAt.comp y hp
  have heq := hpart.unique hd.hasFDerivAt
  refine ⟨hf.hasFDerivAt,hc,?_,by norm_num⟩
  rw [heq]
  change Function.Bijective (fun z : ℂ => z*d)
  constructor
  · intro a b hab
    exact mul_right_cancel₀ hne hab
  · intro a
    exact ⟨a/d,div_mul_cancel₀ a hne⟩

/-- Glue a uniquely selected root to the actual local implicit function.
The hypotheses are local polynomial smoothness, a simple zero, and unique
root selection on a domain. They do not assert differentiability of g. -/
theorem differentiable_selected_root (f : ℂ × ℂ → ℂ) (g : ℂ → ℂ)
    (D : Set ℂ) (hD : IsOpen D) (q : ℂ) (r : ℝ) (x : ℂ)
    (hx : x∈D) (hc : ContDiffAt ℂ 1 f (x,g x)) (d : ℂ)
    (hd : HasDerivAt (fun z => f (x,z)) d (g x)) (hne : d≠0)
    (hinterior : ‖g x-q‖<r)
    (hroot : ∀ a∈D, f (a,g a)=0)
    (huniq : ∀ a∈D, ∀ z, ‖z-q‖≤r → f (a,z)=0 → z=g a) :
    DifferentiableAt ℂ g x := by
  let h := implicit_data_of_partial f x (g x) d hc hd hne
  have hcphi := h.contDiffAt_implicitFunction
  have hphi : h.implicitFunction x = g x :=
    h.eventually_implicitFunction_apply_eq.self_of_nhds rfl
  have hball : ∀ᶠ a in 𝓝 x, ‖h.implicitFunction a-q‖<r := by
    have ht : ContinuousAt (fun a => ‖h.implicitFunction a-q‖) x :=
      (hcphi.continuousAt.sub continuousAt_const).norm
    apply ht.eventually (IsOpen.mem_nhds isOpen_Iio ?_)
    change ‖h.implicitFunction x-q‖<r
    rw [hphi]
    exact hinterior
  have hEq : g =ᶠ[𝓝 x] h.implicitFunction := by
    filter_upwards [hD.mem_nhds hx,hball,h.apply_implicitFunction] with a ha hb hf
    exact (huniq a ha (h.implicitFunction a) hb.le
      (hf.trans (hroot x hx))).symm
  exact (hcphi.differentiableAt (by norm_num : (1:WithTop ℕ∞)≠0)).congr_of_eventuallyEq hEq

end ArithCoh.Parshin.IterationSeventeen
