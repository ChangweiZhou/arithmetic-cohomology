module

public import RequestProject.Theta.Analytic.Jacobian
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Holomorphic maps into the Jacobian (milestone T7, the pieces that need no chain library)

* `Jac.contMDiff_mk`: the projection `ℂ^ι → Jac Ω` is complex-analytic for the manifold structure
  of `Jacobian.lean`;
* `contMDiffAt_jacMk_comp`: `z ↦ [F z]` is complex-analytic wherever `F` is holomorphic;
* `exists_local_abelJacobi`: for holomorphic `ω = (ωⱼ)` on a disc, a primitive `F` with
  `F' = ω` exists, and `z ↦ [a + F z]` is a holomorphic map into `Jac Ω`. This is the Abel–Jacobi
  map in one chart disc. The global map additionally needs chart-chain concatenation, which is
  waiting on the Jorgenson chain files.
-/

@[expose] public noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] (Ω : Matrix ι ι ℂ) [hΩ : Fact (IsSiegel Ω)]

/-- The projection to the Jacobian is complex-analytic. -/
theorem Jac.contMDiffAt_mk (x : ι → ℂ) :
    ContMDiffAt 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ι → ℂ) ω (Jac.mk Ω) x := by
  set q := Jac.mk Ω x
  set x' := Jac.chart Ω q q
  have hx' : x' ∈ (Jac.chart Ω q).target :=
    (Jac.chart Ω q).map_source (Jac.mem_chart_source Ω q)
  have hmk' : Jac.mk Ω x' = q := Jac.mk_chart Ω q q (Jac.mem_chart_source Ω q)
  set d := x' - x
  have hd : d ∈ periodLattice Ω := by
    rw [← Jac.mk_eq_mk_iff]; exact hmk'
  have heq : (Jac.mk Ω : (ι → ℂ) → Jac Ω) = (Jac.chart Ω q).symm ∘ fun y => y + d := by
    funext y
    simp only [Function.comp, Jac.chart_symm, Jac.mk_add_lattice Ω y hd]
  rw [heq]
  have hxd : x + d = x' := by simp [d]
  have h1 : ContMDiffAt 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ι → ℂ) ω (Jac.chart Ω q).symm (x + d) := by
    rw [hxd]
    exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ι → ℂ)) (n := ω) (x := q)).contMDiffAt
      ((Jac.chart Ω q).open_target.mem_nhds hx')
  exact h1.comp x (contDiff_id.add contDiff_const).contMDiff.contMDiffAt

theorem Jac.contMDiff_mk : ContMDiff 𝓘(ℂ, ι → ℂ) 𝓘(ℂ, ι → ℂ) ω (Jac.mk Ω) :=
  fun x => Jac.contMDiffAt_mk Ω x

/-- `z ↦ [F z]` is holomorphic wherever `F : ℂ → ℂ^ι` is holomorphic near `z`. -/
theorem contMDiffAt_jacMk_comp {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ι → ℂ}
    (hF : DifferentiableOn ℂ F U) {z : ℂ} (hz : z ∈ U) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ι → ℂ) ω (fun w => Jac.mk Ω (F w)) z := by
  have hc : ContDiffAt ℂ ω F z := (hF.contDiffOn hU).contDiffAt (hU.mem_nhds hz)
  exact (Jac.contMDiffAt_mk Ω (F z)).comp z hc.contMDiffAt

/-- **The Abel–Jacobi map on a chart disc.** For holomorphic `ωⱼ` on a disc there is a primitive
`F` (`F' = (ωⱼ)ⱼ`), and `z ↦ [a + F z] ∈ Jac Ω` is holomorphic on the disc. -/
theorem exists_local_abelJacobi {c : ℂ} {r : ℝ} {ω : ι → ℂ → ℂ}
    (hω : ∀ j, DifferentiableOn ℂ (ω j) (ball c r)) (a : ι → ℂ) :
    ∃ F : ℂ → ι → ℂ, (∀ z ∈ ball c r, HasDerivAt F (fun j => ω j z) z) ∧
      ∀ z ∈ ball c r,
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ι → ℂ) ω (fun w => Jac.mk Ω (a + F w)) z := by
  have hd : DifferentiableOn ℂ (fun z => fun j => ω j z) (ball c r) :=
    differentiableOn_pi.2 hω
  obtain ⟨F, hF⟩ := hd.isExactOn_ball
  refine ⟨F, hF, fun z hz => ?_⟩
  have hFd : DifferentiableOn ℂ F (ball c r) := fun w hw =>
    (hF w hw).differentiableAt.differentiableWithinAt
  exact contMDiffAt_jacMk_comp Ω isOpen_ball
    ((differentiableOn_const a).add hFd) hz

end ArithCoh.Theta
