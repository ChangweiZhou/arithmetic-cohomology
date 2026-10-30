module
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Dense induction on the completion of an actual linear range, without
unfolding a geometric map to obtain its range witness. -/
@[expose] public noncomputable section
open Set UniformSpace
namespace ArithCoh.Jorgenson.Degeneration

theorem completedLinearRange_induction {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (g : E →ₗ[ℂ] F)
    (p : Completion (LinearMap.range g) → Prop)
    (hp : IsClosed {u | p u})
    (h : ∀ v : E, p ((⟨g v,LinearMap.mem_range_self g v⟩ : LinearMap.range g) : Completion (LinearMap.range g)))
    (u : Completion (LinearMap.range g)) : p u := by
  refine Completion.induction_on u hp ?_
  intro u
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp u.property
  have hu : u = ⟨g v,LinearMap.mem_range_self g v⟩ := Subtype.ext hv.symm
  rw [hu]
  exact h v

theorem linear_injective_of_scaled_norm_sq {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [Module ℂ E] [Module ℂ F] [Module ℂ G]
    (f : E →ₗ[ℂ] F) (g : E →ₗ[ℂ] G) (c : ℝ) (hc : c ≠ 0)
    (hg : Function.Injective g) (hn : ∀ u, ‖f u‖ ^ 2 = c * ‖g u‖ ^ 2) :
    Function.Injective f := by
  intro u v huv
  have he := hn (u-v)
  rw [map_sub,huv,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  have hs : ‖g (u-v)‖ ^ 2 = 0 := (mul_eq_zero.mp he.symm).resolve_left hc
  have hz : g (u-v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have heq : u-v = 0 := hg (by simpa only [map_zero] using hz)
  exact sub_eq_zero.mp heq

end ArithCoh.Jorgenson.Degeneration
