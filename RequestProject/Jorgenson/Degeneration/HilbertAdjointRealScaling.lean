module
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Complex.Basic

/-! Nonzero real scaling preserves the genuine unbounded adjoint domain.
This is used to identify the geometrically normalized spin operator. -/
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E]

theorem adjointDomain_real_smul (T : E →ₗ.[ℂ] F) (c : ℝ) (hc : c ≠ 0) :
    ((c : ℂ) • T).adjoint.domain = T.adjoint.domain := by
  ext y
  rw [LinearPMap.mem_adjoint_domain_iff,LinearPMap.mem_adjoint_domain_iff]
  change Continuous (fun x : T.domain => ⟪y,(c : ℂ) • T x⟫_ℂ) ↔
    Continuous (fun x : T.domain => ⟪y,T x⟫_ℂ)
  have he : (fun x : T.domain => ⟪y,(c : ℂ) • T x⟫_ℂ) =
      (fun x : T.domain => (c : ℂ) • ⟪y,T x⟫_ℂ) := by
    funext x
    simp only [inner_smul_right,smul_eq_mul]
  rw [he]
  exact continuous_const_smul_iff₀ (Complex.ofReal_ne_zero.mpr hc)

theorem adjoint_real_smul_apply (T : E →ₗ.[ℂ] F)
    (hT : Dense (T.domain : Set E)) (c : ℝ) (hc : c ≠ 0)
    (y : ((c : ℂ) • T).adjoint.domain) :
    ((c : ℂ) • T).adjoint y = (c : ℂ) • T.adjoint
      ⟨(y : F),by rw [← adjointDomain_real_smul T c hc]; exact y.property⟩ := by
  let z : T.adjoint.domain :=
    ⟨(y : F),by rw [← adjointDomain_real_smul T c hc]; exact y.property⟩
  have hd : Dense (((c : ℂ) • T).domain : Set E) := hT
  apply LinearPMap.adjoint_apply_eq (T := (c : ℂ) • T) hd y
  intro x
  have he := LinearPMap.adjoint_isFormalAdjoint (T := T) hT z x
  change ⟪(c : ℂ) • T.adjoint z,(x : E)⟫_ℂ = ⟪(y : F),(c : ℂ) • T x⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  exact congrArg (fun w : ℂ => (c : ℂ) * w) he

theorem adjoint_real_smul_eq (T : E →ₗ.[ℂ] F)
    (hT : Dense (T.domain : Set E)) (c : ℝ) (hc : c ≠ 0) :
    ((c : ℂ) • T).adjoint = (c : ℂ) • T.adjoint := by
  apply LinearPMap.ext (f := ((c : ℂ) • T).adjoint)
    (g := (c : ℂ) • T.adjoint) (adjointDomain_real_smul T c hc)
  intro x hx hy
  rw [LinearPMap.smul_apply,adjoint_real_smul_apply T hT c hc]

theorem selfAdjoint_real_smul (T : E →ₗ.[ℂ] E) (hT : IsSelfAdjoint T)
    (c : ℝ) (hc : c ≠ 0) : IsSelfAdjoint ((c : ℂ) • T) := by
  have hd := hT.dense_domain
  change T.adjoint = T at hT
  change ((c : ℂ) • T).adjoint = (c : ℂ) • T
  rw [adjoint_real_smul_eq T hd c hc,hT]

end ArithCoh.Jorgenson.Degeneration
