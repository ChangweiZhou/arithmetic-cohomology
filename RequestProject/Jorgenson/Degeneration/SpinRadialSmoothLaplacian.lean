module
public import RequestProject.Jorgenson.Degeneration.SpinRadialSmoothGraph
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianIdentification

/-! # Literal smooth second derivatives in the original radial Laplacian

Domain membership is obtained through actual compact smooth graph approximations
and the original Hilbert adjoint, not a new realization of the differential.
-/
@[expose] public noncomputable section
open Set Topology Filter MeasureTheory
open scoped ContDiff InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
local notation "D" => closedFactor ℓ 0 hℓ

theorem closedFree_skew_pair (u v : (D).domain) :
    ⟪D u, (v : RadialL2)⟫_ℂ = -⟪(u : RadialL2), D v⟫_ℂ := by
  have hc : IsClosed {p : RadialL2 × RadialL2 |
      ⟪D u, p.1⟫_ℂ = -⟪(u : RadialL2), p.2⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hm : factorClosedGraph ℓ 0 hℓ ≤
      {p : RadialL2 × RadialL2 | ⟪D u, p.1⟫_ℂ = -⟪(u : RadialL2), p.2⟫_ℂ} := by
    apply closure_minimal ?_ hc
    rintro _ ⟨f, rfl⟩
    have hu : ((u : RadialL2), D u) ∈ factorClosedGraph ℓ 0 hℓ := by
      rw [← closedFactor_graph]
      exact (closedFactor ℓ 0 hℓ).mem_graph u
    have hh := factorClosedGraph_weak_identity ℓ 0 hℓ hu f
    have he : testAdjoint ℓ 0 hℓ f = -(testDeriv f) := by
      apply TestFunction.ext
      intro r
      simp [testAdjoint_apply, superpotential]
    rw [he] at hh
    have hn : testL2 (-testDeriv f) = -testL2 (testDeriv f) :=
      map_neg testL2Linear _
    have hf : testFactor ℓ 0 hℓ f = testDeriv f := by
      apply TestFunction.ext
      intro r
      simp [testFactor_apply, superpotential]
    change ⟪D u, testL2 f⟫_ℂ = -⟪(u : RadialL2), testL2 (testFactor ℓ 0 hℓ f)⟫_ℂ
    simpa only [hn, hf, inner_neg_right] using hh
  have hv : ((v : RadialL2), D v) ∈ factorClosedGraph ℓ 0 hℓ := by
    rw [← closedFactor_graph]
    exact (closedFactor ℓ 0 hℓ).mem_graph v
  exact hm hv

theorem closedFree_mem_adjoint (u : (D).domain) :
    (u : RadialL2) ∈ (D).adjoint.domain := by
  apply LinearPMap.mem_adjoint_domain_of_exists («T» := D)
  refine ⟨-D u, fun v => ?_⟩
  rw [inner_neg_left, closedFree_skew_pair ℓ hℓ u v, neg_neg]

theorem closedFree_adjoint_on_domain (u : (D).domain) :
    (D).adjoint ⟨(u : RadialL2), closedFree_mem_adjoint ℓ hℓ u⟩ = -D u := by
  apply LinearPMap.adjoint_apply_eq (closedFactor_denseDomain ℓ 0 hℓ)
  intro v
  rw [inner_neg_left, closedFree_skew_pair ℓ hℓ u v, neg_neg]

/-- Smooth L² functions with two literal L² derivatives lie in the SAME original
free radial Laplacian domain, with action minus their literal second derivative. -/
theorem smooth_mem_freeLaplacian (f : ℝ → ℂ) (hc : ContDiff ℝ ∞ f)
    (hf : MemLp f 2 volume) (hd : MemLp (deriv f) 2 volume)
    (hdd : MemLp (deriv (deriv f)) 2 volume) :
    ∃ hu : hf.toLp f ∈ (closedRadialLaplacian ℓ 0 hℓ).domain,
      closedRadialLaplacian ℓ 0 hℓ ⟨hf.toLp f, hu⟩ = -hdd.toLp (deriv (deriv f)) := by
  let u : (D).domain := ⟨hf.toLp f, smooth_mem_closedFreeDomain f hc hf hd ℓ hℓ⟩
  have he : D u = hd.toLp (deriv f) := closedFreeFactor_onSmooth f hc hf hd ℓ hℓ
  have hdc : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hc).2
  let v : (D).domain := ⟨hd.toLp (deriv f),
    smooth_mem_closedFreeDomain (deriv f) hdc hd hdd ℓ hℓ⟩
  have hev : D v = hdd.toLp (deriv (deriv f)) :=
    closedFreeFactor_onSmooth (deriv f) hdc hd hdd ℓ hℓ
  have ha : D u ∈ (D).adjoint.domain := he.symm ▸ closedFree_mem_adjoint ℓ hℓ v
  obtain ⟨hu, hL⟩ := factor_composite_mem_laplacianDomain ℓ 0 hℓ u ha
  refine ⟨hu, hL.trans ?_⟩
  have hv : (⟨D u, ha⟩ : (D).adjoint.domain) =
      ⟨(v : RadialL2), closedFree_mem_adjoint ℓ hℓ v⟩ := Subtype.ext he
  rw [hv, closedFree_adjoint_on_domain, hev]

end ArithCoh.Jorgenson.Degeneration.Spin
