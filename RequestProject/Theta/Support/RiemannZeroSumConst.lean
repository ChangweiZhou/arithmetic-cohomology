module

public import RequestProject.Theta.Support.RiemannDegreeChart

/-!
# Riemann's theorem, layers R7 (abstract part) and R8: constancy of `AJ(D_e) − [e]`, Jacobi inversion

Plan steps R7/R8 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* `zeroSumDefect m p₀ e = AJ(D_e) − [e]` (`D_e = zeroDivisor e`, `e` in the good set `U`);
* `HasZeroSumLift m p₀ e₀`: near `e₀` there is a lift `T` of `e ↦ AJ(D_e)` (`[T e] = AJ(D_e)`),
  holomorphic near `e₀`, with `DT(e₀) = id`;
* **`isLocallyConstant_zeroSumDefect`/`exists_ajSum_zeroDivisor_eq`**: if such lifts exist at every
  `e₀ ∈ U`, then `AJ(D_e) = [e] − κ₀` on `U` for a constant `κ₀` (the lifts at nearby points differ by
  locally constant lattice vectors, so `DT = id` on a neighbourhood; then `U` is connected);
* **`jacobi_inversion_of_ajSum_zeroDivisor`** (R8): from `AJ(D_e) = [e] − κ₀` on the dense set `U`,
  the compact image of `ajSum : M^g → Jac` is everything.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable (m : NondegChainMarking S κ) (p₀ : M)

open scoped Classical in
/-- The defect `AJ(D_e) − [e]` (`0` off the good set). -/
def zeroSumDefect (e : κ → ℂ) : Jac m.periodMatrix :=
  if he : e ∈ m.goodSet p₀ then m.ajSum p₀ (zeroDivisor e he) - Jac.mk _ e else 0

/-- A holomorphic local lift of `e ↦ AJ(D_e)` near `e₀`, with derivative the identity at `e₀`. -/
def HasZeroSumLift (e₀ : κ → ℂ) : Prop :=
  ∃ N ∈ 𝓝 e₀, ∃ T : (κ → ℂ) → (κ → ℂ),
    (∀ e ∈ N, ∃ he : e ∈ m.goodSet p₀, Jac.mk _ (T e) = m.ajSum p₀ (zeroDivisor e he)) ∧
    (∀ e ∈ N, DifferentiableAt ℂ T e) ∧ HasFDerivAt T (ContinuousLinearMap.id ℂ (κ → ℂ)) e₀

variable {m p₀}

/-- Two local lifts agree up to a locally constant lattice vector, so a lift `T` at `e₀` has
derivative `id` at every point `e` of its domain where a lift exists. -/
theorem HasZeroSumLift.hasFDerivAt_of_mem {N : Set (κ → ℂ)} {T : (κ → ℂ) → (κ → ℂ)}
    (hT : ∀ e ∈ N, ∃ he : e ∈ m.goodSet p₀, Jac.mk _ (T e) = m.ajSum p₀ (zeroDivisor e he))
    (hTd : ∀ e ∈ N, DifferentiableAt ℂ T e) {e : κ → ℂ} (heN : N ∈ 𝓝 e)
    (h : m.HasZeroSumLift p₀ e) : HasFDerivAt T (ContinuousLinearMap.id ℂ (κ → ℂ)) e := by
  obtain ⟨N', hN', T', hT', -, hT'd⟩ := h
  have hc : ContinuousAt (fun x => T x - T' x) e :=
    (hTd e (mem_of_mem_nhds heN)).continuousAt.sub hT'd.continuousAt
  have ht : Tendsto (fun x => (T x - T' x) - (T e - T' e)) (𝓝 e) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 hc.tendsto
  have hlat : ∀ x ∈ N ∩ N', T x - T' x ∈ periodLattice m.periodMatrix := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨h1, e1⟩ := hT x hx
    obtain ⟨h2, e2⟩ := hT' x hx'
    exact (Jac.mk_eq_mk_iff _ _ _).1 (e1.trans e2.symm)
  have he' : e ∈ N ∩ N' := ⟨mem_of_mem_nhds heN, mem_of_mem_nhds hN'⟩
  have hmem : ∀ᶠ x in 𝓝 e, (T x - T' x) - (T e - T' e) ∈ periodLattice m.periodMatrix := by
    filter_upwards [inter_mem heN hN'] with x hx
    exact _root_.sub_mem (hlat x hx) (hlat e he')
  have hev := eventually_eq_zero_of_tendsto_periodLattice m.isSiegel.2 ht hmem
  have hT'c : HasFDerivAt (fun x => T' x + (T e - T' e)) (ContinuousLinearMap.id ℂ (κ → ℂ)) e :=
    hT'd.add_const _
  refine hT'c.congr_of_eventuallyEq ?_
  filter_upwards [hev] with x hx
  rw [sub_eq_zero] at hx
  rw [← hx]
  abel

/-- **`AJ(D_e) − [e]` is locally constant on `U`**, given local lifts everywhere. -/
theorem eventually_zeroSumDefect_eq (hlift : ∀ e ∈ m.goodSet p₀, m.HasZeroSumLift p₀ e)
    {e₀ : κ → ℂ} (he₀ : e₀ ∈ m.goodSet p₀) :
    ∀ᶠ e in 𝓝 e₀, m.zeroSumDefect p₀ e = m.zeroSumDefect p₀ e₀ := by
  obtain ⟨N, hN, T, hT, hTd, -⟩ := hlift e₀ he₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hderiv : ∀ e ∈ Metric.ball e₀ r, HasFDerivAt T (ContinuousLinearMap.id ℂ (κ → ℂ)) e := by
    intro e he
    have heN : N ∈ 𝓝 e := mem_of_superset (Metric.isOpen_ball.mem_nhds he) hball
    exact HasZeroSumLift.hasFDerivAt_of_mem hT hTd heN (hlift e (hT e (hball he)).1)
  have hconst : ∀ e ∈ Metric.ball e₀ r, T e - e = T e₀ - e₀ := by
    intro e he
    refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball e₀ r).isPreconnected
      (𝕜 := ℂ) (f := fun x => T x - x) ?_ ?_ he (Metric.mem_ball_self hr)
    · intro x hx
      exact ((hderiv x hx).differentiableAt.sub differentiableAt_id).differentiableWithinAt
    · intro x hx
      have := (hderiv x hx).sub (hasFDerivAt_id x)
      rw [sub_self] at this
      exact this.fderiv
  filter_upwards [Metric.ball_mem_nhds e₀ hr] with e he
  obtain ⟨he1, e1⟩ := hT e (hball he)
  obtain ⟨he2, e2⟩ := hT e₀ (hball (Metric.mem_ball_self hr))
  rw [zeroSumDefect, dif_pos he1, zeroSumDefect, dif_pos he2, ← e1, ← e2, ← map_sub, ← map_sub,
    hconst e he]

/-- **`AJ(D_e) = [e] − κ₀` on the good set**, given local lifts everywhere. -/
theorem exists_ajSum_zeroDivisor_eq (hlift : ∀ e ∈ m.goodSet p₀, m.HasZeroSumLift p₀ e) :
    ∃ κ₀ : Jac m.periodMatrix, ∀ (e : κ → ℂ) (he : e ∈ m.goodSet p₀),
      m.ajSum p₀ (zeroDivisor e he) = Jac.mk _ e - κ₀ := by
  obtain ⟨e₁, he₁⟩ := (m.dense_goodSet p₀).nonempty
  refine ⟨-m.zeroSumDefect p₀ e₁, fun e he => ?_⟩
  haveI : PreconnectedSpace (m.goodSet p₀) :=
    Subtype.preconnectedSpace (m.isPreconnected_goodSet p₀)
  have hloc : IsLocallyConstant fun x : m.goodSet p₀ => m.zeroSumDefect p₀ x := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have := eventually_zeroSumDefect_eq hlift x.2
    exact (continuous_subtype_val.continuousAt.eventually this)
  have h := hloc.apply_eq_of_preconnectedSpace ⟨e, he⟩ ⟨e₁, he₁⟩
  simp only at h
  rw [← h, zeroSumDefect, dif_pos he]
  abel

variable (m p₀) in
theorem continuous_ajSum (n : ℕ) : Continuous fun P : Fin n → M => m.ajSum p₀ P :=
  continuous_finset_sum _ fun j _ => (continuous_abelJacobi m p₀).comp (continuous_apply j)

/-- **Jacobi inversion** (plan step R8) from `AJ(D_e) = [e] − κ₀` on the good set. -/
theorem jacobi_inversion_of_ajSum_zeroDivisor {κ₀ : Jac m.periodMatrix}
    (hsum : ∀ (e : κ → ℂ) (he : e ∈ m.goodSet p₀),
      m.ajSum p₀ (zeroDivisor e he) = Jac.mk _ e - κ₀) :
    ∀ x : Jac m.periodMatrix, ∃ P : Fin (genus S) → M, m.ajSum p₀ P = x := by
  haveI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  set R := range fun P : Fin (genus S) → M => m.ajSum p₀ P
  have hRc : IsClosed R := (isCompact_range (continuous_ajSum m p₀ _)).isClosed
  have hdense : Dense ((fun y => y - κ₀) '' (Jac.mk m.periodMatrix '' m.goodSet p₀)) := by
    have h1 : Dense (Jac.mk m.periodMatrix '' m.goodSet p₀) :=
      (Jac.mk_surjective _).denseRange.dense_image (Jac.continuous_mk _) (m.dense_goodSet p₀)
    have hs : Function.Surjective fun y : Jac m.periodMatrix => y - κ₀ :=
      fun y => ⟨y + κ₀, add_sub_cancel_right y κ₀⟩
    exact hs.denseRange.dense_image
      (continuous_id.sub continuous_const) h1
  have hsub : (fun y => y - κ₀) '' (Jac.mk m.periodMatrix '' m.goodSet p₀) ⊆ R := by
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨zeroDivisor e he, hsum e he⟩
  have hR : R = univ := by
    rw [← hRc.closure_eq]
    exact (hdense.mono hsub).closure_eq
  intro x
  have : x ∈ R := hR ▸ mem_univ x
  exact this

end NondegChainMarking

end ArithCoh.Theta
