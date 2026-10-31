module

public import RequestProject.Theta.Support.RiemannZeroSumLift

/-!
# Riemann's theorem, layers R9a and R9: the identity theorem on `M^ι`, and `Θ ⊆ W_{g−1} + κ₀`

Plan steps R9a and R9 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`).

* `infinite_of_isOpen_nonempty`: nonempty open subsets of `M` are infinite;
* **`forall_abelJacobi_add_mem_of_isOpen`** (identity theorem on `M`): if `AJ(p) + c ∈ Θ` on a nonempty
  open set, then for all `p`;
* **`forall_sgnSum_mem_of_box`** (identity theorem on `M^ι`, one variable at a time): if
  `Σ_i ±AJ(P_i) + c ∈ Θ` on a box of nonempty open sets, then for all `P`;
  `dense_sgnSum_not_mem` (the complement is then dense if it is nonempty);
* **`theta_subset_W`** (plan step R9, Mumford's minimal-`s` argument): every `x ∈ Θ` is
  `AJ(P₁) + … + AJ(P_{g−1}) + κ₀`.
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

/-- **Nonempty open subsets of a Riemann surface are infinite.** -/
theorem infinite_of_isOpen_nonempty (S : FiniteHolAtlas M) {V : Set M} (hV : IsOpen V) (hne : V.Nonempty) :
    V.Infinite := by
  obtain ⟨p, hp⟩ := hne
  set φ := S.chart (atlasChartIdx S p)
  have hps : p ∈ φ.source := mem_atlasChartIdx S p
  have hW : IsOpen (φ '' (V ∩ φ.source)) :=
    φ.isOpen_image_of_subset_source (hV.inter φ.open_source) inter_subset_right
  have hinf : (φ '' (V ∩ φ.source)).Infinite :=
    _root_.infinite_of_mem_nhds (φ p) (hW.mem_nhds ⟨p, ⟨hp, hps⟩, rfl⟩)
  exact (hinf.of_image φ).mono inter_subset_left

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- **Identity theorem on `M`** for theta translates. -/
theorem forall_abelJacobi_add_mem_of_isOpen (c : Jac m.periodMatrix) {V : Set M} (hV : IsOpen V)
    (hne : V.Nonempty) (h : ∀ p ∈ V, m.abelJacobi p₀ p + c ∈ thetaDivisor m.periodMatrix) :
    ∀ p, m.abelJacobi p₀ p + c ∈ thetaDivisor m.periodMatrix := by
  obtain ⟨e, he⟩ := Jac.mk_surjective _ (-c)
  have hsub : ∀ p, m.abelJacobi p₀ p - Jac.mk _ e = m.abelJacobi p₀ p + c := fun p => by
    rw [he, sub_neg_eq_add]
  by_contra hcon
  push_neg at hcon
  obtain ⟨p₁, hp₁⟩ := hcon
  have hgood : e ∈ m.goodSet p₀ := ⟨p₁, by rw [hsub]; exact hp₁⟩
  have hfin := finite_thetaZeros (m := m) (p₀ := p₀) e hgood
  refine (infinite_of_isOpen_nonempty S hV hne) (hfin.subset fun p hp => ?_)
  rw [mem_thetaZeros, hsub]
  exact h p hp

/-- `±x`. -/
def sgnJ (b : Bool) (x : Jac m.periodMatrix) : Jac m.periodMatrix := if b then x else -x

theorem sgnJ_add_mem_iff (b : Bool) (x c : Jac m.periodMatrix) :
    sgnJ b x + c ∈ thetaDivisor m.periodMatrix ↔
      x + (if b then c else -c) ∈ thetaDivisor m.periodMatrix := by
  cases b
  · simp only [sgnJ, Bool.false_eq_true, if_false]
    rw [← thetaDivisor_neg m.isSiegel.1]
    simp only [neg_add, neg_neg]
  · simp [sgnJ]

/-- The signed sum `Σ_i ±AJ(P_i) + c`. -/
def sgnSum {ι : Type*} [Fintype ι] (m : NondegChainMarking S κ) (p₀ : M) (ε : ι → Bool)
    (c : Jac m.periodMatrix) (P : ι → M) : Jac m.periodMatrix :=
  ∑ i, sgnJ (ε i) (m.abelJacobi p₀ (P i)) + c

/-- **Identity theorem on `M^ι`**: a signed theta condition holding on a box of nonempty open sets
holds everywhere. -/
theorem forall_sgnSum_mem_of_box {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → Bool)
    (c : Jac m.periodMatrix) {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (h : ∀ P : ι → M, (∀ i, P i ∈ U i) → sgnSum m p₀ ε c P ∈ thetaDivisor m.periodMatrix) :
    ∀ P, sgnSum m p₀ ε c P ∈ thetaDivisor m.periodMatrix := by
  have key : ∀ T : Finset ι, ∀ P : ι → M, (∀ i ∉ T, P i ∈ U i) →
      sgnSum m p₀ ε c P ∈ thetaDivisor m.periodMatrix := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun P hP => h P fun i => hP i (Finset.notMem_empty i)
    | insert k T hk ih =>
      intro P hP
      -- the remaining part does not depend on the `k`-th point
      set R : Jac m.periodMatrix :=
        ∑ i ∈ Finset.univ.erase k, sgnJ (ε i) (m.abelJacobi p₀ (P i)) + c
      have hsplit : ∀ p, sgnSum m p₀ ε c (Function.update P k p) =
          sgnJ (ε k) (m.abelJacobi p₀ p) + R := by
        intro p
        rw [sgnSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self,
          add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hloc : ∀ p ∈ U k, m.abelJacobi p₀ p + (if ε k then R else -R) ∈
          thetaDivisor m.periodMatrix := by
        intro p hp
        rw [← sgnJ_add_mem_iff, ← hsplit]
        refine ih _ fun i hi => ?_
        by_cases hik : i = k
        · subst hik; rw [Function.update_self]; exact hp
        · rw [Function.update_of_ne hik]
          exact hP i fun h' => (Finset.mem_insert.1 h').elim hik hi
      have hall := forall_abelJacobi_add_mem_of_isOpen _ (hU k) (hne k) hloc (P k)
      rw [← sgnJ_add_mem_iff, ← hsplit, Function.update_eq_self] at hall
      exact hall
  exact fun P => key Finset.univ P fun i hi => absurd (Finset.mem_univ i) hi

/-- **Density of the good configurations.** -/
theorem dense_sgnSum_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → Bool)
    (c : Jac m.periodMatrix) (h₀ : ∃ P, sgnSum m p₀ ε c P ∉ thetaDivisor m.periodMatrix) :
    Dense {P : ι → M | sgnSum m p₀ ε c P ∉ thetaDivisor m.periodMatrix} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨Q, hQ⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.1 hO Q hQ
  have hall := forall_sgnSum_mem_of_box (p₀ := p₀) ε c (U := u) (fun i => (hu i).1)
    (fun i => ⟨Q i, (hu i).2⟩) fun P hP => by
      by_contra hn
      have : P ∈ O ∩ {P | sgnSum m p₀ ε c P ∉ thetaDivisor m.periodMatrix} :=
        ⟨hsub fun i _ => hP i, hn⟩
      rw [hempty] at this
      exact this
  obtain ⟨P, hP⟩ := h₀
  exact hP (hall P)

/-! ### `Θ ⊆ W_{g−1} + κ₀` -/

/-- Removing one point from a tuple. -/
theorem exists_ajSum_eq_add {N : ℕ} (D : Fin N → M) (j : Fin N) :
    ∃ P : Fin (N - 1) → M, m.ajSum p₀ D = m.abelJacobi p₀ (D j) + m.ajSum p₀ P := by
  cases N with
  | zero => exact j.elim0
  | succ n =>
    refine ⟨fun k => D (j.succAbove k), ?_⟩
    rw [ajSum, Fin.sum_univ_succAbove _ j]
    rfl

/-- The configurations `x + Σ AJ(x′_i) − Σ AJ(y′_i)` as signed sums over `Fin s ⊕ Fin s`. -/
theorem sgnSum_sum (x : Jac m.periodMatrix) {s : ℕ} (Q : Fin s ⊕ Fin s → M) :
    sgnSum m p₀ (Sum.elim (fun _ => true) fun _ => false) x Q =
      x + ∑ i, m.abelJacobi p₀ (Q (Sum.inl i)) - ∑ i, m.abelJacobi p₀ (Q (Sum.inr i)) := by
  rw [sgnSum, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sgnJ, if_true, Bool.false_eq_true, if_false,
    Finset.sum_neg_distrib]
  abel

variable (m p₀) in
/-- **`Θ ⊆ W_{g−1} + κ₀`** (plan step R9, Mumford's minimal-`s` argument). -/
theorem theta_subset_W (x : Jac m.periodMatrix) (hx : x ∈ thetaDivisor m.periodMatrix) :
    ∃ P : Fin (genus S - 1) → M, x = m.ajSum p₀ P + m.riemannConst₀ p₀ := by
  classical
  set ε : ∀ s : ℕ, Fin s ⊕ Fin s → Bool := fun _ => Sum.elim (fun _ => true) fun _ => false
  set G : ∀ s : ℕ, (Fin s → M) → (Fin s → M) → Jac m.periodMatrix := fun s x' y' =>
    x + ∑ i, m.abelJacobi p₀ (x' i) - ∑ i, m.abelJacobi p₀ (y' i)
  -- some `s` works (Jacobi inversion)
  have hex : ∃ s, ∃ x' y' : Fin s → M, G s x' y' ∉ thetaDivisor m.periodMatrix := by
    obtain ⟨e, ⟨p, hp⟩⟩ := (m.dense_goodSet p₀).nonempty
    obtain ⟨x', hx'⟩ := jacobi_inversion m p₀ (m.abelJacobi p₀ p - Jac.mk _ e - x)
    refine ⟨genus S, x', fun _ => p₀, ?_⟩
    simp only [G, m.abelJacobi_self, Finset.sum_const_zero, sub_zero]
    rw [show ∑ i, m.abelJacobi p₀ (x' i) = m.ajSum p₀ x' from rfl, hx']
    simpa using hp
  set s₀ := Nat.find hex
  have hs₀ : ∃ x' y' : Fin s₀ → M, G s₀ x' y' ∉ thetaDivisor m.periodMatrix := Nat.find_spec hex
  have h00 : ¬ ∃ x' y' : Fin 0 → M, G 0 x' y' ∉ thetaDivisor m.periodMatrix := by
    rintro ⟨x', y', hn⟩
    exact hn (by simpa [G] using hx)
  have hs₀0 : s₀ ≠ 0 := fun h => h00 ((Nat.find_eq_zero hex).1 h)
  obtain ⟨r, hr⟩ : ∃ r, s₀ = r + 1 := Nat.exists_eq_succ_of_ne_zero hs₀0
  have hmin : ∀ x'' y'' : Fin r → M, G r x'' y'' ∈ thetaDivisor m.periodMatrix := by
    intro x'' y''
    by_contra hn
    exact Nat.find_min hex (show r < s₀ by omega) ⟨x'', y'', hn⟩
  have hs : ∃ x' y' : Fin (r + 1) → M, G (r + 1) x' y' ∉ thetaDivisor m.periodMatrix := hr ▸ hs₀
  -- density of good configurations
  have hdense : Dense {Q : Fin (r + 1) ⊕ Fin (r + 1) → M |
      sgnSum m p₀ (ε (r + 1)) x Q ∉ thetaDivisor m.periodMatrix} := by
    refine dense_sgnSum_not_mem _ _ ?_
    obtain ⟨x', y', hn⟩ := hs
    exact ⟨Sum.elim x' y', by rw [sgnSum_sum]; simpa [G] using hn⟩
  -- closedness of `W_{g−1} + κ₀`
  set K := range fun P : Fin (genus S - 1) → M => m.ajSum p₀ P + m.riemannConst₀ p₀
  haveI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  have hK : IsClosed K :=
    (isCompact_range ((continuous_ajSum m p₀ _).add continuous_const)).isClosed
  by_contra hxK
  have hxK' : x ∉ K := fun ⟨P, hP⟩ => hxK ⟨P, hP.symm⟩
  set Φ : (Fin (r + 1) ⊕ Fin (r + 1) → M) → Jac m.periodMatrix := fun Q =>
    x + ∑ i : Fin r, m.abelJacobi p₀ (Q (Sum.inl i.castSucc)) -
      ∑ i : Fin r, m.abelJacobi p₀ (Q (Sum.inr i.castSucc))
  have hΦc : Continuous Φ := by
    refine (continuous_const.add (continuous_finset_sum _ fun i _ => ?_)).sub
      (continuous_finset_sum _ fun i _ => ?_) <;>
    exact (continuous_abelJacobi m p₀).comp (continuous_apply _)
  have hΦ0 : Φ (fun _ => p₀) = x := by simp [Φ]
  have hO : IsOpen (Φ ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hΦc
  obtain ⟨Q, hQO, hQg⟩ := hdense.inter_open_nonempty _ hO ⟨fun _ => p₀, by
    simp only [mem_preimage, hΦ0]; exact hxK'⟩
  simp only [mem_setOf_eq, ε] at hQg
  rw [sgnSum_sum] at hQg
  -- the shifted parameter `e″`
  set x' : Fin (r + 1) → M := fun i => Q (Sum.inl i)
  set y' : Fin (r + 1) → M := fun i => Q (Sum.inr i)
  obtain ⟨e'', he''⟩ := Jac.mk_surjective _
    (x + ∑ i, m.abelJacobi p₀ (x' i) - ∑ i : Fin r, m.abelJacobi p₀ (y' i.castSucc))
  have hsy : ∑ i, m.abelJacobi p₀ (y' i) =
      ∑ i : Fin r, m.abelJacobi p₀ (y' i.castSucc) + m.abelJacobi p₀ (y' (Fin.last r)) :=
    Fin.sum_univ_castSucc _
  have hsx : ∑ i, m.abelJacobi p₀ (x' i) =
      ∑ i : Fin r, m.abelJacobi p₀ (x' i.castSucc) + m.abelJacobi p₀ (x' (Fin.last r)) :=
    Fin.sum_univ_castSucc _
  have hgood : e'' ∈ m.goodSet p₀ := by
    refine ⟨y' (Fin.last r), ?_⟩
    rw [he'', ← thetaDivisor_neg m.isSiegel.1]
    have : -(m.abelJacobi p₀ (y' (Fin.last r)) - (x + ∑ i, m.abelJacobi p₀ (x' i) -
        ∑ i : Fin r, m.abelJacobi p₀ (y' i.castSucc))) =
        x + ∑ i, m.abelJacobi p₀ (Q (Sum.inl i)) - ∑ i, m.abelJacobi p₀ (Q (Sum.inr i)) := by
      rw [show (∑ i, m.abelJacobi p₀ (Q (Sum.inr i))) = ∑ i, m.abelJacobi p₀ (y' i) from rfl, hsy]
      abel
    rw [this]
    exact hQg
  have hzero : x' (Fin.last r) ∈ m.thetaZeros p₀ e'' := by
    rw [mem_thetaZeros, he'', ← thetaDivisor_neg m.isSiegel.1]
    have : -(m.abelJacobi p₀ (x' (Fin.last r)) - (x + ∑ i, m.abelJacobi p₀ (x' i) -
        ∑ i : Fin r, m.abelJacobi p₀ (y' i.castSucc))) =
        G r (fun i => x' i.castSucc) (fun i => y' i.castSucc) := by
      simp only [G]
      rw [hsx]
      abel
    rw [this]
    exact hmin _ _
  -- `x′_last` occurs in `D_{e″}`
  have hpos : (Finset.univ.filter fun j => zeroDivisor e'' hgood j = x' (Fin.last r)).Nonempty := by
    rw [← Finset.card_pos]
    have h := card_zeroDivisor_eq (m := m) (p₀ := p₀) e'' hgood (x' (Fin.last r))
    have hne : m.thetaPullbackOrderChain p₀ e'' (x' (Fin.last r)) ≠ 0 := fun h0 =>
      ((thetaPullbackOrderChain_eq_zero_iff e'' _).1 h0) hzero
    rw [← h] at hne
    exact Nat.pos_of_ne_zero (by exact_mod_cast hne)
  obtain ⟨j, hj⟩ := hpos
  have hj' : zeroDivisor e'' hgood j = x' (Fin.last r) := (Finset.mem_filter.1 hj).2
  obtain ⟨P, hP⟩ := exists_ajSum_eq_add (m := m) (p₀ := p₀) (zeroDivisor e'' hgood) j
  rw [ajSum_zeroDivisor, hj', he''] at hP
  apply hQO
  refine ⟨P, ?_⟩
  simp only [Φ]
  have : m.ajSum p₀ P = x + ∑ i, m.abelJacobi p₀ (x' i) -
      ∑ i : Fin r, m.abelJacobi p₀ (y' i.castSucc) - m.riemannConst₀ p₀ -
        m.abelJacobi p₀ (x' (Fin.last r)) := by
    rw [hP]; abel
  rw [this, hsx]
  simp only [x', y']
  abel

end NondegChainMarking

end ArithCoh.Theta
