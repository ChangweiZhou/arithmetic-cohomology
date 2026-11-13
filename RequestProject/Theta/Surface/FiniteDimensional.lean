module

public import RequestProject.Theta.Core.Sections
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Finite-dimensionality of holomorphic forms (milestone T3)

`holForms_finiteDimensional`: on a compact Hausdorff `M`, the junk-free holomorphic forms of a
finite holomorphic atlas form a finite-dimensional space. Hence `genus S` is the honest dimension.

Route (no Montel/Arzelà–Ascoli): cover `M` by finitely many chart discs `K_k = D̄(c_k, r_k)` with
`D̄(c_k, 3r_k) ⊆ target`, and put `L_k = D̄(c_k, 2r_k)`.
1. `exists_transfer_bound`: a bound `β` on all `K_k` gives the bound `Aβ` on all `L_k`
   (transition derivatives are bounded on compact overlap pieces).
2. `norm_sub_le_of_bound`: Cauchy's estimate on `D(z, r_k) ⊆ L_k` plus the mean value inequality
   give `|ω(z) − ω(w)| ≤ (Aβ/r_k)|z − w|` on `K_k`.
3. With a `δ_k`-net `P_k ⊆ K_k`, `δ_k = r_k/(2(A+1))`, a form vanishing on all nets has bound
   `β/2` whenever it has bound `β`, hence vanishes on all `K_k`, hence everywhere
   (`eq_zero_of_vanish_on_discs`). So evaluation at the finitely many net points is injective.
-/

@[expose] public noncomputable section

open Set Metric Topology Filter

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u v

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- The derivative of a chart transition is continuous on the overlap. -/
theorem continuousOn_deriv_transition (i j : S.ι) :
    ContinuousOn (deriv (transition S.chart i j)) (transition S.chart i j).source :=
  ((analyticOnNhd_of_mem_complexGroupoid (S.holo i j)).deriv).continuousOn

/-- A form vanishing on chart discs that cover `M` vanishes. -/
theorem eq_zero_of_vanish_on_discs {κ : Type v} (idx : κ → S.ι) (K : κ → Set ℂ)
    (hcov : ∀ p : M, ∃ k, p ∈ (S.chart (idx k)).source ∧ S.chart (idx k) p ∈ K k)
    (f : holForms S) (hf : ∀ k, ∀ w ∈ K k, f.1 (idx k) w = 0) : f = 0 := by
  refine Subtype.ext (funext fun i => funext fun z => ?_)
  change f.1 i z = 0
  by_cases hz : z ∈ (S.chart i).target
  · obtain ⟨k, hks, hkK⟩ := hcov ((S.chart i).symm z)
    have hsrc : z ∈ (transition S.chart i (idx k)).source := ⟨hz, hks⟩
    rw [f.2.2.2 i (idx k) z hsrc]
    have : transition S.chart i (idx k) z = S.chart (idx k) ((S.chart i).symm z) := rfl
    rw [this, hf k _ hkK, mul_zero]
  · exact f.2.2.1 i z hz

/-- **Transfer of bounds** between chart discs. -/
theorem exists_transfer_bound [T2Space M] {κ : Type v} [Fintype κ] (idx : κ → S.ι)
    (K L : κ → Set ℂ) (hK : ∀ k, IsCompact (K k)) (hKT : ∀ k, K k ⊆ (S.chart (idx k)).target)
    (hL : ∀ k, IsCompact (L k)) (hLT : ∀ k, L k ⊆ (S.chart (idx k)).target)
    (hcov : ∀ p : M, ∃ k, p ∈ (S.chart (idx k)).source ∧ S.chart (idx k) p ∈ K k) :
    ∃ A, 0 ≤ A ∧ ∀ (f : holForms S) (β : ℝ), 0 ≤ β →
      (∀ k, ∀ w ∈ K k, ‖f.1 (idx k) w‖ ≤ β) → ∀ k, ∀ z ∈ L k, ‖f.1 (idx k) z‖ ≤ A * β := by
  -- the compact pieces `Q k l` of `L k` lying over `chart⁻¹ (K l)`
  set E : κ → Set M := fun l => (S.chart (idx l)).symm '' K l
  have hE : ∀ l, IsCompact (E l) := fun l =>
    (hK l).image_of_continuousOn ((S.chart (idx l)).continuousOn_symm.mono (hKT l))
  have hEs : ∀ l, E l ⊆ (S.chart (idx l)).source := by
    rintro l _ ⟨w, hw, rfl⟩
    exact (S.chart (idx l)).map_target (hKT l hw)
  set Q : κ → κ → Set ℂ := fun k l => L k ∩ (S.chart (idx k)).symm ⁻¹' E l
  have hQ : ∀ k l, IsCompact (Q k l) := fun k l =>
    (hL k).of_isClosed_subset
      (((S.chart (idx k)).continuousOn_symm.mono (hLT k)).preimage_isClosed_of_isClosed
        (hL k).isClosed (hE l).isClosed) inter_subset_left
  have hQs : ∀ k l, Q k l ⊆ (transition S.chart (idx k) (idx l)).source := fun k l z hz =>
    ⟨hLT k hz.1, hEs l hz.2⟩
  have hbd : ∀ k l, ∃ C, ∀ z ∈ Q k l, ‖deriv (transition S.chart (idx k) (idx l)) z‖ ≤ C :=
    fun k l => (hQ k l).exists_bound_of_continuousOn
      ((continuousOn_deriv_transition S _ _).mono (hQs k l))
  choose C hC using hbd
  refine ⟨∑ k, ∑ l, |C k l|, by positivity, fun f β hβ hfK k z hz => ?_⟩
  have hzT := hLT k hz
  set p := (S.chart (idx k)).symm z
  obtain ⟨l, hls, hlK⟩ := hcov p
  have hzQ : z ∈ Q k l := ⟨hz, ⟨_, hlK, (S.chart (idx l)).left_inv hls⟩⟩
  have hsrc : z ∈ (transition S.chart (idx k) (idx l)).source := hQs k l hzQ
  rw [f.2.2.2 (idx k) (idx l) z hsrc, canonicalCocycle_coeff_of_mem S hsrc, norm_mul]
  have htr : transition S.chart (idx k) (idx l) z = S.chart (idx l) p := rfl
  rw [htr]
  have h1 : ‖deriv (transition S.chart (idx k) (idx l)) z‖ ≤ ∑ k, ∑ l, |C k l| :=
    (hC k l z hzQ).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun l' => |C k l'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun k' => ∑ l', |C k' l'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))))
  exact mul_le_mul h1 (hfK l _ hlK) (norm_nonneg _) (by positivity)

/-- **Cauchy estimate + mean value inequality** on a disc. -/
theorem norm_sub_le_of_bound {g : ℂ → ℂ} {T : Set ℂ} (hT : IsOpen T) (hg : DifferentiableOn ℂ g T)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hsub : closedBall c (3 * r) ⊆ T) {C : ℝ}
    (hC : ∀ z ∈ closedBall c (2 * r), ‖g z‖ ≤ C) :
    ∀ z ∈ closedBall c r, ∀ w ∈ closedBall c r, ‖g z - g w‖ ≤ C / r * ‖z - w‖ := by
  have hdiff : ∀ x ∈ closedBall c r, DifferentiableAt ℂ g x := fun x hx =>
    hg.differentiableAt (hT.mem_nhds (hsub (closedBall_subset_closedBall (by linarith) hx)))
  have hderiv : ∀ x ∈ closedBall c r, ‖deriv g x‖ ≤ C / r := by
    intro x hx
    have hcl : closure (ball x r) ⊆ T := by
      rw [closure_ball x hr.ne']
      refine (closedBall_subset_closedBall' ?_).trans hsub
      have := mem_closedBall.1 hx
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ((hg.mono hcl).diffContOnCl)
      fun z hz => hC z ?_
    have h1 := mem_sphere.1 hz
    have h2 := mem_closedBall.1 hx
    rw [mem_closedBall]
    linarith [dist_triangle z x c]
  intro z hz w hw
  exact (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le hdiff hderiv hw hz

/-- **Finite-dimensionality of holomorphic forms** on a compact Hausdorff surface. -/
theorem holForms_finiteDimensional [CompactSpace M] [T2Space M] :
    FiniteDimensional ℂ (holForms S) := by
  classical
  letI := S.fintype
  -- chart discs around every point
  have hpt : ∀ p : M, ∃ i : S.ι, ∃ r : ℝ, p ∈ (S.chart i).source ∧ 0 < r ∧
      closedBall (S.chart i p) (3 * r) ⊆ (S.chart i).target := by
    intro p
    obtain ⟨i, hi⟩ := S.cover p
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _
      ((S.chart i).map_source hi)
    exact ⟨i, ε / 4, hi, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  choose ip rp hps hrp hsub using hpt
  set W : M → Set M := fun p => (S.chart (ip p)).source ∩
    (S.chart (ip p)) ⁻¹' ball (S.chart (ip p) p) (rp p)
  have hWo : ∀ p, IsOpen (W p) := fun p =>
    (S.chart (ip p)).continuousOn.isOpen_inter_preimage (S.chart (ip p)).open_source isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo fun p _ =>
    mem_iUnion.2 ⟨p, hps p, mem_ball_self (hrp p)⟩
  -- the finite family of discs
  let κ := {p // p ∈ t}
  let idx : κ → S.ι := fun k => ip k.1
  let cc : κ → ℂ := fun k => S.chart (ip k.1) k.1
  let rr : κ → ℝ := fun k => rp k.1
  let K : κ → Set ℂ := fun k => closedBall (cc k) (rr k)
  let L : κ → Set ℂ := fun k => closedBall (cc k) (2 * rr k)
  have hrr : ∀ k, 0 < rr k := fun k => hrp k.1
  have hsubk : ∀ k, closedBall (cc k) (3 * rr k) ⊆ (S.chart (idx k)).target := fun k => hsub k.1
  have hKT : ∀ k, K k ⊆ (S.chart (idx k)).target := fun k =>
    (closedBall_subset_closedBall (by linarith [hrr k])).trans (hsubk k)
  have hLT : ∀ k, L k ⊆ (S.chart (idx k)).target := fun k =>
    (closedBall_subset_closedBall (by linarith [hrr k])).trans (hsubk k)
  have hcov : ∀ p : M, ∃ k, p ∈ (S.chart (idx k)).source ∧ S.chart (idx k) p ∈ K k := by
    intro p
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    exact ⟨⟨q, hq⟩, hpq.1, ball_subset_closedBall hpq.2⟩
  obtain ⟨A, hA, htrans⟩ := exists_transfer_bound S idx K L (fun k => isCompact_closedBall _ _)
    hKT (fun k => isCompact_closedBall _ _) hLT hcov
  -- nets
  have hnet : ∀ k, ∃ P ⊆ K k, P.Finite ∧ K k ⊆ ⋃ x ∈ P, ball x (rr k / (2 * (A + 1))) :=
    fun k => finite_cover_balls_of_compact (isCompact_closedBall _ _) (by
      have := hrr k; positivity)
  choose P hPK hPfin hPcov using hnet
  haveI : ∀ k, Fintype (P k) := fun k => (hPfin k).fintype
  let J := Σ k : κ, P k
  let ev : holForms S →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j =>
    (LinearMap.proj (R := ℂ) (φ := fun _ : ℂ => ℂ) j.2.1).comp
      ((LinearMap.proj (R := ℂ) (φ := fun _ : S.ι => ℂ → ℂ) (idx j.1)).comp
        (holForms S).subtype)
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hzero : ∀ k, ∀ q ∈ P k, f.1 (idx k) q = 0 := fun k q hq =>
      congrFun hf ⟨k, q, hq⟩
    -- halving of bounds
    have hhalf : ∀ β, 0 ≤ β → (∀ k, ∀ w ∈ K k, ‖f.1 (idx k) w‖ ≤ β) →
        ∀ k, ∀ w ∈ K k, ‖f.1 (idx k) w‖ ≤ β / 2 := by
      intro β hβ hK k w hw
      have hLb := htrans f β hβ hK k
      obtain ⟨q, hqP, hwq⟩ := mem_iUnion₂.1 (hPcov k hw)
      have hmv := norm_sub_le_of_bound (S.chart (idx k)).open_target (f.2.1 (idx k)) (hrr k)
        (hsubk k) hLb w hw q (hPK k hqP)
      rw [hzero k q hqP, sub_zero] at hmv
      have hd : ‖w - q‖ ≤ rr k / (2 * (A + 1)) := by
        rw [← dist_eq_norm]; exact (mem_ball.1 hwq).le
      have hr := hrr k
      calc ‖f.1 (idx k) w‖ ≤ A * β / rr k * ‖w - q‖ := hmv
        _ ≤ A * β / rr k * (rr k / (2 * (A + 1))) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
        _ = β / 2 * (A / (A + 1)) := by field_simp
        _ ≤ β / 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).2 (by linarith)) (by positivity)
        _ = β / 2 := mul_one _
    -- an initial bound
    have hb0 : ∀ k, ∃ B, ∀ w ∈ K k, ‖f.1 (idx k) w‖ ≤ B := fun k =>
      (isCompact_closedBall _ _).exists_bound_of_continuousOn ((f.2.1 (idx k)).continuousOn.mono
        (hKT k))
    choose B hB using hb0
    set B0 := ∑ k, |B k|
    have hB0 : ∀ k, ∀ w ∈ K k, ‖f.1 (idx k) w‖ ≤ B0 := fun k w hw =>
      (hB k w hw).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)))
    have hpow : ∀ n : ℕ, ∀ k, ∀ w ∈ K k, ‖f.1 (idx k) w‖ ≤ B0 * (1 / 2) ^ n := by
      intro n
      induction n with
      | zero => simpa using hB0
      | succ n ih =>
        intro k w hw
        have := hhalf _ (by positivity) ih k w hw
        rw [pow_succ]
        linarith
    refine eq_zero_of_vanish_on_discs S idx K hcov f fun k w hw => ?_
    have hlim : Tendsto (fun n : ℕ => B0 * (1 / 2 : ℝ) ^ n) atTop (𝓝 (B0 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul B0
    rw [mul_zero] at hlim
    have := ge_of_tendsto' hlim fun n => hpow n k w hw
    exact norm_le_zero_iff.1 this
  exact Module.Finite.of_injective ev hev

end ArithCoh.Theta
