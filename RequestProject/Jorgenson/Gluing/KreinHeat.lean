module

public import RequestProject.Jorgenson.Gluing.KreinForm
public import RequestProject.Archimedean.ComplexFibreMinimalHeatZetaInterface
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Trace of a resolvent difference as a Laplace transform of heat traces (item B4d)

Design spike `docs/Jorgenson/DESIGN_SPIKE_C3C4.md`, §2.2(a)–(b), item B4d and risk (R3) ("the
positive-compact trace lemma"). Real Hilbert space `H`; all statements are abstract.

**Sorted eigenbases.** `SortedEigenbasis A`: a Hilbert basis `b : ℕ → H` with `A bⱼ = aⱼ bⱼ`,
`a` antitone and `≥ 0` (a nonnegative compact self-adjoint operator with its eigenvalues listed
decreasingly with multiplicity, e.g. a resolvent `(λ + Δ)⁻¹` of an operator `Δ ≥ 0` with compact
resolvent and eigenvalues `λ₀ ≤ λ₁ ≤ …`).

* `SortedEigenbasis.hasSum_inner_apply`: `⟪x, A x⟫ = Σ aⱼ ⟪bⱼ, x⟫²`.
* `SortedEigenbasis.sum_inner_apply_le` (**Ky Fan maximum principle**): for any orthonormal
  `e₀, …, e_{N-1}`, `Σₖ ⟪eₖ, A eₖ⟫ ≤ a₀ + … + a_{N-1}`.
* `SortedEigenbasis.ev_le_of_inner_le` (**min-max comparison**): if `⟪x, B x⟫ ≤ ⟪x, A x⟫` for
  all `x`, then `bⱼ ≤ aⱼ` for every `j` (eigenvalues of `B` vs `A`, both sorted).
* `tendsto_sum_ev_sub` (**trace of a difference of positive compact operators**): if `A − B` is
  nuclear, `Σ_{j<N} (aⱼ − bⱼ) → Tr(A − B)` (two-sided Ky Fan squeeze; no ordering between `A`
  and `B` needed). With `B ≤ A`, `hasSum_ev_sub`: `Σ (aⱼ − bⱼ) = Tr(A − B)` absolutely.

**Laplace form.** `trace_sub_eq_laplace`: if `G bⱼ = (λ + ℓⱼ)⁻¹ bⱼ`, `G_D cⱼ = (λ + mⱼ)⁻¹ cⱼ`
(`ℓ, m` monotone, `≥ 0`), `G_D ≤ G`, `G − G_D` nuclear and both heat traces are finite, then
`ℓⱼ ≤ mⱼ`, and

  `Tr(G − G_D) = ∫₀^∞ e^{-λt} (θ(t) − θ_D(t)) dt`,  `θ = spectralTrace ℓ`, `θ_D = spectralTrace m`

with the integrand integrable (monotone convergence / Tonelli).

**Krein form.** `FormData.inner_dirichletResolvent_le`: `G_D ≤ G` (from `G − G_D = P R⁻¹ P*`).
`ClosedForm.trace_dtnInv_deriv_eq_laplace`: for a closed form, `Tr(R(λ)⁻¹ R′(λ)) =
∫₀^∞ e^{-λt} (θ(t) − θ_D(t)) dt` given sorted eigenbases of the two resolvents.
`laplace_doubleDifference_eq_sum_trace`: for four surfaces whose Dirichlet heat traces cancel in
the alternating sum, `∫₀^∞ e^{-λt} D(t) dt = Σ± Tr(R⁻¹ R′)` with `D = θ₁ − θ₀ − θ₁' + θ₀'`, the
Laplace-transformed integrand of `DoubleDifferenceZeta.doubleDifference_logDet_laplace`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap MeasureTheory Set Finset

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.KreinHeat

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Archimedean.HeatZetaBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A Hilbert eigenbasis of `A`, indexed by `ℕ`, with eigenvalues listed decreasingly and
nonnegative. -/
structure SortedEigenbasis (A : H →L[ℝ] H) where
  /-- The eigenbasis. -/
  b : HilbertBasis ℕ ℝ H
  /-- The eigenvalues. -/
  ev : ℕ → ℝ
  apply_b : ∀ j, A (b j) = ev j • b j
  antitone : Antitone ev
  nonneg : ∀ j, 0 ≤ ev j

namespace SortedEigenbasis

variable {A : H →L[ℝ] H} (e : SortedEigenbasis A)

/-- Parseval: `‖x‖² = Σ ⟪bⱼ, x⟫²`. -/
theorem hasSum_sq_inner {κ : Type*} (b : HilbertBasis κ ℝ H) (x : H) :
    HasSum (fun j => ⟪b j, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun j => ?_
  rw [real_inner_comm x (b j), sq]

/-- `⟪x, A x⟫ = Σ aⱼ ⟪bⱼ, x⟫²`. -/
theorem hasSum_inner_apply (x : H) :
    HasSum (fun j => e.ev j * ⟪e.b j, x⟫_ℝ ^ 2) ⟪x, A x⟫_ℝ := by
  have h1 : HasSum (fun j => ⟪e.b j, x⟫_ℝ • e.b j) x := by
    simpa [HilbertBasis.repr_apply_apply] using e.b.hasSum_repr x
  have h2 := (innerSL ℝ x).hasSum (A.hasSum h1)
  refine h2.congr_fun fun j => ?_
  simp only [innerSL_apply_apply, map_smul, e.apply_b, smul_eq_mul]
  rw [real_inner_comm x (e.b j)]; ring

theorem inner_b_apply_b (j : ℕ) : ⟪e.b j, A (e.b j)⟫_ℝ = e.ev j := by
  rw [e.apply_b, inner_smul_right, real_inner_self_eq_norm_sq, e.b.orthonormal.1 j]; ring

theorem sum_inner_b_apply_b (N : ℕ) :
    ∑ k ∈ range N, ⟪e.b k, A (e.b k)⟫_ℝ = ∑ k ∈ range N, e.ev k :=
  Finset.sum_congr rfl fun k _ => e.inner_b_apply_b k

/-- The elementary rearrangement inequality behind Ky Fan: for `a` antitone and weights
`wⱼ ∈ [0,1]` with total mass `N`, `Σ aⱼ wⱼ ≤ a₀ + … + a_{N-1}`. -/
theorem rearrangement {a w : ℕ → ℝ} (ha : Antitone a) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∀ j, w j ≤ 1) {N : ℕ} (hw : HasSum w N) {s : ℝ} (has : HasSum (fun j => a j * w j) s) :
    s ≤ ∑ j ∈ range N, a j := by
  classical
  have hind : HasSum (fun j : ℕ => if j < N then a j else 0) (∑ j ∈ range N, a j) := by
    have h : HasSum (fun j : ℕ => if j < N then a j else 0)
        (∑ j ∈ range N, if j < N then a j else 0) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by
        simp only [Finset.mem_range] at hj; simp [hj])
    convert h using 1
    exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]
  have hind1 : HasSum (fun j : ℕ => if j < N then (1 : ℝ) else 0) N := by
    have h : HasSum (fun j : ℕ => if j < N then (1 : ℝ) else 0)
        (∑ j ∈ range N, if j < N then (1 : ℝ) else 0) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by
        simp only [Finset.mem_range] at hj; simp [hj])
    convert h using 1
    rw [Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj)]]
    simp
  have hL := has.sub hind
  have hR := (hw.sub hind1).mul_left (a N)
  have hle := hasSum_le (fun j => ?_) hL hR
  · rw [sub_self, mul_zero] at hle; linarith
  · by_cases hj : j < N
    · simp only [hj, if_true]
      have : a N ≤ a j := ha hj.le
      nlinarith [hw1 j]
    · simp only [hj, if_false, sub_zero]
      have : a j ≤ a N := ha (not_lt.1 hj)
      nlinarith [hw0 j]

/-- **Ky Fan maximum principle**: `Σₖ ⟪eₖ, A eₖ⟫ ≤ a₀ + … + a_{N-1}` for any orthonormal
family `e₀, …, e_{N-1}`. -/
theorem sum_inner_apply_le {N : ℕ} (f : Fin N → H) (hf : Orthonormal ℝ f) :
    ∑ k, ⟪f k, A (f k)⟫_ℝ ≤ ∑ j ∈ range N, e.ev j := by
  set w : ℕ → ℝ := fun j => ∑ k, ⟪e.b j, f k⟫_ℝ ^ 2
  have hw : HasSum w N := by
    have := hasSum_sum (s := Finset.univ) fun k _ => hasSum_sq_inner e.b (f k)
    simp only [hf.1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    exact this
  have has : HasSum (fun j => e.ev j * w j) (∑ k, ⟪f k, A (f k)⟫_ℝ) := by
    have := hasSum_sum (s := Finset.univ) fun k _ => e.hasSum_inner_apply (f k)
    refine this.congr_fun fun j => ?_
    simp only [w, Finset.mul_sum]
  refine rearrangement e.antitone (fun j => Finset.sum_nonneg fun k _ => sq_nonneg _)
    (fun j => ?_) hw has
  have h := hf.sum_inner_products_le (e.b j) (s := Finset.univ)
  rw [e.b.orthonormal.1 j, one_pow] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm]

/-- Ky Fan, applied to the first `N` vectors of a Hilbert basis indexed by `ℕ`. -/
theorem sum_range_inner_apply_le (c : HilbertBasis ℕ ℝ H) (N : ℕ) :
    ∑ k ∈ range N, ⟪c k, A (c k)⟫_ℝ ≤ ∑ j ∈ range N, e.ev j := by
  have := e.sum_inner_apply_le (fun k : Fin N => c k)
    (c.orthonormal.comp _ Fin.val_injective)
  simpa [Fin.sum_univ_eq_sum_range (fun k => ⟪c k, A (c k)⟫_ℝ)] using this

/-- **Min-max comparison.** If `⟪x, B x⟫ ≤ ⟪x, A x⟫` for all `x`, the sorted eigenvalues satisfy
`bⱼ ≤ aⱼ`. -/
theorem ev_le_of_inner_le {B : H →L[ℝ] H} (f : SortedEigenbasis B)
    (hle : ∀ x, ⟪x, B x⟫_ℝ ≤ ⟪x, A x⟫_ℝ) (j : ℕ) : f.ev j ≤ e.ev j := by
  classical
  -- a nonzero `x ∈ span(c₀, …, c_j)` orthogonal to `b₀, …, b_{j-1}`
  let L : (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin j → ℝ) :=
    { toFun := fun α i => ∑ k, α k * ⟪e.b i, f.b k⟫_ℝ
      map_add' := fun α β => by
        funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        funext i; simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨α, hαL, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  set x : H := ∑ k, α k • f.b k
  have hcx : ∀ m : ℕ, ⟪f.b m, x⟫_ℝ = ∑ k : Fin (j + 1), α k * (if m = k.val then 1 else 0) := by
    intro m
    simp only [x, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [orthonormal_iff_ite.1 f.b.orthonormal m k]
  have hcx_out : ∀ m, j < m → ⟪f.b m, x⟫_ℝ = 0 := by
    intro m hm
    rw [hcx]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (by have := k.2; omega), mul_zero]
  have hbx : ∀ m, m < j → ⟪e.b m, x⟫_ℝ = 0 := by
    intro m hm
    have := congrFun (LinearMap.mem_ker.1 hαL) ⟨m, hm⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    simp only [x, inner_sum, inner_smul_right]
    rw [← this]
  have hx0 : x ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k, α k ≠ 0 := by
      by_contra h; push_neg at h; exact hα0 (funext h)
    intro hx
    have h := hcx k₀.val
    rw [hx, inner_zero_right, Finset.sum_eq_single k₀ (fun k _ hk => by
      rw [if_neg (fun h' => hk (Fin.ext h'.symm)), mul_zero]) (by simp), if_pos rfl,
      mul_one] at h
    exact hk₀ h.symm
  have hxpos : 0 < ‖x‖ ^ 2 := by positivity
  -- `⟪x, A x⟫ ≤ aⱼ ‖x‖²`
  have hA : ⟪x, A x⟫_ℝ ≤ e.ev j * ‖x‖ ^ 2 :=
    hasSum_le (fun m => by
      by_cases hm : m < j
      · rw [hbx m hm]; simp
      · exact mul_le_mul_of_nonneg_right (e.antitone (not_lt.1 hm)) (sq_nonneg _))
      (e.hasSum_inner_apply x) ((hasSum_sq_inner e.b x).mul_left (e.ev j))
  -- `⟪x, B x⟫ ≥ bⱼ ‖x‖²`
  have hB : f.ev j * ‖x‖ ^ 2 ≤ ⟪x, B x⟫_ℝ :=
    hasSum_le (fun m => by
      by_cases hm : j < m
      · rw [hcx_out m hm]; simp
      · exact mul_le_mul_of_nonneg_right (f.antitone (not_lt.1 hm)) (sq_nonneg _))
      ((hasSum_sq_inner f.b x).mul_left (f.ev j)) (f.hasSum_inner_apply x)
  have := hB.trans ((hle x).trans hA)
  exact le_of_mul_le_mul_right this hxpos

end SortedEigenbasis

open SortedEigenbasis

/-- **Trace of a difference of positive compact operators.** If `A − B` is nuclear, the partial
sums of the sorted eigenvalue differences converge to `Tr(A − B)`. -/
theorem tendsto_sum_ev_sub {A B : H →L[ℝ] H} (eA : SortedEigenbasis A) (eB : SortedEigenbasis B)
    (hT : IsNuclear (A - B)) :
    Tendsto (fun N => ∑ j ∈ range N, (eA.ev j - eB.ev j)) atTop (𝓝 (trace (A - B))) := by
  have hu := (hT.hasSum_diag eA.b).tendsto_sum_nat
  have hl := (hT.hasSum_diag eB.b).tendsto_sum_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun N => ?_) (fun N => ?_)
  · simp only [ContinuousLinearMap.sub_apply, inner_sub_right, Finset.sum_sub_distrib]
    rw [eB.sum_inner_b_apply_b]
    linarith [eA.sum_range_inner_apply_le eB.b N]
  · simp only [ContinuousLinearMap.sub_apply, inner_sub_right, Finset.sum_sub_distrib]
    rw [eA.sum_inner_b_apply_b]
    linarith [eB.sum_range_inner_apply_le eA.b N]

/-- With `B ≤ A`: `Σ (aⱼ − bⱼ) = Tr(A − B)`, a sum of nonnegative terms. -/
theorem hasSum_ev_sub {A B : H →L[ℝ] H} (eA : SortedEigenbasis A) (eB : SortedEigenbasis B)
    (hle : ∀ x, ⟪x, B x⟫_ℝ ≤ ⟪x, A x⟫_ℝ) (hT : IsNuclear (A - B)) :
    (∀ j, 0 ≤ eA.ev j - eB.ev j) ∧ HasSum (fun j => eA.ev j - eB.ev j) (trace (A - B)) := by
  have h0 : ∀ j, 0 ≤ eA.ev j - eB.ev j := fun j => sub_nonneg.2 (eA.ev_le_of_inner_le eB hle j)
  exact ⟨h0, (hasSum_iff_tendsto_nat_of_nonneg h0 _).2 (tendsto_sum_ev_sub eA eB hT)⟩

/-! ### Laplace form -/

theorem integral_exp_mul_exp {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 ≤ ℓ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * Real.exp (-t * ℓ) = (s + ℓ)⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -(s + ℓ)) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  rw [show (fun t : ℝ => Real.exp (-(s * t)) * Real.exp (-t * ℓ)) =
      fun t => Real.exp (-(s + ℓ) * t) by
    funext t; rw [← Real.exp_add]; ring_nf, h]
  field_simp

theorem integrableOn_exp_mul_exp {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 ≤ ℓ) :
    IntegrableOn (fun t => Real.exp (-(s * t)) * Real.exp (-t * ℓ)) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -(s + ℓ)) (by linarith) 0
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [← Real.exp_add]; ring_nf

/-- The sorted eigenbasis of a resolvent `(λ + Δ)⁻¹` with `Δ`-eigenvalues `ℓ` monotone. -/
def resolventEigenbasis {G : H →L[ℝ] H} (b : HilbertBasis ℕ ℝ H) (ℓ : ℕ → ℝ) (hℓ : Monotone ℓ)
    (hℓ0 : ∀ j, 0 ≤ ℓ j) {s : ℝ} (hs : 0 < s) (hG : ∀ j, G (b j) = (s + ℓ j)⁻¹ • b j) :
    SortedEigenbasis G where
  b := b
  ev j := (s + ℓ j)⁻¹
  apply_b := hG
  antitone i j hij := by
    have := hℓ hij
    have h0 := hℓ0 i
    exact inv_anti₀ (by linarith) (by linarith)
  nonneg j := by have := hℓ0 j; positivity

/-- **Tr(G − G_D) as the Laplace transform of θ − θ_D.** For resolvents
`G = (λ + Δ)⁻¹`, `G_D = (λ + Δ_D)⁻¹` with sorted eigenbases (`Δ`-eigenvalues `ℓ`, `m`),
`G_D ≤ G`, `G − G_D` nuclear and both heat traces finite:
`ℓⱼ ≤ mⱼ`, the integrand is integrable, and
`Tr(G − G_D) = ∫₀^∞ e^{-λt} (spectralTrace ℓ t − spectralTrace m t) dt`. -/
theorem trace_sub_eq_laplace {G GD : H →L[ℝ] H} (b c : HilbertBasis ℕ ℝ H) {ℓ m : ℕ → ℝ}
    (hℓ : Monotone ℓ) (hm : Monotone m) (hℓ0 : ∀ j, 0 ≤ ℓ j) (hm0 : ∀ j, 0 ≤ m j)
    {s : ℝ} (hs : 0 < s)
    (hG : ∀ j, G (b j) = (s + ℓ j)⁻¹ • b j) (hGD : ∀ j, GD (c j) = (s + m j)⁻¹ • c j)
    (hle : ∀ x, ⟪x, GD x⟫_ℝ ≤ ⟪x, G x⟫_ℝ) (hT : IsNuclear (G - GD))
    (hθ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * ℓ j))
    (hθD : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * m j)) :
    (∀ j, ℓ j ≤ m j) ∧
    IntegrableOn (fun t => Real.exp (-(s * t)) * (spectralTrace ℓ t - spectralTrace m t))
      (Ioi 0) ∧
    trace (G - GD) =
      ∫ t in Ioi 0, Real.exp (-(s * t)) * (spectralTrace ℓ t - spectralTrace m t) := by
  set eG := resolventEigenbasis b ℓ hℓ hℓ0 hs hG
  set eD := resolventEigenbasis c m hm hm0 hs hGD
  obtain ⟨hdiff0, hsum⟩ := hasSum_ev_sub eG eD hle hT
  have hlm : ∀ j, ℓ j ≤ m j := by
    intro j
    have h := hdiff0 j
    change 0 ≤ (s + ℓ j)⁻¹ - (s + m j)⁻¹ at h
    have h1 : (s + m j)⁻¹ ≤ (s + ℓ j)⁻¹ := by linarith
    have := hℓ0 j; have := hm0 j
    have := (inv_le_inv₀ (by linarith) (by linarith)).1 h1
    linarith
  refine ⟨hlm, ?_⟩
  set μ : Measure ℝ := volume.restrict (Ioi 0)
  set F : ℕ → ℝ → ℝ := fun j t =>
    Real.exp (-(s * t)) * (Real.exp (-t * ℓ j) - Real.exp (-t * m j)) with hF
  have hFint : ∀ j, Integrable (F j) μ := fun j => by
    have := (integrableOn_exp_mul_exp hs (hℓ0 j)).sub (integrableOn_exp_mul_exp hs (hm0 j))
    refine this.congr ?_
    filter_upwards with t; simp only [hF, Pi.sub_apply]; ring
  have hFval : ∀ j, ∫ t, F j t ∂μ = (s + ℓ j)⁻¹ - (s + m j)⁻¹ := fun j => by
    have e1 : ∫ t, F j t ∂μ = (∫ t in Ioi 0, Real.exp (-(s * t)) * Real.exp (-t * ℓ j)) -
        ∫ t in Ioi 0, Real.exp (-(s * t)) * Real.exp (-t * m j) := by
      rw [← integral_sub (integrableOn_exp_mul_exp hs (hℓ0 j))
        (integrableOn_exp_mul_exp hs (hm0 j))]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hF]; ring
    rw [e1, integral_exp_mul_exp hs (hℓ0 j), integral_exp_mul_exp hs (hm0 j)]
  have hFnn : ∀ j, ∀ t, 0 < t → 0 ≤ F j t := fun j t ht => by
    simp only [hF]
    refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_exp.2 ?_))
    nlinarith [hlm j]
  have hFnorm : ∀ j, ∫ t, ‖F j t‖ ∂μ = (s + ℓ j)⁻¹ - (s + m j)⁻¹ := fun j => by
    rw [← hFval j]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnn j t ht)]
  have hsumF : Summable fun j => ∫ t, ‖F j t‖ ∂μ := by
    simp only [hFnorm]; exact hsum.summable
  have hHS := hasSum_integral_of_summable_integral_norm hFint hsumF
  simp only [hFval] at hHS
  -- the pointwise sum
  have hpt : ∀ t, 0 < t → ∑' j, F j t =
      Real.exp (-(s * t)) * (spectralTrace ℓ t - spectralTrace m t) := fun t ht => by
    simp only [hF, spectralTrace]
    rw [tsum_mul_left, Summable.tsum_sub (hθ t ht) (hθD t ht)]
  have hFsum_t : ∀ t, 0 < t → Summable fun j => F j t := fun t ht => by
    simp only [hF]; exact ((hθ t ht).sub (hθD t ht)).mul_left _
  have hcongr : (fun t => ∑' j, F j t) =ᵐ[μ]
      fun t => Real.exp (-(s * t)) * (spectralTrace ℓ t - spectralTrace m t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact hpt t ht
  -- integrability of the pointwise sum (monotone convergence)
  have hmeas : AEStronglyMeasurable (fun t => ∑' j, F j t) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N t => ∑ j ∈ range N, F j t) (fun N => ?_) ?_
    · exact (range N).aestronglyMeasurable_fun_sum fun j _ => (hFint j).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (hFsum_t t ht).hasSum.tendsto_sum_nat
  have hnn : 0 ≤ᵐ[μ] fun t => ∑' j, F j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact tsum_nonneg fun j => hFnn j t ht
  have hInt : Integrable (fun t => ∑' j, F j t) μ := by
    refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    have e1 : ∫⁻ t, ENNReal.ofReal (∑' j, F j t) ∂μ = ∫⁻ t, ∑' j, ENNReal.ofReal (F j t) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact ENNReal.ofReal_tsum_of_nonneg (fun j => hFnn j t ht) (hFsum_t t ht)
    rw [e1, lintegral_tsum (fun j => (hFint j).aemeasurable.ennreal_ofReal)]
    have e2 : ∀ j, ∫⁻ t, ENNReal.ofReal (F j t) ∂μ =
        ENNReal.ofReal ((s + ℓ j)⁻¹ - (s + m j)⁻¹) := fun j => by
      rw [← hFval j, ofReal_integral_eq_lintegral_ofReal (hFint j)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact hFnn j t ht
    simp only [e2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun i => (s + ℓ i)⁻¹ - (s + m i)⁻¹) hdiff0
      hsum.summable]
    exact ENNReal.ofReal_lt_top
  refine ⟨(hInt.congr hcongr), ?_⟩
  rw [← integral_congr_ae hcongr]
  exact hsum.unique hHS

/-! ### The Krein setting -/

/-- `G_D ≤ G` for the Krein data: `G − G_D = P R⁻¹ P* ≥ 0`. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.FormData.inner_dirichletResolvent_le {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (S : FormData V B H) (f : H) :
    ⟪f, S.dirichletResolvent f⟫_ℝ ≤ ⟪f, S.resolvent f⟫_ℝ := by
  have h := congrArg (fun T : H →L[ℝ] H => ⟪f, T f⟫_ℝ) S.krein
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply] at h
  rw [← adjoint_inner_left S.poisson] at h
  obtain ⟨c, hc, hb⟩ := S.dtnInv_lower_bound
  have := hb (adjoint S.poisson f)
  have : 0 ≤ ⟪f, S.resolvent f⟫_ℝ - ⟪f, S.dirichletResolvent f⟫_ℝ := by
    rw [h]; exact le_trans (by positivity) this
  linarith

/-- **Krein trace = Laplace transform of θ − θ_D.** For a closed form, `λ > 0`, sorted
eigenbases of `(A + λ)⁻¹` and `(A_D + λ)⁻¹` (eigenvalues `ℓ`, `m` of `A`, `A_D`), finite heat
traces and trace-class resolvent difference:
`Tr(R(λ)⁻¹ R′(λ)) = ∫₀^∞ e^{-λt} (θ(t) − θ_D(t)) dt`. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.trace_dtnInv_deriv_eq_laplace {V B : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (F : ClosedForm V B H) {s : ℝ} (hs : 0 < s) (b c : HilbertBasis ℕ ℝ H) {ℓ m : ℕ → ℝ}
    (hℓ : Monotone ℓ) (hm : Monotone m) (hℓ0 : ∀ j, 0 ≤ ℓ j) (hm0 : ∀ j, 0 ≤ m j)
    (hG : ∀ j, (F.toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j)
    (hGD : ∀ j, (F.toFormData s hs).dirichletResolvent (c j) = (s + m j)⁻¹ • c j)
    (hT : IsNuclear ((F.toFormData s hs).resolvent - (F.toFormData s hs).dirichletResolvent))
    (hθ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * ℓ j))
    (hθD : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * m j)) :
    IntegrableOn (fun t => Real.exp (-(s * t)) * (spectralTrace ℓ t - spectralTrace m t))
      (Ioi 0) ∧
    trace ((F.toFormData s hs).dtnInv ∘L deriv F.R s) =
      ∫ t in Ioi 0, Real.exp (-(s * t)) * (spectralTrace ℓ t - spectralTrace m t) := by
  obtain ⟨-, hI, hE⟩ := trace_sub_eq_laplace b c hℓ hm hℓ0 hm0 hs hG hGD
    ((F.toFormData s hs).inner_dirichletResolvent_le) hT hθ hθD
  exact ⟨hI, (F.trace_resolvent_sub_eq_trace_dtnInv_deriv hs hT).symm.trans hE⟩

/-- **Four-surface bridge.** If `Tₖ = ∫₀^∞ e^{-λt} (θₖ − θ_{D,k})` (integrably) for the four
surfaces and the Dirichlet heat traces cancel in the alternating sum, then the Laplace transform
of `D = θ₁ − θ₀ − θ₁' + θ₀'` (the integrand of `doubleDifference_logDet_laplace`) is
`T₁ − T₀ − T₁' + T₀'`. -/
theorem laplace_doubleDifference_eq_sum_trace {s : ℝ}
    {θ₁ θ₀ θ₁' θ₀' δ₁ δ₀ δ₁' δ₀' : ℝ → ℝ} {T₁ T₀ T₁' T₀' : ℝ}
    (h₁ : IntegrableOn (fun t => Real.exp (-(s * t)) * (θ₁ t - δ₁ t)) (Ioi 0))
    (h₀ : IntegrableOn (fun t => Real.exp (-(s * t)) * (θ₀ t - δ₀ t)) (Ioi 0))
    (h₁' : IntegrableOn (fun t => Real.exp (-(s * t)) * (θ₁' t - δ₁' t)) (Ioi 0))
    (h₀' : IntegrableOn (fun t => Real.exp (-(s * t)) * (θ₀' t - δ₀' t)) (Ioi 0))
    (e₁ : T₁ = ∫ t in Ioi 0, Real.exp (-(s * t)) * (θ₁ t - δ₁ t))
    (e₀ : T₀ = ∫ t in Ioi 0, Real.exp (-(s * t)) * (θ₀ t - δ₀ t))
    (e₁' : T₁' = ∫ t in Ioi 0, Real.exp (-(s * t)) * (θ₁' t - δ₁' t))
    (e₀' : T₀' = ∫ t in Ioi 0, Real.exp (-(s * t)) * (θ₀' t - δ₀' t))
    (hδ : ∀ t, 0 < t → δ₁ t - δ₀ t - δ₁' t + δ₀' t = 0) :
    ∫ t in Ioi 0, Real.exp (-(s * t)) * (θ₁ t - θ₀ t - θ₁' t + θ₀' t) = T₁ - T₀ - T₁' + T₀' := by
  have i10 : IntegrableOn (fun t => Real.exp (-(s * t)) * (θ₁ t - δ₁ t) -
      Real.exp (-(s * t)) * (θ₀ t - δ₀ t)) (Ioi 0) := h₁.sub h₀
  have i3 : IntegrableOn (fun t => Real.exp (-(s * t)) * (θ₁ t - δ₁ t) -
      Real.exp (-(s * t)) * (θ₀ t - δ₀ t) - Real.exp (-(s * t)) * (θ₁' t - δ₁' t)) (Ioi 0) :=
    i10.sub h₁'
  calc ∫ t in Ioi 0, Real.exp (-(s * t)) * (θ₁ t - θ₀ t - θ₁' t + θ₀' t)
      = ∫ t in Ioi 0, ((Real.exp (-(s * t)) * (θ₁ t - δ₁ t) -
          Real.exp (-(s * t)) * (θ₀ t - δ₀ t) - Real.exp (-(s * t)) * (θ₁' t - δ₁' t)) +
          Real.exp (-(s * t)) * (θ₀' t - δ₀' t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have := hδ t ht
        linear_combination (Real.exp (-(s * t))) * this
    _ = _ := by
        rw [integral_add i3 h₀', integral_sub i10 h₁', integral_sub h₁ h₀, e₁, e₀, e₁', e₀']

end ArithCoh.Jorgenson.Gluing.KreinHeat
