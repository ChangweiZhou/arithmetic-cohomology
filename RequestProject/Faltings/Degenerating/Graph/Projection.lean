import RequestProject.Faltings.Degenerating.Graph.Basic

/-!
# Faltings (2021), Lemma 2: the `s`-orthogonal projection onto `X = H₁(Γ,ℝ)`

`proj Γ s x = x - s⁻¹ dᵗ u` where `Δ(s) u = d x`.  We prove that it is the
`s`-orthogonal projection onto the cycle space (characterization by
`Px ∈ X` and `x - Px ⊥_s X`), that it is linear, idempotent, invariant under
scaling `s ↦ c·s`, and Lemma 2 (the uniform bound
`|(Px)_a| ≤ 2 Σ_e |x_e|`, independent of `s`), reusing the repo operator
`connectedWeightedCycleLinear`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable (Γ : GenusGraph V E)

/-- The `s`-orthogonal projection `ℝ^E → X`. -/
def proj (s x : E → ℝ) : E → ℝ :=
  fun e => x e - current Γ.src Γ.dst s (Γ.pot s (divergence Γ.src Γ.dst x)) e

variable {Γ} {s : E → ℝ}

theorem proj_mem (hs : ∀ e, 0 < s e) (x : E → ℝ) : Γ.proj s x ∈ Γ.cycles := by
  rw [mem_cycles]
  intro v
  change divergence Γ.src Γ.dst (fun e => x e - current Γ.src Γ.dst s
    (Γ.pot s (divergence Γ.src Γ.dst x)) e) v = 0
  rw [divergence_sub]
  change _ - laplacian Γ.src Γ.dst s _ v = 0
  rw [Γ.pot_spec hs _ (Γ.sum_divergence x)]
  ring

/-- Residual orthogonality: `x - Px ⊥_s X`. -/
theorem proj_orth (hs : ∀ e, 0 < s e) (x z : E → ℝ) (hz : z ∈ Γ.cycles) :
    sInner s (fun e => x e - Γ.proj s x e) z = 0 := by
  rw [mem_cycles] at hz
  unfold sInner proj
  simp only [sub_sub_cancel]
  rw [weighted_pairing Γ.src Γ.dst s (fun e => (hs e).ne')]
  simp [hz]

/-- Characterization: `Px` is the unique `y ∈ X` with `x - y ⊥_s X`. -/
theorem proj_unique (hs : ∀ e, 0 < s e) (x y : E → ℝ) (hy : y ∈ Γ.cycles)
    (horth : ∀ z ∈ Γ.cycles, sInner s (fun e => x e - y e) z = 0) :
    Γ.proj s x = y := by
  set d : E → ℝ := fun e => Γ.proj s x e - y e
  have hd : d ∈ Γ.cycles := by
    have := Γ.cycles.sub_mem (proj_mem hs x) hy
    simpa [d, sub_eq_add_neg] using this
  have h1 := horth d hd
  have h2 := proj_orth hs x d hd
  have h3 : sInner s d d = 0 := by
    have : sInner s d d = sInner s (fun e => x e - y e) d -
        sInner s (fun e => x e - Γ.proj s x e) d := by
      unfold sInner
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [d]; ring
    rw [this, h1, h2, sub_zero]
  have := eq_zero_of_sInner_self hs h3
  funext e
  have := congrFun this e
  simp only [d, Pi.zero_apply] at this
  linarith

theorem proj_of_mem (hs : ∀ e, 0 < s e) {x : E → ℝ} (hx : x ∈ Γ.cycles) :
    Γ.proj s x = x :=
  proj_unique hs x x hx fun z _ => by simp [sInner]

theorem proj_add (hs : ∀ e, 0 < s e) (x y : E → ℝ) :
    Γ.proj s (x + y) = Γ.proj s x + Γ.proj s y := by
  refine proj_unique hs _ _ (Γ.cycles.add_mem (proj_mem hs x) (proj_mem hs y)) fun z hz => ?_
  have h1 := proj_orth hs x z hz
  have h2 := proj_orth hs y z hz
  unfold sInner at *
  rw [← add_zero (0 : ℝ)]
  nth_rewrite 1 [← h1]
  rw [← h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.add_apply]; ring

theorem proj_smul (hs : ∀ e, 0 < s e) (c : ℝ) (x : E → ℝ) :
    Γ.proj s (c • x) = c • Γ.proj s x := by
  refine proj_unique hs _ _ (Γ.cycles.smul_mem c (proj_mem hs x)) fun z hz => ?_
  have h1 := proj_orth hs x z hz
  unfold sInner at *
  rw [← mul_zero c, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Degree-0 homogeneity: `P_{c s} = P_s` for `c > 0`. -/
theorem proj_scale (hs : ∀ e, 0 < s e) {c : ℝ} (hc : 0 < c) (x : E → ℝ) :
    Γ.proj (fun e => c * s e) x = Γ.proj s x := by
  have hcs : ∀ e, 0 < c * s e := fun e => mul_pos hc (hs e)
  refine proj_unique hcs _ _ (proj_mem hs x) fun z hz => ?_
  have h1 := proj_orth hs x z hz
  unfold sInner at *
  rw [← mul_zero c, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- `P` as a linear map. -/
def projLin (hs : ∀ e, 0 < s e) : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := Γ.proj s
  map_add' := proj_add hs
  map_smul' := proj_smul hs

theorem projLin_isProj (hs : ∀ e, 0 < s e) :
    LinearMap.IsProj Γ.cycles (projLin (Γ := Γ) (s := s) hs) :=
  ⟨fun x => proj_mem hs x, fun _ hx => proj_of_mem hs hx⟩

/-- `⟨Px, Px⟩_s = ⟨Px, x⟩_s`. -/
theorem sInner_proj_proj (hs : ∀ e, 0 < s e) (x : E → ℝ) :
    sInner s (Γ.proj s x) (Γ.proj s x) = sInner s x (Γ.proj s x) := by
  have h := proj_orth (Γ := Γ) hs x _ (proj_mem hs x)
  unfold sInner at *
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- Faltings 2021, **Lemma 2**: the `s`-orthogonal projection onto `X` is
uniformly bounded, independently of `s`: `|(P x)_a| ≤ 2 Σ_e |x_e|`. -/
theorem proj_abs_le (hs : ∀ e, 0 < s e) (x : E → ℝ) (a : E) :
    |Γ.proj s x a| ≤ 2 * ∑ e, |x e| := by
  have key : Γ.proj s x =
      connectedWeightedCycleLinear Γ.src Γ.dst s hs Γ.conn (Γ.src a) x := by
    refine proj_unique hs _ _ ?_ fun z hz => ?_
    · rw [mem_cycles]
      exact (connectedWeightedCycleLinear_range_iff Γ.src Γ.dst s hs Γ.conn (Γ.src a) _).mp
        ⟨x, rfl⟩
    · rw [mem_cycles] at hz
      exact weightedCycleOperator_residual_orthogonal Γ.src Γ.dst s (fun e => (hs e).ne')
        _ x z hz
  rw [key]
  exact connectedWeightedCycleLinear_abs_le Γ.src Γ.dst s hs Γ.conn (Γ.src a) x a

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
