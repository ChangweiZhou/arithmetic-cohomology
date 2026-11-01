module

public import RequestProject.Jorgenson.Gluing.KreinHeat

/-!
# Spectral inputs (T4), part 1: sorting eigenbases and the Dirichlet counting bound

Target T4 of `docs/Jorgenson/ROADMAP.md` ("Path to `hdd` (B6)"). The trace theorems of
`Gluing/KreinHeat.lean` (`trace_sub_eq_laplace`, `ClosedForm.trace_dtnInv_deriv_eq_laplace`) take
Hilbert eigenbases **indexed by `ℕ` with monotone eigenvalues** (`hG`, `hGD`, `hℓ`, `hm`) and
finite heat traces (`hθ`, `hθD`). This file is abstract (real Hilbert space `H`) and turns
*unsorted* eigenbases into such data.

* `finite_le_of_summable_exp`: a finite heat trace `Σ e^{-t ℓⱼ} < ∞` (one `t > 0`) forces finite
  sublevel sets `{j | ℓⱼ ≤ C}`.
* `exists_equiv_nat_monotone`: a function on an infinite type with finite sublevel sets is
  enumerated monotonically by `ℕ` (greedy enumeration).
* `infinite_of_hilbertBasis`: if `H` has a Hilbert basis indexed by `ℕ`, every Hilbert basis of
  `H` has infinite index type.
* `HilbertBasis.reindexEquiv`: a Hilbert basis reindexed along an equivalence.
* `exists_sorted_resolvent_basis`: from a Hilbert eigenbasis `G cₖ = (s + ℓₖ)⁻¹ cₖ` on an
  infinite index type with finite sublevel sets, a sorted `ℕ`-indexed one with the same heat
  trace (`spectralTrace_comp_equiv`).
* `finite_le_of_le_resolvent` (**Dirichlet counting bound**): if `⟪x, G_D x⟫ ≤ ⟪x, G x⟫`, `G` has
  a Hilbert eigenbasis with eigenvalues `(s + ℓⱼ)⁻¹` and finite sublevel sets of `ℓ`, then any
  orthonormal family of eigenvectors `G_D cₖ = (s + mₖ)⁻¹ cₖ` has finite sublevel sets of `m`
  (`#{m ≤ C} ≤ #{ℓ ≤ C}`; no compactness is used).
* `exists_sorted_dirichlet_basis`: hence a sorted `ℕ`-indexed Dirichlet eigenbasis with
  `ℓⱼ ≤ mⱼ` and a finite Dirichlet heat trace (`hθD` from `hθ`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology Set Finset

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.SpectralInputs

open ArithCoh.Archimedean.HeatZetaBridge ArithCoh.Jorgenson.Gluing.KreinHeat

/-! ### Finite sublevel sets -/

/-- A finite heat trace at one positive time forces finite sublevel sets. -/
theorem finite_le_of_summable_exp {J : Type*} {ℓ : J → ℝ} {t : ℝ} (ht : 0 < t)
    (h : Summable fun j => Real.exp (-t * ℓ j)) (C : ℝ) : {j | ℓ j ≤ C}.Finite := by
  have h0 := h.tendsto_cofinite_zero
  have hev : ∀ᶠ j in cofinite, Real.exp (-t * ℓ j) < Real.exp (-t * C) :=
    h0.eventually (gt_mem_nhds (Real.exp_pos _))
  refine (Filter.eventually_cofinite.1 hev).subset ?_
  intro j hj
  simp only [Set.mem_setOf_eq, not_lt] at hj ⊢
  exact Real.exp_le_exp.2 (by nlinarith)

/-! ### Monotone enumeration -/

section Enum

attribute [local instance] Classical.propDecidable

variable {J : Type*} (f : J → ℝ)

theorem exists_min_compl [Infinite J] (hf : ∀ C, {j | f j ≤ C}.Finite) (F : Finset J) :
    ∃ j, j ∉ F ∧ ∀ i, i ∉ F → f j ≤ f i := by
  obtain ⟨j₀, hj₀⟩ := Infinite.exists_notMem_finset F
  have hfin : {i | i ∉ F ∧ f i ≤ f j₀}.Finite := (hf (f j₀)).subset fun i hi => hi.2
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ f hfin ⟨j₀, hj₀, le_rfl⟩
  refine ⟨j, hj.1, fun i hi => ?_⟩
  by_cases h : f i ≤ f j₀
  · exact hmin i ⟨hi, h⟩
  · exact le_trans hj.2 (le_of_not_ge h)

variable [Infinite J] (hf : ∀ C, {j | f j ≤ C}.Finite)

/-- A minimiser of `f` outside `F`. -/
def pick (F : Finset J) : J := Classical.choose (exists_min_compl f hf F)

theorem pick_not_mem (F : Finset J) : pick f hf F ∉ F :=
  (Classical.choose_spec (exists_min_compl f hf F)).1

theorem pick_le (F : Finset J) {i : J} (hi : i ∉ F) : f (pick f hf F) ≤ f i :=
  (Classical.choose_spec (exists_min_compl f hf F)).2 i hi

/-- The first `n` enumerated elements. -/
def stage : ℕ → Finset J
  | 0 => ∅
  | n + 1 => insert (pick f hf (stage n)) (stage n)

/-- The greedy enumeration. -/
def enum (n : ℕ) : J := pick f hf (stage f hf n)

theorem stage_succ (n : ℕ) : stage f hf (n + 1) = insert (enum f hf n) (stage f hf n) := by
  rfl

theorem stage_mono {m n : ℕ} (h : m ≤ n) : stage f hf m ⊆ stage f hf n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (by rw [stage_succ]; exact Finset.subset_insert _ _)

theorem enum_mem_stage {m n : ℕ} (h : m < n) : enum f hf m ∈ stage f hf n :=
  stage_mono f hf h (by rw [stage_succ]; exact Finset.mem_insert_self _ _)

theorem enum_not_mem_stage (n : ℕ) : enum f hf n ∉ stage f hf n := pick_not_mem f hf _

theorem mem_stage {n : ℕ} {j : J} (h : j ∈ stage f hf n) : ∃ m < n, enum f hf m = j := by
  induction n with
  | zero => simp [stage] at h
  | succ n ih =>
    rw [stage_succ, Finset.mem_insert] at h
    rcases h with h | h
    · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
    · obtain ⟨m, hm, e⟩ := ih h
      exact ⟨m, Nat.lt_succ_of_lt hm, e⟩

theorem enum_injective : Function.Injective (enum f hf) := by
  intro m n h
  by_contra hmn
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · exact enum_not_mem_stage f hf n (h ▸ enum_mem_stage f hf hlt)
  · exact enum_not_mem_stage f hf m (h ▸ enum_mem_stage f hf hlt)

theorem enum_monotone : Monotone (f ∘ enum f hf) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have h : enum f hf (n + 1) ∉ stage f hf n := fun hm =>
    enum_not_mem_stage f hf (n + 1) (by rw [stage_succ]; exact Finset.mem_insert_of_mem hm)
  exact pick_le f hf _ h

theorem enum_surjective : Function.Surjective (enum f hf) := by
  intro j
  by_contra hj
  push_neg at hj
  have hnot : ∀ n, j ∉ stage f hf n := fun n hm => by
    obtain ⟨m, -, e⟩ := mem_stage f hf hm
    exact hj m e
  have hle : ∀ n, enum f hf n ∈ {i | f i ≤ f j} := fun n => pick_le f hf _ (hnot n)
  exact Set.infinite_of_injective_forall_mem (enum_injective f hf) hle (hf (f j))

end Enum

/-- **Monotone enumeration.** A real function on an infinite type with finite sublevel sets is
enumerated monotonically by `ℕ`. -/
theorem exists_equiv_nat_monotone {J : Type*} [Infinite J] (f : J → ℝ)
    (hf : ∀ C, {j | f j ≤ C}.Finite) : ∃ e : ℕ ≃ J, Monotone (f ∘ e) :=
  ⟨Equiv.ofBijective _ ⟨enum_injective f hf, enum_surjective f hf⟩, enum_monotone f hf⟩

/-! ### Hilbert bases -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `H` has a Hilbert basis indexed by `ℕ`, every Hilbert basis has infinite index type. -/
theorem infinite_of_hilbertBasis {K : Type*} (b : HilbertBasis ℕ ℝ H) (c : HilbertBasis K ℝ H) :
    Infinite K := by
  by_contra hK
  rw [not_infinite_iff_finite] at hK
  haveI := Fintype.ofFinite K
  haveI : FiniteDimensional ℝ H := (c.toOrthonormalBasis).toBasis.finiteDimensional_of_finite
  haveI := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- A Hilbert basis reindexed along an equivalence `e : ι' ≃ ι`:
`(c.reindexEquiv e) j = c (e j)`. -/
def _root_.HilbertBasis.reindexEquiv {ι ι' : Type*} (c : HilbertBasis ι ℝ H) (e : ι' ≃ ι) :
    HilbertBasis ι' ℝ H :=
  HilbertBasis.mk (v := fun j => c (e j)) (c.orthonormal.comp e e.injective) (by
    have : Set.range (fun j => c (e j)) = Set.range c := e.surjective.range_comp c
    rw [this, c.dense_span])

@[simp] theorem _root_.HilbertBasis.reindexEquiv_apply {ι ι' : Type*} (c : HilbertBasis ι ℝ H)
    (e : ι' ≃ ι) (j : ι') : c.reindexEquiv e j = c (e j) := by
  simp [HilbertBasis.reindexEquiv]

theorem spectralTrace_comp_equiv {ι ι' : Type*} (ℓ : ι → ℝ) (e : ι' ≃ ι) (t : ℝ) :
    spectralTrace (ℓ ∘ e) t = spectralTrace ℓ t := by
  unfold spectralTrace
  exact e.tsum_eq (fun i => Real.exp (-t * ℓ i))

/-- **Sorting a resolvent eigenbasis.** -/
theorem exists_sorted_resolvent_basis {G : H →L[ℝ] H} {K : Type*} [Infinite K]
    (c : HilbertBasis K ℝ H) (ℓ : K → ℝ) {s : ℝ} (hG : ∀ k, G (c k) = (s + ℓ k)⁻¹ • c k)
    (hfin : ∀ C, {k | ℓ k ≤ C}.Finite) :
    ∃ e : ℕ ≃ K, Monotone (ℓ ∘ e) ∧
      ∀ j, G (c.reindexEquiv e j) = (s + (ℓ ∘ e) j)⁻¹ • c.reindexEquiv e j := by
  obtain ⟨e, he⟩ := exists_equiv_nat_monotone ℓ hfin
  exact ⟨e, he, fun j => by simp only [HilbertBasis.reindexEquiv_apply]; exact hG (e j)⟩

/-! ### The Dirichlet counting bound -/

theorem hasSum_inner_apply_of_basis {G : H →L[ℝ] H} {κ : Type*} (b : HilbertBasis κ ℝ H)
    (g : κ → ℝ) (hG : ∀ j, G (b j) = g j • b j) (x : H) :
    HasSum (fun j => g j * ⟪b j, x⟫_ℝ ^ 2) ⟪x, G x⟫_ℝ := by
  have h1 : HasSum (fun j => ⟪b j, x⟫_ℝ • b j) x := by
    simpa [HilbertBasis.repr_apply_apply] using b.hasSum_repr x
  have h2 := (innerSL ℝ x).hasSum (G.hasSum h1)
  refine h2.congr_fun fun j => ?_
  simp only [innerSL_apply_apply, map_smul, hG, smul_eq_mul]
  rw [real_inner_comm x (b j)]; ring

/-- **Dirichlet counting bound.** If `G_D ≤ G` in the form sense, `G bⱼ = (s + ℓⱼ)⁻¹ bⱼ` for a
Hilbert basis `b` with finite sublevel sets of `ℓ`, and `c` is an orthonormal family with
`G_D cₖ = (s + mₖ)⁻¹ cₖ`, `mₖ ≥ 0`, then the sublevel sets of `m` are finite. -/
theorem finite_le_of_le_resolvent {G GD : H →L[ℝ] H} {κ : Type*} (b : HilbertBasis κ ℝ H)
    {ℓ : κ → ℝ} (hℓ0 : ∀ j, 0 ≤ ℓ j) {s : ℝ} (hs : 0 < s)
    (hG : ∀ j, G (b j) = (s + ℓ j)⁻¹ • b j) (hfin : ∀ C, {j | ℓ j ≤ C}.Finite)
    (hle : ∀ x, ⟪x, GD x⟫_ℝ ≤ ⟪x, G x⟫_ℝ)
    {K : Type*} (c : K → H) (hc : Orthonormal ℝ c) (m : K → ℝ) (hm0 : ∀ k, 0 ≤ m k)
    (hGD : ∀ k, GD (c k) = (s + m k)⁻¹ • c k) (C : ℝ) : {k | m k ≤ C}.Finite := by
  classical
  -- reduce to `C ≥ 0`
  suffices h : ∀ C, 0 ≤ C → {k | m k ≤ C}.Finite by
    by_cases hC : 0 ≤ C
    · exact h C hC
    · exact (h 0 le_rfl).subset fun k (hk : m k ≤ C) =>
        (le_trans hk (le_of_not_ge hC) : m k ≤ 0)
  intro C hC
  have hsC : 0 < s + C := by linarith
  -- the finitely many `j` with `ℓ j ≤ C`
  set F := (hfin C).toFinset
  have hF : ∀ j, j ∉ F → C < ℓ j := fun j hj => by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hj; exact hj
  set N := F.card
  by_contra hinf
  -- `N + 1` Dirichlet eigenvectors with `m ≤ C`
  let emb : Fin (N + 1) → K := fun i => ((Set.Infinite.natEmbedding _ hinf) i.val : K)
  have hemb_inj : Function.Injective emb := by
    intro i j h
    exact Fin.ext ((Set.Infinite.natEmbedding _ hinf).injective (Subtype.ext h))
  have hemb_le : ∀ i, m (emb i) ≤ C := fun i => ((Set.Infinite.natEmbedding _ hinf) i.val).2
  set g : Fin (N + 1) → H := fun i => c (emb i)
  have hg : Orthonormal ℝ g := hc.comp emb hemb_inj
  -- a nonzero combination orthogonal to `b j`, `j ∈ F`
  let L : (Fin (N + 1) → ℝ) →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun α j => ∑ k, α k * ⟪b j, g k⟫_ℝ
      map_add' := fun α β => by
        funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        funext j; simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker L ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [N])
  obtain ⟨α, hαL, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  set x : H := ∑ k, α k • g k
  have hbx : ∀ j ∈ F, ⟪b j, x⟫_ℝ = 0 := by
    intro j hj
    have := congrFun (LinearMap.mem_ker.1 hαL) ⟨j, hj⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    simp only [x, inner_sum, inner_smul_right]
    rw [← this]
  have hnorm : ‖x‖ ^ 2 = ∑ k, α k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x]
    rw [hg.inner_sum α α Finset.univ]
    simp [sq]
  have hx0 : x ≠ 0 := by
    intro hx
    have : ∑ k, α k ^ 2 = 0 := by rw [← hnorm, hx, norm_zero]; ring
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)] at this
    exact hα0 (funext fun k => pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (this k (by simp)))
  have hxpos : 0 < ‖x‖ ^ 2 := by positivity
  -- lower bound `⟪x, G_D x⟫ ≥ (s + C)⁻¹ ‖x‖²`
  have hGDx : GD x = ∑ k, (α k * (s + m (emb k))⁻¹) • g k := by
    simp only [x, map_sum, map_smul, g, hGD, smul_smul]
  have hlow : (s + C)⁻¹ * ‖x‖ ^ 2 ≤ ⟪x, GD x⟫_ℝ := by
    rw [hGDx, hnorm]
    simp only [x]
    rw [hg.inner_sum α _ Finset.univ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hmk := hm0 (emb k)
    have h1 : (s + C)⁻¹ ≤ (s + m (emb k))⁻¹ :=
      inv_anti₀ (by linarith) (by linarith [hemb_le k])
    simp only [starRingEnd_apply, star_trivial]
    nlinarith [sq_nonneg (α k)]
  -- strict upper bound `⟪x, G x⟫ < (s + C)⁻¹ ‖x‖²`
  have hsum := hasSum_inner_apply_of_basis b (fun j => (s + ℓ j)⁻¹) hG x
  have hpar := (SortedEigenbasis.hasSum_sq_inner b x).mul_left (s + C)⁻¹
  obtain ⟨j₀, hj₀⟩ : ∃ j, ⟪b j, x⟫_ℝ ≠ 0 := by
    by_contra h
    push_neg at h
    have := (SortedEigenbasis.hasSum_sq_inner b x)
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact hx0 (by
      have h0 := this.unique hasSum_zero
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0))
  have hj₀F : j₀ ∉ F := fun h => hj₀ (hbx j₀ h)
  have hup : ⟪x, G x⟫_ℝ < (s + C)⁻¹ * ‖x‖ ^ 2 := by
    refine hasSum_lt (i := j₀) (fun j => ?_) ?_ hsum hpar
    · by_cases hj : j ∈ F
      · simp [hbx j hj]
      · have := hF j hj
        have := hℓ0 j
        have h1 : (s + ℓ j)⁻¹ ≤ (s + C)⁻¹ := inv_anti₀ hsC (by linarith)
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    · have := hF j₀ hj₀F
      have h1 : (s + ℓ j₀)⁻¹ < (s + C)⁻¹ := inv_strictAnti₀ hsC (by linarith)
      exact mul_lt_mul_of_pos_right h1 (by positivity)
  linarith [hle x]

/-- **Sorted Dirichlet eigenbasis.** Given the sorted resolvent eigenbasis `(b, ℓ)` with finite
heat trace, `G_D ≤ G`, and any Hilbert eigenbasis `G_D cₖ = (s + mₖ)⁻¹ cₖ` (`mₖ ≥ 0`), there is a
sorted `ℕ`-indexed Dirichlet eigenbasis `(c', m')` with the same heat trace, `ℓⱼ ≤ m'ⱼ`, and
finite Dirichlet heat trace (`hθD`). -/
theorem exists_sorted_dirichlet_basis {G GD : H →L[ℝ] H} (b : HilbertBasis ℕ ℝ H) {ℓ : ℕ → ℝ}
    (hℓ : Monotone ℓ) (hℓ0 : ∀ j, 0 ≤ ℓ j) {s : ℝ} (hs : 0 < s)
    (hG : ∀ j, G (b j) = (s + ℓ j)⁻¹ • b j)
    (hθ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * ℓ j))
    (hle : ∀ x, ⟪x, GD x⟫_ℝ ≤ ⟪x, G x⟫_ℝ)
    {K : Type*} (c : HilbertBasis K ℝ H) (m : K → ℝ) (hm0 : ∀ k, 0 ≤ m k)
    (hGD : ∀ k, GD (c k) = (s + m k)⁻¹ • c k) :
    ∃ (c' : HilbertBasis ℕ ℝ H) (m' : ℕ → ℝ), Monotone m' ∧ (∀ j, 0 ≤ m' j) ∧
      (∀ j, GD (c' j) = (s + m' j)⁻¹ • c' j) ∧ (∀ j, ℓ j ≤ m' j) ∧
      (∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * m' j)) ∧
      (∀ t, spectralTrace m' t = spectralTrace m t) := by
  haveI := infinite_of_hilbertBasis b c
  have hfinℓ := finite_le_of_summable_exp one_pos (hθ 1 one_pos)
  have hfinm := finite_le_of_le_resolvent b hℓ0 hs hG hfinℓ hle c c.orthonormal m hm0 hGD
  obtain ⟨e, he, hGD'⟩ := exists_sorted_resolvent_basis c m hGD hfinm
  set c' := c.reindexEquiv e
  have hm0' : ∀ j, 0 ≤ (m ∘ e) j := fun j => hm0 (e j)
  have hlm : ∀ j, ℓ j ≤ (m ∘ e) j := by
    intro j
    have h := (resolventEigenbasis b ℓ hℓ hℓ0 hs hG).ev_le_of_inner_le
      (resolventEigenbasis c' (m ∘ e) he hm0' hs hGD') hle j
    change (s + (m ∘ e) j)⁻¹ ≤ (s + ℓ j)⁻¹ at h
    have := hℓ0 j; have := hm0' j
    have := (inv_le_inv₀ (by linarith) (by linarith)).1 h
    linarith
  refine ⟨c', m ∘ e, he, hm0', hGD', hlm, fun t ht => ?_, fun t => spectralTrace_comp_equiv m e t⟩
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_) (hθ t ht)
  exact Real.exp_le_exp.2 (by nlinarith [hlm j])

end ArithCoh.Jorgenson.Gluing.SpectralInputs
