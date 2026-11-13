import Mathlib
import RequestProject.Faltings.RRVariation

/-! # Linear algebra for the signature count of Faltings' Theorem 4(d)

Generic (no geometry): an additive group `Dv` with a symmetric biadditive real pairing.
* `FaltingsHodgeNegDef I e`: the Gram form of a finite family `e` is negative definite on ℝ^ι.
* `faltingsHodge_no_negDef_of_numSpan` (the upper bound): if every element is numerically a
  real combination of a family `b : β → Dv`, and some element has positive square, then no
  family of size `card β` is negative definite.
* `faltingsHodge_negDef_sum` (orthogonal sums) and `faltingsHodge_negDef_extend` (Schur
  complement: adding u + φ(t) to a negative definite family, φ isotropic, orthogonal to the
  family and (u, φ(t)) = tκ with κ > 0, stays negative definite for t ≪ 0).
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace ArithCoh.Faltings.HodgeIndex

variable {Dv : Type*} [AddCommGroup Dv] (I : ArithCoh.Faltings.AdditiveIntersection Dv)

/-- The Gram form of `e` is negative definite on ℝ^ι. -/
def FaltingsHodgeNegDef {ι : Type*} [Fintype ι] (e : ι → Dv) : Prop :=
  ∀ t : ι → ℝ, t ≠ 0 → ∑ i, ∑ j, t i * t j * I.pair (e i) (e j) < 0

/-- Elements numerically equal to a real combination of `b`. -/
def faltingsHodgeNumSpan {β : Type*} [Fintype β] (b : β → Dv) : AddSubgroup Dv where
  carrier := {x | ∃ t : β → ℝ, ∀ y, I.pair x y = ∑ k, t k * I.pair (b k) y}
  zero_mem' := ⟨0, fun y => by simp [I.zero_left]⟩
  add_mem' := by
    rintro x x' ⟨t, ht⟩ ⟨t', ht'⟩
    refine ⟨t + t', fun y => ?_⟩
    rw [I.add_left, ht, ht', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.add_apply]; ring
  neg_mem' := by
    rintro x ⟨t, ht⟩
    refine ⟨-t, fun y => ?_⟩
    rw [I.neg_left, ht, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.neg_apply]; ring

variable {I}

theorem faltingsHodgeNumSpan_base {β : Type*} [Fintype β] (b : β → Dv) (k : β) :
    b k ∈ faltingsHodgeNumSpan I b := by
  refine ⟨Pi.single k 1, fun y => ?_⟩
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
  simp

/-- Numerical combinations of elements of the span lie in the span. -/
theorem faltingsHodgeNumSpan_of_num {β γ : Type*} [Fintype β] [Fintype γ] (b : β → Dv)
    (w : γ → Dv) (hw : ∀ j, w j ∈ faltingsHodgeNumSpan I b) (c : γ → ℝ) (x : Dv)
    (hx : ∀ y, I.pair x y = ∑ j, c j * I.pair (w j) y) : x ∈ faltingsHodgeNumSpan I b := by
  choose t ht using hw
  refine ⟨fun k => ∑ j, c j * t j k, fun y => ?_⟩
  rw [hx]
  simp_rw [ht, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- Divisibility: n • x in the span, n ≠ 0, implies x in the span. -/
theorem faltingsHodgeNumSpan_of_zsmul {β : Type*} [Fintype β] (b : β → Dv) (x : Dv) (n : ℤ)
    (hn : n ≠ 0) (h : n • x ∈ faltingsHodgeNumSpan I b) : x ∈ faltingsHodgeNumSpan I b := by
  refine faltingsHodgeNumSpan_of_num b (fun _ : Unit => n • x) (fun _ => h)
    (fun _ => (n : ℝ)⁻¹) x fun y => ?_
  have hz : I.pair (n • x) y = n * I.pair x y := by
    let L : Dv →+ ℝ := AddMonoidHom.mk' (fun a => I.pair a y) (fun a a' => I.add_left a a' y)
    change L (n • x) = _
    rw [map_zsmul, zsmul_eq_mul]
    rfl
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Finset.univ_unique, Finset.sum_singleton, hz]
  field_simp

/-- **The upper bound.** If `b` numerically spans and some element has positive square, no
family indexed by `β` is negative definite. -/
theorem faltingsHodge_no_negDef_of_numSpan {β : Type*} [Fintype β] (b : β → Dv)
    (hspan : ∀ x, x ∈ faltingsHodgeNumSpan I b) (h : Dv) (hh : 0 < I.pair h h)
    (e : β → Dv) : ¬ FaltingsHodgeNegDef I e := by
  intro hneg
  choose t ht using hspan
  -- (x, y) = Σ_k Σ_l t x k * t y l * (b l, b k)
  have hbil : ∀ x y, I.pair x y = ∑ k, ∑ l, t x k * t y l * I.pair (b l) (b k) := by
    intro x y
    rw [ht x y]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [I.symm, ht y (b k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set T : β → β → ℝ := fun i => t (e i)
  have hQ : ∀ s : β → ℝ, ∑ i, ∑ j, s i * s j * I.pair (e i) (e j) =
      ∑ k, ∑ l, (∑ i, s i * T i k) * (∑ j, s j * T j l) * I.pair (b l) (b k) := by
    intro s
    have h1 : ∑ i, ∑ j, s i * s j * I.pair (e i) (e j) =
        ∑ i, ∑ j, ∑ k, ∑ l, s i * s j * (T i k * T j l * I.pair (b l) (b k)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hbil (e i) (e j), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    have h2 : ∑ k, ∑ l, (∑ i, s i * T i k) * (∑ j, s j * T j l) * I.pair (b l) (b k) =
        ∑ k, ∑ l, ∑ i, ∑ j, s i * s j * (T i k * T j l * I.pair (b l) (b k)) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2]
    calc ∑ i, ∑ j, ∑ k, ∑ l, s i * s j * (T i k * T j l * I.pair (b l) (b k))
        = ∑ i, ∑ k, ∑ j, ∑ l, s i * s j * (T i k * T j l * I.pair (b l) (b k)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, s i * s j * (T i k * T j l * I.pair (b l) (b k)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, s i * s j * (T i k * T j l * I.pair (b l) (b k)) :=
          Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, s i * s j * (T i k * T j l * I.pair (b l) (b k)) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hli : LinearIndependent ℝ T := by
    rw [Fintype.linearIndependent_iff]
    intro s hs
    by_contra hne
    have hne' : s ≠ 0 := fun h0 => hne fun i => by rw [h0]; rfl
    have hlt := hneg s hne'
    rw [hQ] at hlt
    have h0 : ∀ k, ∑ i, s i * T i k = 0 := fun k => by
      have := congrFun hs k
      simpa [Finset.sum_apply] using this
    simp [h0] at hlt
  rcases isEmpty_or_nonempty β with hβ | hβ
  · rw [hbil h h] at hh
    simp at hh
  have hcard : Fintype.card β = Module.finrank ℝ (β → ℝ) := by simp
  have htop : Submodule.span ℝ (Set.range T) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hmem : t h ∈ Submodule.span ℝ (Set.range T) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hc' : ∀ k, ∑ i, c i * T i k = t h k := fun k => by
    have := congrFun hc k
    simpa [Finset.sum_apply] using this
  have hcne : c ≠ 0 := by
    rintro rfl
    have : ∀ k, t h k = 0 := fun k => by rw [← hc' k]; simp
    rw [ht h h] at hh
    simp [this] at hh
  have hlt := hneg c hcne
  rw [hQ] at hlt
  simp_rw [hc'] at hlt
  rw [hbil h h] at hh
  have : ∑ k, ∑ l, t h k * t h l * I.pair (b l) (b k) < 0 := hlt
  linarith

/-- Reindexing preserves negative definiteness. -/
theorem faltingsHodge_negDef_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : κ ≃ ι)
    (e : ι → Dv) (h : FaltingsHodgeNegDef I e) : FaltingsHodgeNegDef I (e ∘ σ) := by
  intro t ht
  have ht' : t ∘ σ.symm ≠ 0 := by
    intro h0
    apply ht
    funext k
    have := congrFun h0 (σ k)
    simpa using this
  have := h (t ∘ σ.symm) ht'
  rw [← σ.sum_comp] at this
  simp_rw [← σ.sum_comp (fun j => (t ∘ σ.symm) (σ _) * _ * _)] at this
  simpa using this

/-- An orthogonal sum of negative definite families is negative definite. -/
theorem faltingsHodge_negDef_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι → Dv)
    (f : κ → Dv) (he : FaltingsHodgeNegDef I e) (hf : FaltingsHodgeNegDef I f)
    (horth : ∀ i k, I.pair (e i) (f k) = 0) : FaltingsHodgeNegDef I (Sum.elim e f) := by
  intro t ht
  have horth' : ∀ k i, I.pair (f k) (e i) = 0 := fun k i => by rw [I.symm]; exact horth i k
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, horth, horth', mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  by_cases h1 : (fun i => t (Sum.inl i)) = 0
  · have h2 : (fun k => t (Sum.inr k)) ≠ 0 := by
      intro h2
      apply ht
      funext x
      cases x with
      | inl i => exact congrFun h1 i
      | inr k => exact congrFun h2 k
    have hz : ∀ i, t (Sum.inl i) = 0 := fun i => congrFun h1 i
    simp only [hz, zero_mul, Finset.sum_const_zero, zero_add]
    exact hf _ h2
  · have hle : ∑ i, ∑ j, t (Sum.inr i) * t (Sum.inr j) * I.pair (f i) (f j) ≤ 0 := by
      by_cases h2 : (fun k => t (Sum.inr k)) = 0
      · have hz : ∀ k, t (Sum.inr k) = 0 := fun k => congrFun h2 k
        simp [hz]
      · exact (hf _ h2).le
    have := he _ h1
    linarith

/-- **Schur step.** Given a negative definite family `c`, an element `u` and an additive
isotropic `φ : ℝ → Dv` orthogonal to `c` with (u, φ t) = tκ, κ > 0, the family `c, u + φ t` is
negative definite for some `t`. -/
theorem faltingsHodge_negDef_extend {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Dv)
    (hc : FaltingsHodgeNegDef I c) (u : Dv) (φ : ℝ → Dv) (κ : ℝ) (hκ : 0 < κ)
    (hφc : ∀ t i, I.pair (c i) (φ t) = 0) (hφu : ∀ t, I.pair u (φ t) = t * κ)
    (hφφ : ∀ s t, I.pair (φ s) (φ t) = 0) :
    ∃ t : ℝ, FaltingsHodgeNegDef I (Sum.elim c (fun _ : Unit => u + φ t)) := by
  let G : Matrix ι ι ℝ := fun i j => I.pair (c i) (c j)
  let a : ι → ℝ := fun i => I.pair (c i) u
  have hinj : Function.Injective (Matrix.toLin' G) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    by_contra hne
    have hlt := hc s hne
    have h0 : ∀ i, ∑ j, G i j * s j = 0 := fun i => by
      have := congrFun hs i
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this
    have : ∑ i, ∑ j, s i * s j * I.pair (c i) (c j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ∑ j, s i * s j * I.pair (c i) (c j) = s i * ∑ j, G i j * s j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [G]; ring
      rw [this, h0, mul_zero]
    linarith
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) a
  have hz' : ∀ i, ∑ j, G i j * z j = a i := fun i => by
    have := congrFun hz i
    simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this
  set M0 := ∑ i, ∑ j, z i * z j * G i j
  refine ⟨(M0 - I.pair u u - 1) / (2 * κ), ?_⟩
  set t0 := (M0 - I.pair u u - 1) / (2 * κ)
  have huu : I.pair (u + φ t0) (u + φ t0) = M0 - 1 := by
    rw [I.add_left, I.add_right, I.add_right, hφu, I.symm (φ t0) u, hφu, hφφ]
    have : t0 * κ = (M0 - I.pair u u - 1) / 2 := by
      simp only [t0]; field_simp
    linarith
  have hcu : ∀ i, I.pair (c i) (u + φ t0) = a i := fun i => by
    rw [I.add_right, hφc, add_zero]
  intro s hs
  set lam := s (Sum.inr ())
  set w : ι → ℝ := fun i => s (Sum.inl i) + lam * z i
  have hsym : ∀ i j, G i j = G j i := fun i j => I.symm _ _
  have hexpand : ∑ i, ∑ j, w i * w j * G i j =
      ∑ i, ∑ j, s (Sum.inl i) * s (Sum.inl j) * G i j +
        2 * lam * ∑ i, s (Sum.inl i) * a i + lam ^ 2 * M0 := by
    have hcross : ∑ i, ∑ j, z i * s (Sum.inl j) * G i j =
        ∑ i, ∑ j, s (Sum.inl i) * z j * G i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym]; ring
    have ha : ∑ i, s (Sum.inl i) * a i = ∑ i, ∑ j, s (Sum.inl i) * z j * G i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hz' i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [ha]
    have : ∀ i j, w i * w j * G i j = s (Sum.inl i) * s (Sum.inl j) * G i j +
        lam * (s (Sum.inl i) * z j * G i j) + lam * (z i * s (Sum.inl j) * G i j) +
        lam ^ 2 * (z i * z j * G i j) := fun i j => by simp only [w]; ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
    ring
  have hQ : ∑ x, ∑ y, s x * s y * I.pair (Sum.elim c (fun _ : Unit => u + φ t0) x)
      (Sum.elim c (fun _ : Unit => u + φ t0) y) =
      ∑ i, ∑ j, w i * w j * G i j - lam ^ 2 := by
    rw [hexpand]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, hcu, huu]
    have hsymu : ∀ i, I.pair (u + φ t0) (c i) = a i := fun i => by rw [I.symm, hcu]
    simp only [hsymu]
    have hd : s (Sum.inr default) = lam := rfl
    simp only [hd, Finset.sum_add_distrib]
    have e1 : ∑ i, s (Sum.inl i) * lam * a i = lam * ∑ i, s (Sum.inl i) * a i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ j, lam * s (Sum.inl j) * a j = lam * ∑ i, s (Sum.inl i) * a i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    simp only [G]
    ring
  rw [hQ]
  have hwle : ∑ i, ∑ j, w i * w j * G i j ≤ 0 := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hc w hw).le
  by_cases hl : lam = 0
  · have hs' : (fun i => s (Sum.inl i)) ≠ 0 := by
      intro h0
      apply hs
      funext x
      cases x with
      | inl i => exact congrFun h0 i
      | inr u => cases u; exact hl
    have hw : w = fun i => s (Sum.inl i) := by funext i; simp [w, hl]
    have := hc _ hs'
    rw [hw, hl]
    simp only [G] at this ⊢
    linarith
  · have : 0 < lam ^ 2 := by positivity
    linarith

/-- Restriction to a subtype: a semidefinite form whose radical is ℝ·a is negative definite on
any coordinate subspace that meets the radical only in 0. -/
theorem faltingsHodge_negDef_subtype {ι : Type*} [Fintype ι] (e : ι → Dv) (p : ι → Prop)
    [DecidablePred p] (a : ι → ℝ)
    (hsemi : ∀ u : ι → ℝ, ∑ i, ∑ j, u i * u j * I.pair (e i) (e j) ≤ 0)
    (hrad : ∀ u : ι → ℝ, ∑ i, ∑ j, u i * u j * I.pair (e i) (e j) = 0 →
      ∃ c : ℝ, ∀ i, u i = c * a i)
    (h0 : ∀ u : ι → ℝ, (∀ i, ¬ p i → u i = 0) → (∃ c : ℝ, ∀ i, u i = c * a i) → u = 0) :
    FaltingsHodgeNegDef I (fun i : {i // p i} => e i.1) := by
  intro t ht
  set u : ι → ℝ := fun i => if h : p i then t ⟨i, h⟩ else 0 with hu
  have hu0 : ∀ i, ¬ p i → u i = 0 := fun i hi => by simp [hu, hi]
  have hsub : ∀ f : ι → ℝ, (∀ i, ¬ p i → f i = 0) → ∑ i : {i // p i}, f i.1 = ∑ i, f i := by
    intro f hf
    rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) f, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs with h; rfl; exact (hf i h).symm
  have hut : ∀ i : {i // p i}, t i = u i.1 := fun i => by simp [hu, i.2]
  have hQ : ∑ i : {i // p i}, ∑ j : {i // p i}, t i * t j * I.pair (e i.1) (e j.1) =
      ∑ i, ∑ j, u i * u j * I.pair (e i) (e j) := by
    simp_rw [hut]
    rw [hsub (fun i => ∑ j : {i // p i}, u i * u j.1 * I.pair (e i) (e j.1))
      (fun i hi => by simp [hu0 i hi])]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hsub (fun j => u i * u j * I.pair (e i) (e j)) (fun j hj => by simp [hu0 j hj])
  rw [hQ]
  refine lt_of_le_of_ne (hsemi u) fun hzero => ht ?_
  have := h0 u hu0 (hrad u hzero)
  funext i
  rw [hut i, this]
  rfl

/-- A family indexed by a sigma type, negative definite on each block and with orthogonal
blocks, is negative definite. -/
theorem faltingsHodge_negDef_sigma {α : Type*} [Fintype α] [DecidableEq α] {κ : α → Type*}
    [∀ a, Fintype (κ a)] (e : ∀ a, κ a → Dv) (he : ∀ a, FaltingsHodgeNegDef I (e a))
    (horth : ∀ a b, a ≠ b → ∀ i j, I.pair (e a i) (e b j) = 0) :
    FaltingsHodgeNegDef I (fun x : Σ a, κ a => e x.1 x.2) := by
  intro t ht
  have hQ : ∑ x : Σ a, κ a, ∑ y : Σ a, κ a, t x * t y * I.pair (e x.1 x.2) (e y.1 y.2) =
      ∑ a, ∑ i, ∑ j, t ⟨a, i⟩ * t ⟨a, j⟩ * I.pair (e a i) (e a j) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single a]
    · intro b _ hb
      exact Finset.sum_eq_zero fun j _ => by rw [horth a b (Ne.symm hb), mul_zero]
    · simp
  rw [hQ]
  obtain ⟨⟨a0, i0⟩, hi0⟩ : ∃ x, t x ≠ 0 := by
    by_contra h
    push_neg at h
    exact ht (funext h)
  have hblock : ∀ a, ∑ i, ∑ j, t ⟨a, i⟩ * t ⟨a, j⟩ * I.pair (e a i) (e a j) ≤ 0 := by
    intro a
    by_cases h : (fun i => t ⟨a, i⟩) = 0
    · have hz : ∀ i, t ⟨a, i⟩ = 0 := fun i => congrFun h i
      simp [hz]
    · exact (he a _ h).le
  have hlt : ∑ i, ∑ j, t ⟨a0, i⟩ * t ⟨a0, j⟩ * I.pair (e a0 i) (e a0 j) < 0 :=
    he a0 _ fun h => hi0 (congrFun h i0)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  have := Finset.sum_nonpos fun a (_ : a ∈ Finset.univ.erase a0) => hblock a
  linarith

end ArithCoh.Faltings.HodgeIndex
