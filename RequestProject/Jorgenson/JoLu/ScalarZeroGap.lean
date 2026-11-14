module

public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsGap
public import RequestProject.Archimedean.HeatSpectralGap

/-!
# R3e-C0, abstract part: the Poincaré gap on the complement of two zero modes

For a closed form `F` with Krein spectral inputs `S` (sorted eigenbasis `b` of `G(s)`,
eigenvalues `ℓ`), two zero-energy vectors `u₀, u₁` (`q(u₀, ·) = q(u₁, ·) = 0`) with
`ι u₀ ⊥ ι u₁`, both nonzero, and `ℓ₂ > 0`:

* `resolvent_ι_of_q_zero`: `G(s) (ι u) = s⁻¹ ι u` for a zero-energy `u`;
* `inner_basis_eq_zero_of_eigen`: an eigenvector of `G(s)` at `s⁻¹` is orthogonal to the
  `b j` with `ℓ j > 0`;
* `inner_basis_eq_zero_of_perp`: `ι u ⊥ ι u₀, ι u₁` forces `⟪b₀, ι u⟫ = ⟪b₁, ι u⟫ = 0`;
* **`gap_of_two_zeroModes`**: `ℓ₂ ‖ι u‖² ≤ q(u, u)` on the `ι`-orthogonal complement of
  `u₀, u₁`;
* **`ℓ_two_pos`**: `ℓ₂ > 0` when the closed-form heat trace is twice an AtlasPort-type heat trace
  with exactly one zero mode (the realified scalar Laplacian on a connected surface).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarZero

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Archimedean.HeatZetaBridge

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A zero-energy vector is an eigenvector of `G(s)` at `s⁻¹`. -/
theorem resolvent_ι_of_q_zero (F : ClosedForm V B H) {s : ℝ} (hs : 0 < s) {u : V}
    (hq : ∀ v, F.q u v = 0) :
    (F.toFormData s hs).resolvent (F.ι u) = s⁻¹ • F.ι u := by
  have h := (F.toFormData s hs).resolvent_spec (F.ι u) (u := s⁻¹ • u) (fun v => by
    change F.qt s (s⁻¹ • u) v = ⟪F.ι u, F.ι v⟫_ℝ
    rw [F.qt_apply, map_smul, ContinuousLinearMap.smul_apply, hq, smul_zero, zero_add,
      map_smul, inner_smul_left]
    simp only [RCLike.conj_to_real]
    field_simp)
  rw [h]
  exact map_smul F.ι s⁻¹ u

/-- An eigenvector of `G(s)` at `s⁻¹` is orthogonal to every `b j` with `ℓ j > 0`. -/
theorem inner_basis_eq_zero_of_eigen {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) {f : H}
    (hf : (F.toFormData s hs).resolvent f = s⁻¹ • f) {j : ℕ} (hj : 0 < S.ℓ j) :
    ⟪S.b j, f⟫_ℝ = 0 := by
  have h := (F.toFormData s hs).inner_resolvent_comm (S.b j) f
  rw [S.hG j, hf, inner_smul_left, inner_smul_right] at h
  simp only [RCLike.conj_to_real] at h
  have hne : (s + S.ℓ j)⁻¹ ≠ s⁻¹ := by
    intro he
    have := inv_injective he
    linarith
  have h2 : ((s + S.ℓ j)⁻¹ - s⁻¹) * ⟪S.b j, f⟫_ℝ = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hne
  · exact h3

/-- Expansion of `⟪w, f⟫` when `w` only has the components `b₀, b₁`. -/
theorem inner_eq_of_two {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) {w : H} (hw : ∀ j, 2 ≤ j → ⟪S.b j, w⟫_ℝ = 0) (f : H) :
    ⟪w, f⟫_ℝ = ⟪w, S.b 0⟫_ℝ * ⟪S.b 0, f⟫_ℝ + ⟪w, S.b 1⟫_ℝ * ⟪S.b 1, f⟫_ℝ := by
  have h := S.b.hasSum_inner_mul_inner w f
  have h2 : HasSum (fun i => ⟪w, S.b i⟫_ℝ * ⟪S.b i, f⟫_ℝ)
      (∑ i ∈ Finset.range 2, ⟪w, S.b i⟫_ℝ * ⟪S.b i, f⟫_ℝ) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have : 2 ≤ i := by simpa using hi
    rw [real_inner_comm, hw i this, zero_mul]
  rw [h.unique h2, Finset.sum_range_succ, Finset.sum_range_one]

/-- The `2 × 2` linear algebra: orthogonal nonzero rows force `c = 0`. -/
theorem two_by_two {a₀₀ a₀₁ a₁₀ a₁₁ c₀ c₁ : ℝ} (h₀ : a₀₀ * c₀ + a₀₁ * c₁ = 0)
    (h₁ : a₁₀ * c₀ + a₁₁ * c₁ = 0) (h01 : a₁₀ * a₀₀ + a₁₁ * a₀₁ = 0)
    (n₀ : 0 < a₀₀ * a₀₀ + a₀₁ * a₀₁) (n₁ : 0 < a₁₀ * a₁₀ + a₁₁ * a₁₁) :
    c₀ = 0 ∧ c₁ = 0 := by
  set d := a₀₀ * a₁₁ - a₀₁ * a₁₀
  have hd2 : d ^ 2 = (a₀₀ * a₀₀ + a₀₁ * a₀₁) * (a₁₀ * a₁₀ + a₁₁ * a₁₁) -
      (a₁₀ * a₀₀ + a₁₁ * a₀₁) ^ 2 := by simp only [d]; ring
  rw [h01] at hd2
  have hd : d ≠ 0 := by
    intro h
    rw [h] at hd2
    nlinarith [mul_pos n₀ n₁]
  have e₀ : d * c₀ = a₁₁ * (a₀₀ * c₀ + a₀₁ * c₁) - a₀₁ * (a₁₀ * c₀ + a₁₁ * c₁) := by
    simp only [d]; ring
  have e₁ : d * c₁ = a₀₀ * (a₁₀ * c₀ + a₁₁ * c₁) - a₁₀ * (a₀₀ * c₀ + a₀₁ * c₁) := by
    simp only [d]; ring
  rw [h₀, h₁] at e₀ e₁
  constructor
  · rcases mul_eq_zero.1 (by linarith : d * c₀ = 0) with h | h
    · exact absurd h hd
    · exact h
  · rcases mul_eq_zero.1 (by linarith : d * c₁ = 0) with h | h
    · exact absurd h hd
    · exact h

/-- `ι u ⊥ ι u₀, ι u₁` forces `⟪b₀, ι u⟫ = ⟪b₁, ι u⟫ = 0` (`ℓ₂ > 0`). -/
theorem inner_basis_eq_zero_of_perp {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) (h2 : 0 < S.ℓ 2) {u₀ u₁ : V}
    (hq₀ : ∀ v, F.q u₀ v = 0) (hq₁ : ∀ v, F.q u₁ v = 0) (h01 : ⟪F.ι u₁, F.ι u₀⟫_ℝ = 0)
    (hm₀ : F.ι u₀ ≠ 0) (hm₁ : F.ι u₁ ≠ 0) {f : H} (hf₀ : ⟪f, F.ι u₀⟫_ℝ = 0)
    (hf₁ : ⟪f, F.ι u₁⟫_ℝ = 0) :
    ⟪S.b 0, f⟫_ℝ = 0 ∧ ⟪S.b 1, f⟫_ℝ = 0 := by
  have hw : ∀ {u : V}, (∀ v, F.q u v = 0) → ∀ j, 2 ≤ j → ⟪S.b j, F.ι u⟫_ℝ = 0 :=
    fun hq j hj => inner_basis_eq_zero_of_eigen S (resolvent_ι_of_q_zero F hs hq)
      (lt_of_lt_of_le h2 (S.hℓ hj))
  have w₀ := hw hq₀
  have w₁ := hw hq₁
  have e₀ := inner_eq_of_two S w₀ f
  have e₁ := inner_eq_of_two S w₁ f
  have e01 := inner_eq_of_two S w₁ (F.ι u₀)
  have n₀ := inner_eq_of_two S w₀ (F.ι u₀)
  have n₁ := inner_eq_of_two S w₁ (F.ι u₁)
  rw [real_inner_comm f, hf₀] at e₀
  rw [real_inner_comm f, hf₁] at e₁
  rw [h01] at e01
  have c00 : ⟪F.ι u₀, S.b 0⟫_ℝ = ⟪S.b 0, F.ι u₀⟫_ℝ := real_inner_comm _ _
  have c01 : ⟪F.ι u₀, S.b 1⟫_ℝ = ⟪S.b 1, F.ι u₀⟫_ℝ := real_inner_comm _ _
  have c10 : ⟪F.ι u₁, S.b 0⟫_ℝ = ⟪S.b 0, F.ι u₁⟫_ℝ := real_inner_comm _ _
  have c11 : ⟪F.ι u₁, S.b 1⟫_ℝ = ⟪S.b 1, F.ι u₁⟫_ℝ := real_inner_comm _ _
  rw [c00, c01] at e₀ n₀
  rw [c10, c11] at e₁ e01 n₁
  have p₀ : 0 < ⟪F.ι u₀, F.ι u₀⟫_ℝ := real_inner_self_pos.2 hm₀
  have p₁ : 0 < ⟪F.ι u₁, F.ι u₁⟫_ℝ := real_inner_self_pos.2 hm₁
  rw [n₀] at p₀
  rw [n₁] at p₁
  exact two_by_two e₀.symm e₁.symm e01.symm p₀ p₁

/-- `⟪f, G(s) f⟫ ≤ (s + δ)⁻¹ ‖f‖²` when `f ⊥ b j` for all `ℓ j < δ`. -/
theorem inner_resolvent_le_of_perp (F : ClosedForm V B H) {s : ℝ} (hs : 0 < s) {κ : Type*}
    (b : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ j, (F.toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j) {f : H}
    (hf : ∀ j, ℓ j < δ → ⟪b j, f⟫_ℝ = 0) :
    ⟪f, (F.toFormData s hs).resolvent f⟫_ℝ ≤ (s + δ)⁻¹ * ‖f‖ ^ 2 := by
  set G := (F.toFormData s hs).resolvent
  have h1 : HasSum (fun i => ⟪f, G (b.repr f i • b i)⟫_ℝ) ⟪f, G f⟫_ℝ :=
    ((b.hasSum_repr f).mapL G).mapL (innerSL ℝ f)
  have h2 : HasSum (fun i => (s + δ)⁻¹ * (⟪f, b i⟫_ℝ * ⟪b i, f⟫_ℝ)) ((s + δ)⁻¹ * ⟪f, f⟫_ℝ) :=
    (b.hasSum_inner_mul_inner f f).mul_left _
  rw [real_inner_self_eq_norm_sq] at h2
  refine hasSum_le (fun i => ?_) h1 h2
  rw [map_smul, hG i, smul_smul, inner_smul_right, b.repr_apply_apply, real_inner_comm (b i) f]
  have hsd : 0 < s + δ := by linarith
  have hsq : 0 ≤ ⟪b i, f⟫_ℝ * ⟪b i, f⟫_ℝ := mul_self_nonneg _
  by_cases hi : ℓ i < δ
  · rw [hf i hi]; simp
  · have hle : (s + ℓ i)⁻¹ ≤ (s + δ)⁻¹ := inv_anti₀ hsd (by linarith)
    calc ⟪b i, f⟫_ℝ * (s + ℓ i)⁻¹ * ⟪b i, f⟫_ℝ = (s + ℓ i)⁻¹ * (⟪b i, f⟫_ℝ * ⟪b i, f⟫_ℝ) := by
          ring
      _ ≤ (s + δ)⁻¹ * (⟪b i, f⟫_ℝ * ⟪b i, f⟫_ℝ) := mul_le_mul_of_nonneg_right hle hsq

/-- **The gap on the complement of the low modes**: `δ ‖ι u‖² ≤ q(u, u)` when `ι u ⊥ b j` for
all `ℓ j < δ`. -/
theorem gap_of_perp (F : ClosedForm V B H) {s : ℝ} (hs : 0 < s) {κ : Type*}
    (b : HilbertBasis κ ℝ H) (ℓ : κ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ j, (F.toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j) {u : V}
    (hf : ∀ j, ℓ j < δ → ⟪b j, F.ι u⟫_ℝ = 0) :
    δ * ‖F.ι u‖ ^ 2 ≤ F.q u u := by
  set S := F.toFormData s hs
  set f := F.ι u
  set w := S.sol f
  have hGw : S.resolvent f = S.ι w := S.resolvent_spec f (S.a_sol f)
  have hι : S.ι = F.ι := rfl
  have hwu : S.a w u = ‖f‖ ^ 2 := by rw [S.a_sol, hι, real_inner_self_eq_norm_sq]
  have hww : S.a w w ≤ (s + δ)⁻¹ * ‖f‖ ^ 2 := by
    rw [S.a_sol, ← hGw]
    exact inner_resolvent_le_of_perp F hs b ℓ hδ hG hf
  have hsd : 0 < s + δ := by linarith
  set t := s + δ
  have hnn : 0 ≤ S.a (u - t • w) (u - t • w) := by
    show 0 ≤ F.qt s (u - t • w) (u - t • w)
    rw [F.qt_apply]
    have := F.nonneg (u - t • w)
    have : 0 ≤ s * ⟪F.ι (u - t • w), F.ι (u - t • w)⟫_ℝ :=
      mul_nonneg hs.le real_inner_self_nonneg
    linarith
  have hexp : S.a (u - t • w) (u - t • w) =
      S.a u u - 2 * t * S.a w u + t ^ 2 * S.a w w := by
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    rw [S.symm u w]; ring
  have hkey : t * ‖f‖ ^ 2 ≤ S.a u u := by
    have h3 : t ^ 2 * S.a w w ≤ t * ‖f‖ ^ 2 := by
      calc t ^ 2 * S.a w w ≤ t ^ 2 * (t⁻¹ * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hww (sq_nonneg _)
        _ = t * ‖f‖ ^ 2 := by field_simp
    nlinarith
  have hauu : S.a u u = F.q u u + s * ‖f‖ ^ 2 := by
    show F.qt s u u = _
    rw [F.qt_apply, real_inner_self_eq_norm_sq]
  rw [hauu] at hkey
  simp only [t] at hkey
  linarith

/-- **The Poincaré gap on the `ι`-orthogonal complement of two zero modes**:
`ℓ₂ ‖ι u‖² ≤ q(u, u)`. -/
theorem gap_of_two_zeroModes {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) (h2 : 0 < S.ℓ 2) {u₀ u₁ : V}
    (hq₀ : ∀ v, F.q u₀ v = 0) (hq₁ : ∀ v, F.q u₁ v = 0) (h01 : ⟪F.ι u₁, F.ι u₀⟫_ℝ = 0)
    (hm₀ : F.ι u₀ ≠ 0) (hm₁ : F.ι u₁ ≠ 0) (u : V) (hu₀ : ⟪F.ι u, F.ι u₀⟫_ℝ = 0)
    (hu₁ : ⟪F.ι u, F.ι u₁⟫_ℝ = 0) :
    S.ℓ 2 * ‖F.ι u‖ ^ 2 ≤ F.q u u := by
  obtain ⟨c₀, c₁⟩ := inner_basis_eq_zero_of_perp S h2 hq₀ hq₁ h01 hm₀ hm₁ hu₀ hu₁
  refine gap_of_perp F hs S.b S.ℓ h2.le S.hG fun j hj => ?_
  have hj2 : j < 2 := by
    by_contra h
    exact absurd (S.hℓ (not_lt.1 h)) (not_le.2 hj)
  interval_cases j
  · exact c₀
  · exact c₁

/-- **`ℓ₂ > 0`** when `θ_F = 2 θ_e` and `e` has exactly one zero mode. -/
theorem ℓ_two_pos {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) {ι : Type*} {e : ι → ℝ} (C : SpectralControl e)
    (hcard : (Nat.card (ZeroIndex e) : ℝ) = 1)
    (h : ∀ t, 0 < t → spectralTrace S.ℓ t = 2 * spectralTrace e t) :
    0 < S.ℓ 2 := by
  by_contra hneg
  have h2 : S.ℓ 2 = 0 := le_antisymm (not_lt.1 hneg) (S.hℓ0 2)
  have hz : ∀ j, j ≤ 2 → S.ℓ j = 0 := fun j hj =>
    le_antisymm (h2 ▸ S.hℓ hj) (S.hℓ0 j)
  obtain ⟨gap, hgap, hdec⟩ := C.exists_positive_heat_decay
  set C₀ := ∑' i : PositiveIndex e, Real.exp (-e i.val)
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => (Real.exp_pos _).le
  -- choose `t` with `exp(-(t-1) gap) C₀ < 1/2`
  set t := 1 + (2 * C₀ + 1) / gap
  have ht1 : 1 ≤ t := by
    have : 0 ≤ (2 * C₀ + 1) / gap := div_nonneg (by linarith) hgap.le
    linarith
  have ht : 0 < t := by linarith
  have hx : (t - 1) * gap = 2 * C₀ + 1 := by
    simp only [t]; field_simp; ring
  have hexp : Real.exp (-(t - 1) * gap) * C₀ < 1 / 2 := by
    have h1 := Real.add_one_le_exp ((t - 1) * gap)
    have hpos := Real.exp_pos ((t - 1) * gap)
    have e1 : Real.exp (-(t - 1) * gap) = (Real.exp ((t - 1) * gap))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [e1, hx] at *
    rw [inv_mul_eq_div, div_lt_iff₀ hpos]
    nlinarith
  have hpos := hdec t ht1
  have hsplit := C.trace_eq_zeroModes_add_positive ht
  rw [hcard] at hsplit
  have hθe : spectralTrace e t < 3 / 2 := by linarith
  have hθS : 3 ≤ spectralTrace S.ℓ t := by
    have hle := (S.hθ t ht).sum_le_tsum (Finset.range 3)
      (fun j _ => (Real.exp_pos (-t * S.ℓ j)).le)
    have hs3 : ∑ j ∈ Finset.range 3, Real.exp (-t * S.ℓ j) = 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      rw [hz 0 (by norm_num), hz 1 (by norm_num), hz 2 le_rfl]
      norm_num
    unfold spectralTrace
    linarith
  rw [h t ht] at hθS
  linarith

end ArithCoh.Jorgenson.JoLu.ScalarZero
