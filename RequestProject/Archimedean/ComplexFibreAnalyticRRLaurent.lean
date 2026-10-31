module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRLocal
public import RequestProject.Archimedean.ComplexFibreMittagLeffler

/-!
# Laurent tails in a chart

`complexFibreRRTail z₀ m c w = (Σ_{k < m} c_k (w - z₀)^k) / (w - z₀)^m`: the principal parts of
order `≤ m` at `z₀`, linear in `c : Fin m → ℂ`.

* `complexFibreRRTail_eq_zero_of_order_nonneg` (**uniqueness**): a tail with nonnegative order
  at `z₀` has all coefficients zero.
* `complexFibreRR_exists_principalPart` (**existence**): a function holomorphic on
  `Ω \ {z₀}` with order `≥ -m` at `z₀` is a tail plus a function holomorphic on `Ω`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- The Laurent tail with coefficients `c`. -/
def complexFibreRRTail (z₀ : ℂ) (m : ℕ) (c : Fin m → ℂ) (w : ℂ) : ℂ :=
  (∑ k : Fin m, c k * (w - z₀) ^ (k : ℕ)) * ((w - z₀) ^ m)⁻¹

theorem complexFibreRRTail_add (z₀ : ℂ) (m : ℕ) (c c' : Fin m → ℂ) (w : ℂ) :
    complexFibreRRTail z₀ m (c + c') w =
      complexFibreRRTail z₀ m c w + complexFibreRRTail z₀ m c' w := by
  simp only [complexFibreRRTail, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem complexFibreRRTail_smul (z₀ : ℂ) (m : ℕ) (a : ℂ) (c : Fin m → ℂ) (w : ℂ) :
    complexFibreRRTail z₀ m (a • c) w = a * complexFibreRRTail z₀ m c w := by
  simp only [complexFibreRRTail, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem complexFibreRRTail_polynomial_analytic (z₀ : ℂ) (m : ℕ) (c : Fin m → ℂ) (w : ℂ) :
    AnalyticAt ℂ (fun x => ∑ k : Fin m, c k * (x - z₀) ^ (k : ℕ)) w := by
  apply Finset.analyticAt_fun_sum
  intro k _
  fun_prop

theorem complexFibreRRTail_analyticAt (z₀ : ℂ) (m : ℕ) (c : Fin m → ℂ) {w : ℂ} (hw : w ≠ z₀) :
    AnalyticAt ℂ (complexFibreRRTail z₀ m c) w :=
  (complexFibreRRTail_polynomial_analytic z₀ m c w).mul
    (((analyticAt_id.sub analyticAt_const).pow m).inv (pow_ne_zero _ (sub_ne_zero.mpr hw)))

theorem complexFibreRRTail_meromorphicAt (z₀ : ℂ) (m : ℕ) (c : Fin m → ℂ) :
    MeromorphicAt (complexFibreRRTail z₀ m c) z₀ :=
  (complexFibreRRTail_polynomial_analytic z₀ m c z₀).meromorphicAt.mul
    (((analyticAt_id.sub analyticAt_const).pow m).meromorphicAt.inv)

theorem complexFibreRR_order_inv_sub_pow (z₀ : ℂ) (m : ℕ) :
    meromorphicOrderAt (fun w : ℂ => ((w - z₀) ^ m)⁻¹) z₀ = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (by fun_prop)]
  refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w => ?_⟩
  simp [zpow_neg, zpow_natCast]

/-- An analytic function times `(w - z₀)^{-m}` has order `≥ -m`. -/
theorem complexFibreRR_order_analytic_mul_inv_pow {P : ℂ → ℂ} {z₀ : ℂ} (hP : AnalyticAt ℂ P z₀)
    (m : ℕ) :
    ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w => P w * ((w - z₀) ^ m)⁻¹) z₀ := by
  have h := meromorphicOrderAt_mul hP.meromorphicAt
    (show MeromorphicAt (fun w : ℂ => ((w - z₀) ^ m)⁻¹) z₀ by fun_prop)
  change _ ≤ meromorphicOrderAt (P * fun w : ℂ => ((w - z₀) ^ m)⁻¹) z₀
  rw [h, complexFibreRR_order_inv_sub_pow]
  have h0 := hP.meromorphicOrderAt_nonneg
  calc ((-(m : ℤ) : ℤ) : WithTop ℤ) = 0 + ((-(m : ℤ) : ℤ) : WithTop ℤ) := (zero_add _).symm
    _ ≤ _ := add_le_add_left h0 _

theorem complexFibreRRTail_order (z₀ : ℂ) (m : ℕ) (c : Fin m → ℂ) :
    ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (complexFibreRRTail z₀ m c) z₀ :=
  complexFibreRR_order_analytic_mul_inv_pow (complexFibreRRTail_polynomial_analytic z₀ m c z₀) m

/-- **Uniqueness of principal parts.** -/
theorem complexFibreRRTail_eq_zero_of_order_nonneg (z₀ : ℂ) :
    ∀ (m : ℕ) (c : Fin m → ℂ), 0 ≤ meromorphicOrderAt (complexFibreRRTail z₀ m c) z₀ → c = 0 := by
  intro m
  induction m with
  | zero => intro c _; exact Subsingleton.elim _ _
  | succ m ih =>
    intro c hc
    let c' : Fin m → ℂ := fun k => c k.succ
    have hsplit : complexFibreRRTail z₀ (m + 1) c =ᶠ[𝓝[≠] z₀]
        fun w => c 0 * ((w - z₀) ^ (m + 1))⁻¹ + complexFibreRRTail z₀ m c' w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hd : w - z₀ ≠ 0 := sub_ne_zero.mpr hw
      simp only [complexFibreRRTail, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, c']
      have : ∀ k : Fin m, c k.succ * (w - z₀) ^ ((k : ℕ) + 1) =
          (w - z₀) * (c k.succ * (w - z₀) ^ (k : ℕ)) := fun k => by ring
      simp only [this, ← Finset.mul_sum]
      field_simp
      ring
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hlow : meromorphicOrderAt (fun w : ℂ => c 0 * ((w - z₀) ^ (m + 1))⁻¹) z₀ =
          ((-((m : ℤ) + 1) : ℤ) : WithTop ℤ) := by
        rw [show (fun w : ℂ => c 0 * ((w - z₀) ^ (m + 1))⁻¹) =
          (fun _ : ℂ => c 0) • (fun w : ℂ => ((w - z₀) ^ (m + 1))⁻¹) from rfl,
          meromorphicOrderAt_smul_of_ne_zero analyticAt_const h0, complexFibreRR_order_inv_sub_pow]
        push_cast
        ring_nf
      have hhigh := complexFibreRRTail_order z₀ m c'
      have hlt : meromorphicOrderAt (fun w : ℂ => c 0 * ((w - z₀) ^ (m + 1))⁻¹) z₀ <
          meromorphicOrderAt (complexFibreRRTail z₀ m c') z₀ := by
        rw [hlow]
        refine lt_of_lt_of_le ?_ hhigh
        exact_mod_cast (by omega : -((m : ℤ) + 1) < -(m : ℤ))
      have hsum := meromorphicOrderAt_add_eq_left_of_lt
        (complexFibreRRTail_meromorphicAt z₀ m c') hlt
      rw [meromorphicOrderAt_congr hsplit] at hc
      change 0 ≤ meromorphicOrderAt ((fun w : ℂ => c 0 * ((w - z₀) ^ (m + 1))⁻¹) +
        complexFibreRRTail z₀ m c') z₀ at hc
      rw [hsum, hlow] at hc
      have : (0 : ℤ) ≤ -((m : ℤ) + 1) := by exact_mod_cast hc
      omega
    have hc' : c' = 0 := by
      apply ih
      have hcongr : complexFibreRRTail z₀ (m + 1) c =ᶠ[𝓝[≠] z₀] complexFibreRRTail z₀ m c' := by
        filter_upwards [hsplit] with w hw
        rw [hw, hc0, zero_mul, zero_add]
      rwa [← meromorphicOrderAt_congr hcongr]
    funext k
    refine Fin.cases hc0 (fun k => ?_) k
    exact congrFun hc' k

/-- Taylor expansion with holomorphic remainder. -/
theorem complexFibreRR_taylor {U : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ (m : ℕ) {g : ℂ → ℂ}, AnalyticOnNhd ℂ g U → ∃ a : Fin m → ℂ, ∃ R : ℂ → ℂ,
      AnalyticOnNhd ℂ R U ∧ ∀ w, g w = (∑ k : Fin m, a k * (w - z₀) ^ (k : ℕ)) +
        (w - z₀) ^ m * R w := by
  intro m
  induction m with
  | zero =>
    intro g hg
    exact ⟨Fin.elim0, g, hg, fun w => by simp⟩
  | succ m ih =>
    intro g hg
    obtain ⟨a, R, hR, hgR⟩ := ih hg
    refine ⟨Fin.snoc a (R z₀), dslope R z₀, complexFibreML_analyticOnNhd_dslope hR hz₀,
      fun w => ?_⟩
    rw [hgR w, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    have hd := sub_smul_dslope R z₀ w
    rw [smul_eq_mul] at hd
    have : R w = R z₀ + (w - z₀) * dslope R z₀ w := by rw [hd]; ring
    rw [this]
    ring

/-- **Existence of principal parts.** -/
theorem complexFibreRR_exists_principalPart {Ω : Set ℂ} (hΩ : IsOpen Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    {F : ℂ → ℂ} (hF : ∀ w ∈ Ω, w ≠ z₀ → AnalyticAt ℂ F w) (hFm : MeromorphicAt F z₀) (m : ℕ)
    (ho : ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F z₀) :
    ∃ c : Fin m → ℂ, ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G Ω ∧
      ∀ w ∈ Ω, w ≠ z₀ → F w = complexFibreRRTail z₀ m c w + G w := by
  have hpm : MeromorphicAt (fun w : ℂ => (w - z₀) ^ m) z₀ := by fun_prop
  have ho' : 0 ≤ meromorphicOrderAt (fun w => (w - z₀) ^ m * F w) z₀ := by
    change 0 ≤ meromorphicOrderAt ((fun w : ℂ => (w - z₀) ^ m) * F) z₀
    rw [meromorphicOrderAt_mul hpm hFm, complexFibreRR_order_sub_pow]
    calc (0 : WithTop ℤ) = ((m : ℤ) : WithTop ℤ) + ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]; simp
      _ ≤ _ := add_le_add_right ho _
  obtain ⟨Gm, hGm, hGmF⟩ := complexFibreRR_removable hΩ hz₀
    (fun w hw hwz => (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - z₀) ^ m) w).mul
      (hF w hw hwz)) (hpm.mul hFm) ho'
  obtain ⟨a, R, hR, hGR⟩ := complexFibreRR_taylor hz₀ m hGm
  refine ⟨a, R, hR, fun w hw hwz => ?_⟩
  have hd : (w - z₀) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hwz)
  have h1 := hGmF w hw hwz
  rw [hGR w] at h1
  simp only [Pi.mul_apply] at h1
  rw [complexFibreRRTail]
  field_simp
  linear_combination -h1

end ArithCoh.Archimedean
