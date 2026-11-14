module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The Weierstrass ζ-function of a period lattice

For a `PeriodPair` `L` with lattice `Λ`, `zeta L z = ∑_{l ∈ Λ} (1/(z-l) + 1/l + z/l²)` (the
`l = 0` summand is `1/z` by Lean's conventions). We prove:

* locally uniform convergence of the series (and of the series with one term omitted);
* `zetaExcept L 0` (the series without the `l = 0` term) is holomorphic on `(Λ \ {0})ᶜ`, and
  `zeta L z = 1/z + zetaExcept L 0 z`;
* `deriv (zeta L) = -℘` off the lattice;
* quasi-periodicity: for every `l ∈ Λ` there is a constant `η` with `ζ(z+l) = ζ(z) + η` off `Λ`.

Everything is proved from Mathlib's `PeriodPair` API; no new axiom.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Jorgenson.Degeneration.FayBaseTate

open PeriodPair

variable (L : PeriodPair)

/-- The summand of the Weierstrass ζ series. -/
def zetaTerm (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2

/-- The ζ series with the `l₀`-summand omitted. -/
def zetaExcept (l₀ z : ℂ) : ℂ := ∑' l : L.lattice, if l.1 = l₀ then 0 else zetaTerm l z

/-- The Weierstrass ζ function. -/
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaTerm l z

theorem zetaTerm_eq {l s : ℂ} (hl : l ≠ 0) (hs : s ≠ l) :
    zetaTerm l s = s ^ 2 / (l ^ 2 * (s - l)) := by
  have h1 : s - l ≠ 0 := sub_ne_zero.mpr hs
  unfold zetaTerm
  field_simp
  ring

theorem zetaTerm_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖zetaTerm l s‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hsl : s ≠ l := by rintro rfl; linarith
  have hd : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l s
    linarith
  rw [zetaTerm_eq hl hsl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have hpos : 0 < ‖l‖ ^ 2 * ‖s - l‖ := by
    have : 0 < ‖s - l‖ := by linarith [div_pos hl0 (by norm_num : (0 : ℝ) < 2)]
    positivity
  rw [div_le_iff₀ hpos]
  have h3 : (‖l‖ ^ (3 : ℝ))⁻¹ * (‖l‖ ^ 2 * ‖s - l‖) ≥ (‖l‖ ^ (3 : ℝ))⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by
    gcongr
  have h4 : (‖l‖ ^ (3 : ℝ))⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) = 1 / 2 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hs2 : ‖s‖ ^ 2 ≤ r ^ 2 := by
    have := norm_nonneg s
    nlinarith
  nlinarith [h3, h4]

theorem hasSumLocallyUniformly_zetaExcept (l₀ : ℂ) :
    HasSumLocallyUniformly
      (fun (l : L.lattice) (z : ℂ) ↦ if l.1 = l₀ then 0 else zetaTerm l z) (zetaExcept L l₀) := by
  refine L.hasSumLocallyUniformly_aux (u := fun r l => 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  split_ifs
  · simp only [norm_zero]; positivity
  · exact zetaTerm_bound r hr s hs l h

theorem hasSum_zetaExcept (l₀ z : ℂ) :
    HasSum (fun l : L.lattice ↦ if l.1 = l₀ then 0 else zetaTerm l z) (zetaExcept L l₀ z) :=
  (hasSumLocallyUniformly_zetaExcept L l₀).hasSum

theorem zetaTerm_differentiableOn (l : ℂ) (s : Set ℂ) (hs : ∀ x ∈ s, x ≠ l) :
    DifferentiableOn ℂ (zetaTerm l) s := by
  unfold zetaTerm
  refine ((DifferentiableOn.div (by fun_prop) (by fun_prop) ?_).add (by fun_prop)).add
    (by fun_prop)
  intro x hx
  exact sub_ne_zero.mpr (hs x hx)

theorem differentiableOn_zetaExcept (l₀ : ℂ) :
    DifferentiableOn ℂ (zetaExcept L l₀) (L.lattice \ {l₀})ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L l₀).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_diff
  split_ifs with h
  · simp
  · apply zetaTerm_differentiableOn
    intro x hx hxi
    apply hx
    subst hxi
    exact ⟨i.2, h⟩

theorem zetaExcept_of_notMem (l₀ : ℂ) (hl : l₀ ∉ L.lattice) : zetaExcept L l₀ = zeta L := by
  funext z
  unfold zetaExcept zeta
  congr 1
  funext l
  have : l.1 ≠ l₀ := by rintro rfl; exact hl l.2
  simp [this]

theorem hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaTerm l z) (zeta L) := by
  convert hasSumLocallyUniformly_zetaExcept L (L.ω₁ / 2) using 3 with l
  · rw [if_neg]; exact fun e ↦ L.ω₁_div_two_notMem_lattice (e ▸ l.2)
  · rw [zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice]

theorem differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  rw [← zetaExcept_of_notMem L _ L.ω₁_div_two_notMem_lattice]
  convert differentiableOn_zetaExcept L (L.ω₁ / 2)
  simp [L.ω₁_div_two_notMem_lattice]

/-- `ζ(z) = 1/z + ζ_{≠0}(z)`. -/
theorem zeta_eq_inv_add (z : ℂ) : zeta L z = 1 / z + zetaExcept L 0 z := by
  have hs : Summable (fun l : L.lattice ↦ if l.1 = 0 then 0 else zetaTerm l z) :=
    ⟨_, hasSum_zetaExcept L 0 z⟩
  have hf : Summable (fun l : L.lattice ↦ if l.1 = 0 then zetaTerm l z else 0) :=
    summable_of_finite_support ((Set.finite_singleton (0 : L.lattice)).subset (by
      intro l hl
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hl
      obtain ⟨h, -⟩ := hl
      simp only [Set.mem_singleton_iff]
      exact Subtype.ext h))
  have hsplit : zeta L z = (∑' l : L.lattice, if l.1 = 0 then zetaTerm l z else 0) +
      zetaExcept L 0 z := by
    unfold zeta zetaExcept
    rw [← hf.tsum_add hs]
    congr 1
    funext l
    split_ifs <;> simp
  rw [hsplit]
  congr 1
  rw [tsum_eq_single (0 : L.lattice)]
  · simp [zetaTerm]
  · intro l hl
    have : l.1 ≠ 0 := fun h => hl (Subtype.ext h)
    simp [this]

theorem deriv_zetaTerm {l x : ℂ} (hx : x ≠ l) :
    deriv (zetaTerm l) x = -(1 / (x - l) ^ 2 - 1 / l ^ 2) := by
  have hxl : x - l ≠ 0 := sub_ne_zero.mpr hx
  have h1 : HasDerivAt (fun z : ℂ => 1 / (z - l)) (-(1 / (x - l) ^ 2)) x := by
    have := ((hasDerivAt_id x).sub_const l).inv hxl
    simp only [id, one_div] at this ⊢
    convert this using 1
    ring
  have h2 : HasDerivAt (fun z : ℂ => z / l ^ 2) (1 / l ^ 2) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const (l ^ 2)
  have h := (h1.add_const (1 / l)).add h2
  have he : zetaTerm l = (fun z => 1 / (z - l) + 1 / l) + fun z => z / l ^ 2 := by
    funext z; simp [zetaTerm]
  rw [he, h.deriv]
  ring

/-- `ζ' = -℘` away from the lattice. -/
theorem deriv_zeta {z : ℂ} (hz : z ∉ L.lattice) : deriv (zeta L) z = -(℘[L] z) := by
  have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have hT := ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn (s := L.latticeᶜ)).deriv
    (.of_forall fun s ↦ ?_) hU
  · have hP : TendstoLocallyUniformlyOn
        (fun (s : Finset L.lattice) (x : ℂ) => ∑ l ∈ s, -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2))
        (fun x => -(℘[L] x)) atTop L.latticeᶜ := by
      have := (L.hasSumLocallyUniformly_weierstrassP.tendstoLocallyUniformlyOn
        (s := L.latticeᶜ)).neg
      simpa only [Finset.sum_neg_distrib, Pi.neg_apply] using this
    refine (hT.unique (g := fun x => -(℘[L] x)) ?_) hz
    refine hP.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro l _
      have : x ≠ l := fun e => hx (e ▸ l.2)
      rw [deriv_zetaTerm this]
    · intro l _
      have : x ≠ l := fun e => hx (e ▸ l.2)
      exact (zetaTerm_differentiableOn l {y | y ≠ (l : ℂ)} (fun _ h => h)).differentiableAt
        (isOpen_ne.mem_nhds this)
  · refine .fun_sum fun l _ ↦ ?_
    apply zetaTerm_differentiableOn
    intro x hx e
    exact hx (e ▸ l.2)

theorem isPreconnected_compl_lattice : IsPreconnected (L.latticeᶜ : Set ℂ) := by
  refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
  have : Countable L.lattice := countable_of_Lindelof_of_discrete (X := L.lattice)
  simpa using Set.countable_range (fun l : L.lattice => (l : ℂ))

/-- **Quasi-periodicity of ζ.** -/
theorem zeta_add_lattice (l : L.lattice) :
    ∃ η : ℂ, ∀ z, z ∉ L.lattice → zeta L (z + l) = zeta L z + η := by
  refine ⟨zeta L (L.ω₁ / 2 + l) - zeta L (L.ω₁ / 2), fun z hz => ?_⟩
  have hmem : ∀ x, x ∉ L.lattice → x + l ∉ L.lattice := fun x hx h =>
    hx (by simpa using sub_mem h l.2)
  have hU : IsOpen (L.latticeᶜ : Set ℂ) := L.isClosed_lattice.isOpen_compl
  have key := IsOpen.eqOn_of_deriv_eq (𝕜 := ℂ) hU (isPreconnected_compl_lattice L)
    (f := fun x => zeta L (x + l)) (g := fun x => zeta L x +
      (zeta L (L.ω₁ / 2 + l) - zeta L (L.ω₁ / 2)))
    ((differentiableOn_zeta L).comp (by fun_prop) (fun x hx => hmem x hx))
    ((differentiableOn_zeta L).add_const _) ?_ (x := L.ω₁ / 2) L.ω₁_div_two_notMem_lattice
    (by simp) hz
  · simpa using key
  · intro x hx
    simp only [deriv_add_const', deriv_comp_add_const]
    rw [deriv_zeta L (hmem x hx), deriv_zeta L hx, L.weierstrassP_add_coe]

end ArithCoh.Jorgenson.Degeneration.FayBaseTate
