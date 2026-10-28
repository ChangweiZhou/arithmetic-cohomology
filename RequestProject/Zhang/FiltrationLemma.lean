import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import RequestProject.Zhang.BoundedBasis

/-!
# Zhang (1992), Lemma 5.1: `λ` of a lattice along a filtration

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992), §5. For a finitely generated subgroup `Γ` of a real normed space,
`λ(Γ)` is the smallest `λ` such that the image of `Γ` contains a basis of
a sublattice of full rank whose vectors have norms at most `λ`.

Lemma 5.1, in the special case (proved first in the paper) where each
`Γᵢ ⊗ ℝ` carries the subspace norm and `Γ/Γ₁` the quotient norm, reads

  `λ(Γ) ≤ λ(Γ/Γ₁) + rank(Γ₁) λ(Γ₁)`.

We prove exactly this inequality (`lam_le_lam_quotient_add`), with
`rank Γ₁ = dim_ℝ span Γ₁`, following Zhang's proof: lift a short basis of
`Γ/Γ₁` almost isometrically, and correct the lifts by integral parts of
their coordinates with respect to a short basis of `Γ₁`. The general form
of Lemma 5.1 (with the comparison constants `ρ(Γᵢ)`) follows from this by
iterating along the filtration and comparing norms; that iteration is not
formalized here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Module Submodule

namespace ArithCoh.Zhang

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Radii `r ≥ 0` for which `Γ` contains `dim span Γ` real-linearly
independent vectors of norm `≤ r`. -/
def lamRadii (Γ : Submodule ℤ V) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ l : Fin (finrank ℝ (span ℝ (Γ : Set V))) → V,
    (∀ i, l i ∈ Γ) ∧ LinearIndependent ℝ l ∧ ∀ i, ‖l i‖ ≤ r}

/-- Zhang's `λ(Γ)`. -/
def lam (Γ : Submodule ℤ V) : ℝ := sInf (lamRadii Γ)

theorem lamRadii_bddBelow (Γ : Submodule ℤ V) : BddBelow (lamRadii Γ) :=
  ⟨0, fun _ hr => hr.1⟩

theorem lam_le_of_mem {Γ : Submodule ℤ V} {r : ℝ} (hr : r ∈ lamRadii Γ) : lam Γ ≤ r :=
  csInf_le (lamRadii_bddBelow Γ) hr

/-- In finite dimension every `Γ` admits a full-rank independent family. -/
theorem lamRadii_nonempty [FiniteDimensional ℝ V] (Γ : Submodule ℤ V) :
    (lamRadii Γ).Nonempty := by
  classical
  obtain ⟨b, hbΓ, hbspan, hbli⟩ := exists_linearIndependent ℝ (Γ : Set V)
  have hfin : b.Finite := hbli.setFinite
  haveI : Fintype b := hfin.fintype
  have hcard : Fintype.card b = finrank ℝ (span ℝ (Γ : Set V)) := by
    rw [← hbspan, finrank_span_set_eq_card hbli, Set.toFinset_card]
  let e : Fin (finrank ℝ (span ℝ (Γ : Set V))) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨∑ x : b, ‖(x : V)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun i => (e i : V), fun i => hbΓ (e i).2, hbli.comp e e.injective, fun i => ?_⟩
  exact Finset.single_le_sum (f := fun x : b => ‖(x : V)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (e i))

theorem exists_lamRadii_lt [FiniteDimensional ℝ V] (Γ : Submodule ℤ V) {ε : ℝ}
    (hε : 0 < ε) : ∃ r ∈ lamRadii Γ, r < lam Γ + ε :=
  exists_lt_of_csInf_lt (lamRadii_nonempty Γ) (by unfold lam; linarith)

theorem lam_nonneg (Γ : Submodule ℤ V) [FiniteDimensional ℝ V] : 0 ≤ lam Γ :=
  le_csInf (lamRadii_nonempty Γ) fun _ hr => hr.1

/-- **Zhang, Lemma 5.1** (special case of induced norms).
For `Γ₁ ≤ Γ` in a finite-dimensional real normed space, with
`W = span_ℝ Γ₁` and `Γ/Γ₁` viewed in `V ⧸ W` with the quotient norm,
`λ(Γ) ≤ λ(Γ/Γ₁) + rank(Γ₁) λ(Γ₁)`. -/
theorem lam_le_lam_quotient_add [FiniteDimensional ℝ V] (Γ₁ Γ : Submodule ℤ V)
    (h₁ : Γ₁ ≤ Γ) :
    haveI : IsClosed ((span ℝ (Γ₁ : Set V) : Submodule ℝ V) : Set V) :=
      Submodule.closed_of_finiteDimensional _
    lam Γ ≤ lam (Γ.map ((span ℝ (Γ₁ : Set V)).mkQ.restrictScalars ℤ)) +
      finrank ℝ (span ℝ (Γ₁ : Set V)) * lam Γ₁ := by
  classical
  set W := span ℝ (Γ₁ : Set V) with hW
  haveI hWc : IsClosed (W : Set V) := Submodule.closed_of_finiteDimensional _
  set π := W.mkQ with hπ
  set Γq := Γ.map (π.restrictScalars ℤ) with hΓq
  set U := span ℝ (Γ : Set V) with hU
  set d₁ := finrank ℝ W with hd₁
  set dq := finrank ℝ (span ℝ (Γq : Set (V ⧸ W))) with hdq
  -- dimension count: `dim U = d₁ + dq`
  have hWU : W ≤ U := span_mono h₁
  have hΓqspan : span ℝ (Γq : Set (V ⧸ W)) = U.map π := by
    rw [hΓq, Submodule.map_coe, hU, Submodule.map_span]
    rfl
  have hdim : finrank ℝ U = d₁ + dq := by
    have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict U)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, hπ, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hWU).finrank_eq, ← hπ, ← hΓqspan] at h
    omega
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  set ε := ε' / ((d₁ : ℝ) + 2) with hεdef
  have hd₁0 : (0 : ℝ) ≤ d₁ := Nat.cast_nonneg _
  have hε : 0 < ε := div_pos hε' (by linarith)
  have hεε' : ((d₁ : ℝ) + 2) * ε = ε' := by
    rw [hεdef]; field_simp
  obtain ⟨r₁, ⟨hr₁0, l, hlΓ, hlli, hlr⟩, hr₁lt⟩ := exists_lamRadii_lt Γ₁ hε
  obtain ⟨rq, ⟨hrq0, m, hmΓ, hmli, hmr⟩, hrqlt⟩ := exists_lamRadii_lt Γq hε
  -- `l` spans `W`
  have hlW : span ℝ (Set.range l) = W := by
    apply eq_of_le_of_finrank_eq
    · exact span_le.mpr (Set.range_subset_iff.mpr fun i => subset_span (hlΓ i))
    · rw [finrank_span_eq_card hlli, Fintype.card_fin]
  -- lifts of `m`
  have hlift : ∀ i, ∃ v : V, v ∈ Γ ∧ π v = m i ∧ ‖v‖ ≤ rq + ε + d₁ * r₁ := by
    intro i
    obtain ⟨l', hl'Γ, hl'm⟩ := hmΓ i
    obtain ⟨l'', hl''m, hl''norm⟩ := Submodule.Quotient.norm_mk_lt (m i) hε
    have hdiff : l'' - l' ∈ span ℝ (Set.range l) := by
      rw [hlW, ← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub]
      change π l'' - π l' = 0
      rw [show π l'' = m i from hl''m, ← hl'm]
      simp [hπ]
    obtain ⟨α, hα⟩ := (mem_span_range_iff_exists_fun ℝ).mp hdiff
    refine ⟨l' + ∑ j, (⌊α j⌋ : ℤ) • l j, ?_, ?_, ?_⟩
    · exact add_mem hl'Γ (sum_mem fun j _ => Submodule.smul_mem _ _ (h₁ (hlΓ j)))
    · rw [map_add, map_sum]
      have : ∀ j, π ((⌊α j⌋ : ℤ) • l j) = 0 := by
        intro j
        rw [map_zsmul, hπ, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero W).mpr (subset_span (hlΓ j)), smul_zero]
      simp only [this, Finset.sum_const_zero, add_zero]
      exact hl'm
    · have hrepr : l' + ∑ j, (⌊α j⌋ : ℤ) • l j =
          l'' - ∑ j, (α j - ⌊α j⌋) • l j := by
        have hl'' : l'' = l' + ∑ j, α j • l j := by rw [hα]; abel
        rw [hl'']
        simp only [sub_smul, Finset.sum_sub_distrib, ← Int.cast_smul_eq_zsmul ℝ]
        abel
      rw [hrepr]
      refine (norm_sub_le _ _).trans ?_
      have hsum : ‖∑ j, (α j - ⌊α j⌋) • l j‖ ≤ d₁ * r₁ := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j, ‖(α j - ⌊α j⌋) • l j‖ ≤ ∑ _j : Fin d₁, r₁ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              have h0 : 0 ≤ α j - ⌊α j⌋ := Int.fract_nonneg (α j)
              have h1 : α j - ⌊α j⌋ < 1 := Int.fract_lt_one (α j)
              rw [abs_of_nonneg h0]
              nlinarith [hlr j, norm_nonneg (l j)]
          _ = d₁ * r₁ := by simp
      have : ‖l''‖ ≤ rq + ε := by
        have := hmr i
        have hm : ‖m i‖ = ‖(Submodule.Quotient.mk l'' : V ⧸ W)‖ := by rw [hl''m]
        linarith
      linarith
  choose v hvΓ hvm hvnorm using hlift
  -- the combined family is independent
  have hvli : LinearIndependent ℝ v := by
    have : (π : V → V ⧸ W) ∘ v = m := funext hvm
    exact LinearIndependent.of_comp π (this ▸ hmli)
  have hdisj : Disjoint (span ℝ (Set.range l)) (span ℝ (Set.range v)) := by
    rw [Submodule.disjoint_def]
    intro x hxl hxv
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp hxv
    have hπx : π x = 0 := by
      rw [hlW] at hxl
      simpa [hπ] using (Submodule.Quotient.mk_eq_zero W).mpr hxl
    have hsum : ∑ i, c i • m i = 0 := by
      rw [← hπx, ← hc, map_sum]
      simp [hvm]
    have hc0 := Fintype.linearIndependent_iff.mp hmli c hsum
    rw [← hc]
    simp [hc0]
  have hli := LinearIndependent.sum_type hlli hvli hdisj
  -- reindex by `Fin (dim U)`
  have hcard : finrank ℝ U = d₁ + dq := hdim
  let e : Fin (finrank ℝ U) ≃ Fin d₁ ⊕ Fin dq :=
    (finCongr hcard).trans finSumFinEquiv.symm
  set R := rq + ε + d₁ * r₁ with hR
  have hmem : R ∈ lamRadii Γ := by
    refine ⟨by positivity, Sum.elim l v ∘ e, fun i => ?_, hli.comp e e.injective,
      fun i => ?_⟩
    · simp only [Function.comp_apply]
      rcases e i with j | j
      · exact h₁ (hlΓ j)
      · exact hvΓ j
    · simp only [Function.comp_apply]
      rcases e i with j | j
      · simp only [Sum.elim_inl]
        have hd : (1 : ℝ) ≤ d₁ := by
          have : 0 < d₁ := Fin.pos j
          exact_mod_cast this
        nlinarith [hlr j]
      · exact hvnorm j
  have := lam_le_of_mem hmem
  have hr₁' : (d₁ : ℝ) * r₁ ≤ d₁ * (lam Γ₁ + ε) :=
    mul_le_mul_of_nonneg_left hr₁lt.le hd₁0
  nlinarith

/-- **Zhang, §1, `μ(Γ) ≤ rank(Γ) λ(Γ)`.** If `Γ` is a lattice, i.e. a
finitely generated free abelian group with `rank_ℤ Γ = dim_ℝ span Γ`, then
for every `ε > 0` it has a basis of vectors of norm `≤ rank Γ (λ(Γ) + ε)`
(Lemma 1.7 applied to a short full-rank family). -/
theorem exists_basis_norm_le_lam [FiniteDimensional ℝ V] (Γ : Submodule ℤ V)
    [Module.Free ℤ Γ] [Module.Finite ℤ Γ]
    (hrank : finrank ℤ Γ = finrank ℝ (span ℝ (Γ : Set V))) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : Module.Basis (Fin (finrank ℤ Γ)) ℤ Γ,
      ∀ i, ‖(e i : V)‖ ≤ finrank ℤ Γ * (lam Γ + ε) := by
  obtain ⟨r, ⟨hr0, l, hlΓ, hlli, hlr⟩, hrlt⟩ := exists_lamRadii_lt Γ hε
  set n := finrank ℤ Γ with hn
  let s : Fin n → Γ := fun i => ⟨l (Fin.cast hrank i), hlΓ _⟩
  have hsli : LinearIndependent ℤ s := by
    have h1 : LinearIndependent ℤ (l ∘ Fin.cast hrank) :=
      (hlli.restrict_scalars' ℤ).comp _ (Fin.cast_injective hrank)
    exact LinearIndependent.of_comp Γ.subtype h1
  obtain ⟨e, he⟩ := exists_basis_norm_le Γ s hsli rfl r fun j => hlr _
  refine ⟨e, fun i => (he i).trans ?_⟩
  exact mul_le_mul_of_nonneg_left hrlt.le (Nat.cast_nonneg _)

end ArithCoh.Zhang
