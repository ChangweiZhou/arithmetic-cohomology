module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.ModuliChart

/-- Finite-prime CRT counts and the geometric-sieve tail are inputs.
Positive density of the all-prime set is a conclusion, not a field. -/
theorem density_from_finite_sieves {good : ℕ → ℝ} {finite tail : ℕ → ℕ → ℝ}
    {localDensity tailLimit : ℕ → ℝ} {density : ℝ}
    (hd : 0 < density)
    (hprod : Tendsto localDensity atTop (nhds density))
    (htail : Tendsto tailLimit atTop (nhds 0))
    (hfinite : ∀ M, Tendsto (finite M) atTop (nhds (localDensity M)))
    (htailBound : ∀ M, ∀ ε > 0, ∀ᶠ n in atTop, tail M n ≤ tailLimit M+ε)
    (hcount : ∀ M n, finite M n-tail M n ≤ good n) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, η ≤ good n := by
  have hp : ∀ᶠ M in atTop, density/2 < localDensity M :=
    hprod.eventually (eventually_gt_nhds (by linarith : density/2 < density))
  have ht : ∀ᶠ M in atTop, tailLimit M < density/8 :=
    htail.eventually (eventually_lt_nhds (by linarith : (0:ℝ) < density/8))
  obtain ⟨M,hM1,hM2⟩ := (hp.and ht).exists
  have hf : ∀ᶠ n in atTop, density/2 < finite M n :=
    (hfinite M).eventually (eventually_gt_nhds hM1)
  have hb := htailBound M (density/8) (by linarith)
  refine ⟨density/4,by linarith,?_⟩
  filter_upwards [hf,hb] with n hn hbn
  have hc := hcount M n
  linarith

/-- A positive seventh-order count cannot be contained in a set whose
normalized count tends to zero (for example a proper cone of dimension ≤6). -/
theorem density_excludes_proper_locus {good locus : ℕ → ℝ} {η : ℝ}
    (hη : 0 < η) (hg : ∀ᶠ n in atTop, η ≤ good n)
    (hl : Tendsto locus atTop (nhds 0)) :
    ¬ (∀ n, good n ≤ locus n) := by
  intro h
  have ht : ∀ᶠ n in atTop, locus n < η :=
    hl.eventually (eventually_lt_nhds hη)
  obtain ⟨n,hn,htn⟩ := (hg.and ht).exists
  exact (not_lt_of_ge (hn.trans (h n))) htn

theorem counting_box_ratios {ρ T a0 ae : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T)
    (ha0 : T ≤ a0) (ha0' : a0 ≤ 2*T)
    (hae : T*ρ/8 ≤ ae) (hae' : ae ≤ T*ρ/4) :
    ρ/16 ≤ ae/a0 ∧ ae/a0 ≤ ρ/4 := by
  have h0 : 0 < a0 := hT.trans_le ha0
  constructor
  · apply (le_div_iff₀ h0).mpr; nlinarith
  · apply (div_le_iff₀ h0).mpr; nlinarith
theorem dominant_dense_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (hf : Continuous f) (hd : DenseRange f) (hs : Dense s) :
    Dense (f '' s) := hd.dense_image hf hs

/-- The finite-prime/all-prime count inequality follows from containment in
all-prime good points plus the large-prime exceptional set. -/
theorem sieve_count_inequality {X : Type*} [DecidableEq X]
    (finite good tail : Finset X) (h : finite ⊆ good ∪ tail) {scale : ℝ}
    (hs : 0 < scale) :
    (finite.card:ℝ)/scale-(tail.card:ℝ)/scale ≤ (good.card:ℝ)/scale := by
  have hc := (Finset.card_le_card h).trans (Finset.card_union_le good tail)
  have hc' : (finite.card:ℝ) ≤ (good.card:ℝ)+(tail.card:ℝ) := by exact_mod_cast hc
  rw [← sub_div]
  apply (div_le_div_iff_of_pos_right hs).mpr
  linarith

def countIn {X : Type*} (box : Finset X) (S : Set X) : ℕ := by
  classical
  exact (box.filter (fun x => x ∈ S)).card

/-- For the Zariski topology, the standard proper-cone lattice estimate is
supplied for each proper closed set. Density is then proved, not supplied. -/
theorem counted_set_dense {X : Type*} [TopologicalSpace X] {S : Set X}
    (box : ℕ → Finset X) (scale : ℕ → ℝ) {η : ℝ}
    (hη : 0 < η) (hscale : ∀ n, 0 ≤ scale n)
    (hcount : ∀ᶠ n in atTop, η ≤ (countIn (box n) S:ℝ)/scale n)
    (hproper : ∀ F : Set X, IsClosed F → F ≠ Set.univ →
      Tendsto (fun n => (countIn (box n) F:ℝ)/scale n) atTop (nhds 0)) : Dense S := by
  classical
  rw [dense_iff_closure_eq]
  by_contra hne
  have ht := hproper (closure S) isClosed_closure hne
  apply density_excludes_proper_locus hη hcount ht
  intro n
  apply div_le_div_of_nonneg_right _ (hscale n)
  exact_mod_cast Finset.card_le_card (show
    (box n).filter (fun x => x ∈ S) ⊆ (box n).filter (fun x => x ∈ closure S) from by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hb,hs⟩
      exact Finset.mem_filter.mpr ⟨hb,subset_closure hs⟩)
end ArithCoh.Parshin.ModuliChart
