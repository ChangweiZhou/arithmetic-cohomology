module
public import RequestProject.Parshin.CianiSkeletalAudit.Moduli
public import RequestProject.Parshin.CianiSkeletalAudit.Ledger
public import Mathlib.Topology.Order.Compact
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit
noncomputable section

def ExtendedBand (a s : ℝ) : Prop :=
  |a| ≤ 1 ∧ ((0 < |s| ∧ |s| ≤ 1/4) ∨ 2 ≤ |s|)
def SliceBand (s : ℝ) : Prop := (0 < |s| ∧ |s| ≤ 1/4) ∨ 1 ≤ |s|

theorem slice_band_cutoff (s : ℝ) (hs : SliceBand s) :
    |J0 0| ≤ 404000 ∧ |J1 0 (s^2)| ≤ 404000 := by
  rcases hs with hs | hs
  · exact extended_band_cutoff 0 s (by norm_num) (Or.inl hs)
  · have hq : 1 ≤ s^2 := by nlinarith [sq_abs s, abs_nonneg s]
    have hb := slice_large_bound (s^2) hq
    rw [j1_slice, abs_of_pos hb.1]
    constructor
    · norm_num [J0]
    · linarith [hb.2]

/-- The abstract compactness step requires the actual modular cost to descend
 to a continuous function of j on this interval. It constructs the constant. -/
theorem compact_modular_cost (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (-404000) 404000)) :
    ∃ M : ℝ, ∀ j : ℝ, |j| ≤ 404000 → f j ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨M, fun j hj => hM ?_⟩
  exact ⟨j, abs_le.mp hj, rfl⟩

/-- A reusable uniform-constant deduction on any valid-parameter predicate.
The signed arithmetic inequality and modular cost are explicit inputs. -/
theorem uniform_from_cutoff (W D0 D1 j0 j1 : ℝ → ℝ → ℝ)
    (valid region : ℝ → ℝ → Prop) (f : ℝ → ℝ) (Cbase : ℝ)
    (hf : ContinuousOn f (Set.Icc (-404000) 404000))
    (hj : ∀ a s, valid a s → region a s →
      |j0 a s| ≤ 404000 ∧ |j1 a s| ≤ 404000)
    (hW : ∀ a s, valid a s →
      W a s ≤ D0 a s-D1 a s+f (j0 a s)+2*f (j1 a s)+Cbase) :
    ∃ C : ℝ, ∀ a s, valid a s → region a s →
      W a s ≤ D0 a s-D1 a s+C := by
  obtain ⟨M,hM⟩ := compact_modular_cost f hf
  refine ⟨3*M+Cbase, ?_⟩
  intro a s hv hr
  have hb := hj a s hv hr
  have h0 := hM _ hb.1
  have h1 := hM _ hb.2
  have h := hW a s hv
  linarith

theorem uniform_extended_domain (W D0 D1 : ℝ → ℝ → ℝ)
    (valid : ℝ → ℝ → Prop) (f : ℝ → ℝ) (Cbase : ℝ)
    (hf : ContinuousOn f (Set.Icc (-404000) 404000))
    (hW : ∀ a s, valid a s →
      W a s ≤ D0 a s-D1 a s+f (J0 a)+2*f (J1 a (s^2))+Cbase) :
    ∃ C : ℝ, ∀ a s, valid a s → ExtendedBand a s →
      W a s ≤ D0 a s-D1 a s+C := by
  apply uniform_from_cutoff W D0 D1 (fun a _ => J0 a)
    (fun a s => J1 a (s^2)) valid ExtendedBand f Cbase hf ?_ hW
  intro a s _ hr
  exact extended_band_cutoff a s hr.1 hr.2

theorem uniform_slice_domain (W D0 D1 : ℝ → ℝ → ℝ)
    (valid : ℝ → ℝ → Prop) (f : ℝ → ℝ) (Cbase : ℝ)
    (hf : ContinuousOn f (Set.Icc (-404000) 404000))
    (hW : ∀ a s, valid a s →
      W a s ≤ D0 a s-D1 a s+f (J0 a)+2*f (J1 a (s^2))+Cbase) :
    ∃ C : ℝ, ∀ s, valid 0 s → SliceBand s →
      W 0 s ≤ D0 0 s-D1 0 s+C := by
  obtain ⟨M,hM⟩ := compact_modular_cost f hf
  refine ⟨3*M+Cbase, ?_⟩
  intro s hv hs
  have hb := slice_band_cutoff s hs
  have h0 := hM _ hb.1
  have h1 := hM _ hb.2
  have h := hW 0 s hv
  linarith
end
end ArithCoh.Parshin.CianiSkeletalAudit
