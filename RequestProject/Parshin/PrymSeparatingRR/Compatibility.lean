import RequestProject.Parshin.PrymSeparatingRR.Expansion
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparatingRR
open PrymArakelovSeparating

/-- The trace/zero-mode comparison is an explicit input, not an identification
of raw scalar determinants with Hodge norms. -/
theorem untwisted_quillen {X : Type*} {l : Filter X} {L h δ a : X → ℝ} (C : ℝ)
    (hh : LogExpansion l L h 0 0) (hδ : LogExpansion l L δ (8/3) 0)
    (hc : ∀ᶠ x in l, 12*a x = 12*h x + δ x + C) :
    LogExpansion l L a (2/9) 0 := by
  have hs := logExpansion_add (logExpansion_smul hh 12) hδ
  norm_num at hs
  have ht := expansion_from_twelfth hs (expansion_const l L C) hc
  norm_num at ht
  exact ht

/-- The inverse discriminant contributes -L, with the extending comparison
error retained explicitly. -/
theorem bicanonical_quillen {X : Type*} {l : Filter X} {L a₁ a₂ e : X → ℝ}
    (h₁ : LogExpansion l L a₁ (2/9) 0) (he : LogExpansion l L e 0 0)
    (hc : ∀ᶠ x in l, a₂ x = 13*a₁ x-L x+e x) :
    LogExpansion l L a₂ (17/9) 0 := by
  have hL : LogExpansion l L L 1 0 := ⟨0, le_rfl, Eventually.of_forall (by intro x; simp)⟩
  have ht := logExpansion_add (logExpansion_sub (logExpansion_smul h₁ 13) hL) he
  norm_num at ht
  exact expansion_congr ht (hc.mono (fun _ hx => hx.symm))

theorem root_quillen {X : Type*} {l : Filter X} {L a₁ aη e : X → ℝ}
    (h₁ : LogExpansion l L a₁ (2/9) 0) (he : LogExpansion l L e 0 0)
    (hc : ∀ᶠ x in l, aη x = a₁ x+e x) :
    LogExpansion l L aη (2/9) 0 := by
  simpa using expansion_congr (logExpansion_add h₁ he) (hc.mono (fun _ hx => hx.symm))

/-- Direct consumer of the integral root twelfth-power norm comparison. -/
theorem root_twelfth_quillen {X : Type*} {l : Filter X} {L a₁ aη e : X → ℝ}
    (h₁ : LogExpansion l L a₁ (2/9) 0) (he : LogExpansion l L e 0 0)
    (hc : ∀ᶠ x in l, 12*aη x = 12*a₁ x+e x) :
    LogExpansion l L aη (2/9) 0 := by
  have hs := expansion_from_twelfth (logExpansion_smul h₁ 12) he hc
  norm_num at hs
  exact hs

/-- Direct consumer of the bicanonical comparison with Delta^(-12). -/
theorem target_twelfth_quillen {X : Type*} {l : Filter X} {L a₁ a₂ e : X → ℝ}
    (h₁ : LogExpansion l L a₁ (2/9) 0) (he : LogExpansion l L e 0 0)
    (hc : ∀ᶠ x in l, 12*a₂ x = 156*a₁ x-12*L x+e x) :
    LogExpansion l L a₂ (17/9) 0 := by
  have hid : LogExpansion l L L 1 0 := ⟨0, le_rfl, Eventually.of_forall (by intro x; simp)⟩
  have hs := expansion_from_twelfth
    (logExpansion_sub (logExpansion_smul h₁ 156) (logExpansion_smul hid 12)) he hc
  norm_num at hs
  exact hs

/-- Weighted root budget; the total number of roots is not built into the algebra. -/
def localBudget {I : Type*} [Fintype I] (w : ℝ) (h : I → ℝ) (h₂ : ℝ) : ℝ :=
  -h₂+w*(∑ i, h i)-Real.log 2

def localTorsion {I : Type*} [Fintype I] (w : ℝ) (h a : I → ℝ) (h₂ a₂ : ℝ) : ℝ :=
  -(h₂-a₂)+w*(∑ i, (h i-a i))

/-- Exact cancellation for arbitrary finite packets and weights. -/
theorem corrected_budget_identity {I : Type*} [Fintype I] (w : ℝ)
    (h a : I → ℝ) (h₂ a₂ : ℝ) :
    localBudget w h h₂-localTorsion w h a h₂ a₂ = localBudget w a a₂ := by
  simp only [localBudget, localTorsion, Finset.sum_sub_distrib]
  ring

/-- Eighteen bounded and forty-five toric blocks: the assumptions give each
individual norm, rather than assuming the final packet expansion. -/
abbrev SeparatingRoots := Fin 18 ⊕ Fin 45

def toricLogWeight : SeparatingRoots → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1/2

theorem separating_root_census : Fintype.card SeparatingRoots = 63 := by decide

theorem toric_weight_sum : (∑ i : SeparatingRoots, toricLogWeight i) = 45/2 := by
  simp [toricLogWeight, Fintype.sum_sum_type]
  norm_num

theorem root_hodge_sum {X : Type*} {l : Filter X} {L : X → ℝ}
    {h : SeparatingRoots → X → ℝ}
    (hh : ∀ i, LogExpansion l L (h i) 0 (toricLogWeight i)) :
    LogExpansion l L (fun x => ∑ i, h i x) 0 (45/2) := by
  have hs := expansion_sum hh
  rw [toric_weight_sum] at hs
  simpa only [Finset.sum_const_zero] using hs

theorem root_quillen_sum {X : Type*} {l : Filter X} {L : X → ℝ}
    {a : SeparatingRoots → X → ℝ}
    (ha : ∀ i, LogExpansion l L (a i) (2/9) 0) :
    LogExpansion l L (fun x => ∑ i, a i x) 14 0 := by
  have hs := expansion_sum ha
  norm_num [SeparatingRoots] at hs ⊢
  exact hs

theorem quillen_budget_expansion {X : Type*} {l : Filter X} {L a₂ : X → ℝ}
    {a : SeparatingRoots → X → ℝ}
    (ha : ∀ i, LogExpansion l L (a i) (2/9) 0)
    (h₂ : LogExpansion l L a₂ (17/9) 0) :
    LogExpansion l L (fun x => localBudget (2/21) (fun i => a i x) (a₂ x)) (-(5/9)) 0 := by
  have hs := logExpansion_sub
    (logExpansion_add (logExpansion_smul h₂ (-1))
      (logExpansion_smul (root_quillen_sum ha) (2/21))) (expansion_const l L (Real.log 2))
  norm_num at hs
  simpa [localBudget] using hs

theorem hodge_budget_expansion {X : Type*} {l : Filter X} {L h₂ : X → ℝ}
    {h : SeparatingRoots → X → ℝ}
    (hh : ∀ i, LogExpansion l L (h i) 0 (toricLogWeight i))
    (hh₂ : LogExpansion l L h₂ (4/3) 0) :
    LogExpansion l L (fun x => localBudget (2/21) (fun i => h i x) (h₂ x)) (-(4/3)) (15/7) := by
  have hs := logExpansion_sub
    (logExpansion_add (logExpansion_smul hh₂ (-1))
      (logExpansion_smul (root_hodge_sum hh) (2/21))) (expansion_const l L (Real.log 2))
  norm_num at hs
  simpa [localBudget] using hs

theorem torsion_expansion {X : Type*} {l : Filter X} {L h₂ a₂ : X → ℝ}
    {h a : SeparatingRoots → X → ℝ}
    (hh : ∀ i, LogExpansion l L (h i) 0 (toricLogWeight i))
    (ha : ∀ i, LogExpansion l L (a i) (2/9) 0)
    (hh₂ : LogExpansion l L h₂ (4/3) 0) (ha₂ : LogExpansion l L a₂ (17/9) 0) :
    LogExpansion l L (fun x => localTorsion (2/21) (fun i => h i x)
      (fun i => a i x) (h₂ x) (a₂ x)) (-(7/9)) (15/7) := by
  have hs := logExpansion_sub (hodge_budget_expansion hh hh₂) (quillen_budget_expansion ha ha₂)
  norm_num at hs
  apply expansion_congr hs
  exact Eventually.of_forall (by
    intro x
    have he := corrected_budget_identity (2/21)
      (fun i => h i x) (fun i => a i x) (h₂ x) (a₂ x)
    linarith)

/-- The correlated budget remains favorable even though rho has no constant lower wall. -/
theorem corrected_budget_tendsto {X : Type*} {l : Filter X} {L h₂ a₂ : X → ℝ}
    {h a : SeparatingRoots → X → ℝ} (hL : Tendsto L l atTop)
    (ha : ∀ i, LogExpansion l L (a i) (2/9) 0)
    (ha₂ : LogExpansion l L a₂ (17/9) 0) :
    Tendsto (fun x => localBudget (2/21) (fun i => h i x) (h₂ x)-
      localTorsion (2/21) (fun i => h i x) (fun i => a i x) (h₂ x) (a₂ x)) l atBot := by
  simpa only [corrected_budget_identity] using negative_ratio_tendsto_atBot hL
    (logExpansion_ratio hL (quillen_budget_expansion ha ha₂)) (by norm_num)

end ArithCoh.Parshin.PrymSeparatingRR
