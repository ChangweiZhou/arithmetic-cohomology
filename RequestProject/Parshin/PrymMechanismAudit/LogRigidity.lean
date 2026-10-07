import RequestProject.Parshin.PrymSeparatingRR.Expansion
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymMechanismAudit
open PrymArakelovSeparating PrymSeparatingRR

/-- A purely logarithmic expansion determines the logarithmic slope too. -/
theorem logarithmic_ratio {X : Type*} {l : Filter X} {L f : X → ℝ} {b : ℝ}
    (hL : Tendsto L l atTop) (hf : LogExpansion l L f 0 b) :
    Tendsto (fun x => f x/Real.log (L x)) l (𝓝 b) := by
  obtain ⟨C, _, he⟩ := hf
  simp only [zero_mul, sub_zero] at he
  have ht := bounded_error_div_tendsto_zero (fun x => Real.log (L x))
    (fun x => f x-b*Real.log (L x)) (Real.tendsto_log_atTop.comp hL) C he
  have hs := (tendsto_const_nhds (x:=b)).add ht
  simp only [add_zero] at hs
  apply hs.congr'
  filter_upwards [(Real.tendsto_log_atTop.comp hL).eventually
    (eventually_gt_atTop (0:ℝ))] with x hx
  have hn : Real.log (L x) ≠ 0 := ne_of_gt hx
  field_simp [hn]
  <;> ring

/-- Both coefficients are rigid on a nontrivial degeneration filter. -/
theorem expansion_coefficients_unique {X : Type*} {l : Filter X} [l.NeBot]
    {L f : X → ℝ} {a b c d : ℝ} (hL : Tendsto L l atTop)
    (hf : LogExpansion l L f a b) (hg : LogExpansion l L f c d) : a=c ∧ b=d := by
  have ha : a=c := tendsto_nhds_unique (logExpansion_ratio hL hf) (logExpansion_ratio hL hg)
  subst c
  have hz : LogExpansion l L (fun _ => (0:ℝ)) 0 (b-d) := by
    simpa using logExpansion_sub hf hg
  have hb : b-d=0 := tendsto_nhds_unique (logarithmic_ratio hL hz)
    (by simp)
  exact ⟨rfl, by linarith⟩

/-- The separating partition's log L term cannot be absorbed into a bounded
error or a changed linear modular vanishing order. -/
theorem separating_partition_not_pure_linear {X : Type*} {l : Filter X} [l.NeBot]
    {L q : X → ℝ} (hL : Tendsto L l atTop)
    (hq : LogExpansion l L q (-(8/3)) (30/7)) :
    ¬ ∃ a, LogExpansion l L q a 0 := by
  rintro ⟨a, ha⟩
  have hb := (expansion_coefficients_unique hL hq ha).2
  norm_num at hb

/-- Any proposed modular/period/bicanonical partition expression lacking an
extra logarithmic factor fails this separating test. This does not rule out
identities carrying a genuine singular Green/Gram factor. -/
theorem missing_log_factor_obstruction {X : Type*} {l : Filter X} [l.NeBot]
    {L q modular period target : X → ℝ} (A B C k slope : ℝ)
    (hL : Tendsto L l atTop) (hq : LogExpansion l L q (-(8/3)) (30/7))
    (hm : LogExpansion l L modular slope 0) (hp : LogExpansion l L period 0 0)
    (ht : LogExpansion l L target (-(4/3)) 0) :
    ¬ ∀ᶠ x in l, q x=A*modular x+B*period x+C*target x+k := by
  intro he
  have hs := logExpansion_add
    (logExpansion_add (logExpansion_add (logExpansion_smul hm A) (logExpansion_smul hp B))
      (logExpansion_smul ht C)) (expansion_const l L k)
  have hq' := expansion_congr hs (he.mono (fun _ hx => hx.symm))
  norm_num at hq'
  exact separating_partition_not_pure_linear hL hq ⟨_,hq'⟩

end ArithCoh.Parshin.PrymMechanismAudit
