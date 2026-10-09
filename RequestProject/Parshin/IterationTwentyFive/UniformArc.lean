import RequestProject.Parshin.IterationTwentyFour.ArcCounterterm

/-! Uniform analytic transport. Uniformity is quantified in the input; it is
not inferred from separate direction-dependent O(1) estimates. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyFive
open IterationTwentyFour
variable {E : Type*} [DecidableEq E]

theorem packet_at_least_one {bases : Finset (Finset E)} (hn : bases.Nonempty)
    {n : E → ℝ} (hn1 : ∀ e, 1≤n e) : 1 ≤ packet bases n := by
  have h := packet_mono bases (fun _ => (by norm_num : (0:ℝ)≤1)) hn1
  have hc : 1 ≤ bases.card := hn.card_pos
  simp only [packet, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact le_trans (by exact_mod_cast hc) h

/-- A single uniform bound A survives every positive direction without losing
its explicit constant term -6 log P(n). -/
theorem uniform_delta_arc {N : Type*} {bases : Finset (Finset E)}
    (hn : bases.Nonempty) (r : ℕ) (hr : ∀ S∈bases,S.card=r)
    (rates : N → E → ℝ) (hp : ∀ n e,0<rates n e)
    (delta : N → ℝ → ℝ) (slope : N → ℝ) (A : ℝ)
    (analytic : ∀ n L, 0<L →
      |delta n L-L*slope n+6*Real.log (packet bases (fun e => L*rates n e))|≤A) :
    ∀ n L, 0<L →
      |delta n L-L*slope n+6*(r:ℝ)*Real.log L+6*Real.log (packet bases (rates n))|≤A := by
  intro n L hL
  have h := analytic n L hL
  rw [log_packet_scale hn r hr hL (hp n)] at h
  convert h using 1 <;> congr 1 <;> ring

/-- The bounded perturbation error is uniform in n once the lower rate bound
and the analytic remainder are themselves uniform. -/
theorem uniform_perturbed_delta_arc {N : Type*} {bases : Finset (Finset E)}
    (hn : bases.Nonempty) (r : ℕ) (hr : ∀ S∈bases,S.card=r)
    (rates lengths : N → E → ℝ) {L m C A : ℝ}
    (hC : 0≤C) (hm : 0<m) (hL : 0<L) (hlarge : C<L*m)
    (lower : ∀ n e,m≤rates n e)
    (units : ∀ n e,|lengths n e-L*rates n e|≤C)
    (delta slope : N → ℝ)
    (analytic : ∀ n,|delta n-L*slope n+6*Real.log (packet bases (lengths n))|≤A) :
    ∀ n,|delta n-L*slope n+6*(r:ℝ)*Real.log L+6*Real.log (packet bases (rates n))|
      ≤A+6*((r:ℝ)*C/(L*m-C)) := by
  intro n
  have h := arc_log_packet_remainder hn r hr hC hm hL hlarge (lower n) (units n)
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp (analytic n)
  apply abs_le.mpr
  constructor <;> linarith

end ArithCoh.Parshin.IterationTwentyFive
