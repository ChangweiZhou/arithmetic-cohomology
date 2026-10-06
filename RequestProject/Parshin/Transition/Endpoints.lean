module
public import RequestProject.Parshin.Transition.Results
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.Transition

def parameterHeight (z : PrimitivePair) : ℝ := Real.log (max |(z.u:ℝ)| (z.v:ℝ))
def heightFilter : Filter PrimitivePair := comap parameterHeight atTop

theorem pell_cofinal : Tendsto pellPair atTop heightFilter := by
  apply tendsto_comap_iff.mpr
  apply tendsto_atTop_mono (fun n => ?_) pell_log_atTop
  have hp : (0:ℝ) < (pell n).2 := by exact_mod_cast (pell_positive n).2
  dsimp [parameterHeight,pellPair]
  apply Real.log_le_log hp
  rw [abs_of_pos hp]
  exact le_max_left _ _

theorem pell_A (n : ℕ) : A (pell n).2 (pell n).1 = -1 := pell_norm n

/-- Literal limsups over all primitive pairs ordered by logarithmic height.
The displayed finite and global formula hypotheses are conclusions of
`pair_comparison` and `uniform_family`, rather than arithmetic conjectures. -/
theorem family_limsups {hyp δ0 Δ e : PrimitivePair → ℝ} {CH C0 C1 Ce : ℝ}
    (hH : ∀ z, |hyp z-Real.log (|(z.u:ℝ)|)| ≤ CH)
    (h0 : ∀ z, |δ0 z-2*Real.log (|(P z.u z.v:ℝ)|)| ≤ C0)
    (h1 : ∀ z, |Δ z-δ0 z| ≤ C1)
    (he : ∀ z, |e z-(4/9*Real.log |(A z.u z.v:ℝ)|+14/9*Real.log (B z.u z.v:ℝ))| ≤ Ce) :
    Filter.limsup (fun z => hyp z/δ0 z) heightFilter = (1/4:ℝ) ∧
    Filter.limsup (fun z => e z/Δ z) heightFilter = (7/9:ℝ) := by
  have h0' (z : PrimitivePair) : |δ0 z-2*(Real.log |(A z.u z.v:ℝ)|+Real.log (B z.u z.v:ℝ))| ≤ C0 := by
    simpa [log_factorization z.u_ne z.v_pos] using h0 z
  have hcp (z : PrimitivePair) := contact_and_properness z.u_ne z.v_pos
    (show hyp z = Real.log |(z.u:ℝ)|+(hyp z-Real.log |(z.u:ℝ)|) by ring)
    (show δ0 z = 2*(Real.log |(A z.u z.v:ℝ)|+Real.log (B z.u z.v:ℝ))+
      (δ0 z-2*(Real.log |(A z.u z.v:ℝ)|+Real.log (B z.u z.v:ℝ))) by ring)
    (hH z) (h0' z)
  have hD0 : Tendsto δ0 heightFilter atTop := by
    apply tendsto_atTop_mono (fun z => ?_)
      (tendsto_atTop_add_const_right heightFilter (-C0)
        (tendsto_comap.const_mul_atTop (by norm_num : (0:ℝ) < 4)))
    exact (hcp z).2
  have hD : Tendsto Δ heightFilter atTop := by
    apply tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right heightFilter (-C1) hD0)
    have h := (abs_le.mp (h1 z)).1; linarith
  have hub (z : PrimitivePair) : e z ≤ 7/9*Δ z+Ce+7/9*(C0+C1) := by
    apply endpoint_bound (M := Real.log |(A z.u z.v:ℝ)|) (N := Real.log (B z.u z.v:ℝ))
      (re := e z-(4/9*Real.log |(A z.u z.v:ℝ)|+14/9*Real.log (B z.u z.v:ℝ)))
      (r0 := δ0 z-2*(Real.log |(A z.u z.v:ℝ)|+Real.log (B z.u z.v:ℝ))) (r1 := Δ z-δ0 z)
    · ring
    · ring
    · exact (logarithmic_bounds z.u_ne z.v_pos).1
    · exact he z
    · exact h0' z
    · exact h1 z
  have hHp (n : ℕ) : |hyp (pellPair n)-Real.log ((pell n).2:ℝ)| ≤ CH := by
    have hp : (0:ℝ) < (pell n).2 := by exact_mod_cast (pell_positive n).2
    simpa [pellPair,abs_of_pos hp] using hH (pellPair n)
  have h0p (n : ℕ) : |δ0 (pellPair n)-2*Real.log (B (pell n).2 (pell n).1:ℝ)| ≤ C0 := by
    simpa [pellPair,pell_A] using h0' (pellPair n)
  have hep (n : ℕ) : |e (pellPair n)-14/9*Real.log (B (pell n).2 (pell n).1:ℝ)| ≤ Ce := by
    simpa [pellPair,pell_A] using he (pellPair n)
  have hpell := pell_endpoints hHp h0p (fun n => h1 (pellPair n)) hep
  constructor
  · exact limsup_endpoint (c := 1/4) (C := CH+C0/4) hD0 (fun z => by have h := (hcp z).1; linarith) pell_cofinal hpell.1
  · exact limsup_endpoint (c := 7/9) (C := Ce+7/9*(C0+C1)) hD (fun z => by have h := hub z; linarith) pell_cofinal hpell.2.1
end ArithCoh.Parshin.Transition
