module
public import RequestProject.Parshin.Tangential.Finite
public import RequestProject.Parshin.Tangential.Closing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Tangential

/-- The proper-model comparison data contain only local trait discrepancies.
The global relative estimate, including its denominator offset, is deduced. -/
theorem band_estimates {W : Type*} (z : BandPair)
    (contact : HorizontalData W z.u (G z.m z.n))
    (boundary : HorizontalData W ((P z.u z.v z.m z.n)^2) (G z.m z.n))
    (separating : HorizontalData W 1 (G z.m z.n))
    {e Φ rΦ CΦ : ℝ}
    (he : e = 1/3*boundary.mass+3*separating.mass+4/3*contact.mass+Φ)
    (hm : Φ = 4/3*(Real.log (z.v:ℝ)-Real.log |(z.u:ℝ)|)+rΦ)
    (hr : |rΦ| ≤ CΦ) :
    |e-1/2*(boundary.mass+separating.mass)+2/3*Real.log (z.n:ℝ)| ≤
      (boundary.horizontal/6+5/2*separating.horizontal+4/3*contact.horizontal)*
        Real.log |(G z.m z.n:ℝ)|+
      (boundary.budget/6+5/2*separating.budget+4/3*contact.budget+CΦ+Real.log 2/3) ∧
    contact.mass+Real.log |((z.u:ℝ)/(z.v:ℝ))|⁻¹ ≤
      boundary.mass/8+(contact.horizontal+boundary.horizontal/8)*Real.log |(G z.m z.n:ℝ)|+
        contact.budget+boundary.budget/8+Real.log 2/4-Real.log (z.n:ℝ)/2 := by
  let Q := Real.log (shape ((z.u:ℝ)/(z.v:ℝ)) ((z.m:ℝ)/(z.n:ℝ)))
  let rH := contact.mass-Real.log |(z.u:ℝ)|
  let r0 := boundary.mass-(8*Real.log (z.v:ℝ)+4*Real.log (z.n:ℝ)+2*Q)
  have hH : |rH| ≤ contact.horizontal*Real.log |(G z.m z.n:ℝ)|+contact.budget :=
    horizontal_comparison contact
  have h0 : |r0| ≤ boundary.horizontal*Real.log |(G z.m z.n:ℝ)|+boundary.budget := by
    simpa only [boundary_pair_log z.v_pos z.n_pos z.normal_band z.tangent_band] using horizontal_comparison boundary
  have h1 : |separating.mass| ≤ separating.horizontal*Real.log |(G z.m z.n:ℝ)|+separating.budget := by
    simpa using horizontal_comparison separating
  have hQ : |Q| ≤ Real.log 2 := shape_log_bound z.normal_band z.tangent_band
  have hc := exact_relative he rfl (show contact.mass = Real.log |(z.u:ℝ)|+rH by dsimp [rH]; ring)
    (show boundary.mass = 8*Real.log (z.v:ℝ)+4*Real.log (z.n:ℝ)+2*Q+r0 by dsimp [r0]; ring) rfl hm
  refine ⟨relative_budget hc hQ hH h0 h1 hr, ?_⟩
  have hl := (normal_proximity z.u_ne z.v_pos z.normal_band).1
  have ht := exact_contact (show contact.mass = Real.log |(z.u:ℝ)|+rH by dsimp [rH]; ring)
    (show boundary.mass = 8*Real.log (z.v:ℝ)+4*Real.log (z.n:ℝ)+2*Q+r0 by dsimp [r0]; ring)
  rw [← hl] at ht
  convert coupled_contact_budget ht hQ hH h0 using 1 <;> ring

/-- Absorbing the explicitly identified degree-three tangential cost produces
an upper bound with h(a)=log n; it does not produce an absolute O(1) bound. -/
theorem band_height_estimate {W : Type*} (z : BandPair)
    (contact : HorizontalData W z.u (G z.m z.n))
    (boundary : HorizontalData W ((P z.u z.v z.m z.n)^2) (G z.m z.n))
    (separating : HorizontalData W 1 (G z.m z.n))
    {e Φ rΦ CΦ : ℝ}
    (he : e = 1/3*boundary.mass+3*separating.mass+4/3*contact.mass+Φ)
    (hm : Φ = 4/3*(Real.log (z.v:ℝ)-Real.log |(z.u:ℝ)|)+rΦ)
    (hr : |rΦ| ≤ CΦ) :
    let K := boundary.horizontal/6+5/2*separating.horizontal+4/3*contact.horizontal
    let C := boundary.budget/6+5/2*separating.budget+4/3*contact.budget+CΦ+Real.log 2/3
    e ≤ 1/2*(boundary.mass+separating.mass)+3*K*Real.log (z.n:ℝ)+(C+K*Real.log 4) := by
  dsimp only
  have hN : 0 ≤ Real.log (z.n:ℝ) := Real.log_nonneg (by exact_mod_cast z.n_pos)
  have hK : 0 ≤ boundary.horizontal/6+5/2*separating.horizontal+4/3*contact.horizontal := by
    have hb := boundary.horizontal_nonneg
    have hs := separating.horizontal_nonneg
    have hc := contact.horizontal_nonneg
    positivity
  exact height_cost_upper hN hK (cost_log z.n_pos z.tangent_band).2.2
    (band_estimates z contact boundary separating he hm hr).1

/-- One compact smooth metric chart and common horizontal/vertical model
budgets yield constants independent of both primitive rational parameters. -/
theorem uniform_band {W X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (point : BandPair → X) (δ res gram : X → ℝ)
    (hδ : Continuous δ) (hres : Continuous res) (hgram : Continuous gram)
    (hrn : ∀ x, res x ≠ 0) (hgp : ∀ x, 0 < gram x)
    (contact : (z : BandPair) → HorizontalData W z.u (G z.m z.n))
    (boundary : (z : BandPair) → HorizontalData W ((P z.u z.v z.m z.n)^2) (G z.m z.n))
    (separating : (z : BandPair) → HorizontalData W 1 (G z.m z.n))
    (e Φ : BandPair → ℝ) (cH c0 c1 CH C0 C1 : ℝ)
    (hH : ∀ z, (contact z).horizontal ≤ cH ∧ (contact z).budget ≤ CH)
    (h0 : ∀ z, (boundary z).horizontal ≤ c0 ∧ (boundary z).budget ≤ C0)
    (h1 : ∀ z, (separating z).horizontal ≤ c1 ∧ (separating z).budget ≤ C1)
    (he : ∀ z, e z = 1/3*(boundary z).mass+3*(separating z).mass+4/3*(contact z).mass+Φ z)
    (hm : ∀ z, Φ z = 4/3*(Real.log (z.v:ℝ)-Real.log |(z.u:ℝ)|)+
      corrected (δ (point z)) (res (point z)) (Real.log (gram (point z)))) :
    ∃ C : ℝ, ∀ z,
      |e z-1/2*((boundary z).mass+(separating z).mass)+2/3*Real.log (z.n:ℝ)| ≤
        (c0/6+5/2*c1+4/3*cH)*Real.log |(G z.m z.n:ℝ)|+C := by
  obtain ⟨_,CΦ,hCΦ⟩ := compact_corrected hδ hres hgram hrn hgp
  refine ⟨C0/6+5/2*C1+4/3*CH+CΦ+Real.log 2/3,?_⟩
  intro z
  have hb := (band_estimates z (contact z) (boundary z) (separating z) (he z) (hm z) (hCΦ (point z))).1
  have hN : 0 ≤ Real.log (z.n:ℝ) := Real.log_nonneg (by exact_mod_cast z.n_pos)
  have hE : 0 ≤ Real.log |(G z.m z.n:ℝ)| := by
    have hc := (cost_log z.n_pos z.tangent_band).2.1
    have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    linarith
  have hcoef : (boundary z).horizontal/6+5/2*(separating z).horizontal+4/3*(contact z).horizontal ≤
      c0/6+5/2*c1+4/3*cH := by linarith [(h0 z).1,(h1 z).1,(hH z).1]
  have hmul := mul_le_mul_of_nonneg_right hcoef hE
  linarith [(h0 z).2,(h1 z).2,(hH z).2]

end ArithCoh.Parshin.Tangential
