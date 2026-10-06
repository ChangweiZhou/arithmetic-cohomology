module
public import RequestProject.Parshin.Atlas.Regions
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
inductive Chart | core | finiteNode | infinity

/-- Three kinds of region, representing the seven nodes, infinity and the core.
Only their exact local expansions, not final bounds, are stored. -/
structure AtlasData (S : Type*) where
  chart : S → Chart
  V : S → ℝ
  L : S → ℝ
  Δ : S → ℝ
  e : S → ℝ
  J : S → ℝ
  rD : S → ℝ
  re : S → ℝ
  D : ℝ
  E : ℝ
  Δ_nonneg : ∀ x, 0 ≤ Δ x
  J_nonneg : ∀ x, 0 ≤ J x
  V_nonneg : ∀ x, 0 ≤ V x
  errorD : ∀ x, |rD x| ≤ D
  errore : ∀ x, |re x| ≤ E
  discriminant : ∀ x, Δ x = match chart x with
    | .core => 27*V x+rD x
    | .finiteNode => 27*V x-L x+rD x
    | .infinity => 27*V x+21*L x+rD x
  intersection : ∀ x, e x+12*J x = match chart x with
    | .core => 9*V x+re x
    | .finiteNode => 9*V x-2/9*L x+re x
    | .infinity => 9*V x+43/6*L x+re x

def atlasConstant {S : Type*} (a : AtlasData S) (μ B : ℝ) :=
  max (1/3*a.D+a.E)
    (max (3/(27-μ)*B+finiteSlope μ*a.D+a.E) (43/126*a.D+a.E))

theorem atlas_bound {S : Type*} (a : AtlasData S) {μ B c : ℝ}
    (hμ : μ < 27) (hs : 0 ≤ finiteSlope μ)
    (hcore : (1/3:ℝ) ≤ c) (hinfty : (43/126:ℝ) ≤ c) (hfinite : finiteSlope μ ≤ c)
    (hbudget : ∀ x, a.chart x = .finiteNode → a.L x ≤ μ*a.V x+B) :
    ∀ x, a.e x ≤ c*a.Δ x+atlasConstant a μ B := by
  intro x
  have hd := a.discriminant x
  have he := a.intersection x
  have hj := a.J_nonneg x
  have hΔ := a.Δ_nonneg x
  have herrD := a.errorD x
  have herre := a.errore x
  have h0 := le_max_left (1/3*a.D+a.E)
    (max (3/(27-μ)*B+finiteSlope μ*a.D+a.E) (43/126*a.D+a.E))
  have h1 := (le_max_left (3/(27-μ)*B+finiteSlope μ*a.D+a.E)
    (43/126*a.D+a.E)).trans (le_max_right (1/3*a.D+a.E) (max _ _))
  have h2 := (le_max_right (3/(27-μ)*B+finiteSlope μ*a.D+a.E)
    (43/126*a.D+a.E)).trans (le_max_right (1/3*a.D+a.E) (max _ _))
  change _ ≤ c*a.Δ x+max _ (max _ _)
  cases hc : a.chart x with
  | core =>
    rw [hc] at hd he
    have h := core_region hd he herrD herre
    have hm := mul_le_mul_of_nonneg_right hcore hΔ
    linarith
  | finiteNode =>
    rw [hc] at hd he
    have h := finite_region hμ hs hd he (hbudget x hc) herrD herre
    have hm := mul_le_mul_of_nonneg_right hfinite hΔ
    linarith
  | infinity =>
    rw [hc] at hd he
    have h := infinity_region hd he herrD herre
    have hm := mul_le_mul_of_nonneg_right hinfty hΔ
    have hV := a.V_nonneg x
    linarith

theorem complete_elementary {S : Type*} (a : AtlasData S) (B : ℝ)
    (hbudget : ∀ x, a.chart x = .finiteNode → a.L x ≤ 21*a.V x+B) :
    ∃ K : ℝ, ∀ x, a.e x ≤ 13/18*a.Δ x+K := by
  refine ⟨atlasConstant a 21 B,?_⟩
  exact atlas_bound a (by norm_num) (by norm_num [finiteSlope])
    (by norm_num) (by norm_num) (by norm_num [finiteSlope]) hbudget

/-- Optional Roth input is the proximity budget for each positive exponent.
It is not part of the elementary theorem. -/
theorem complete_roth {S : Type*} (a : AtlasData S)
    (hRoth : ∀ η : ℝ, 0 < η → ∃ B : ℝ, ∀ x,
      a.chart x = .finiteNode → a.L x ≤ (2+η)*a.V x+B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ x, a.e x ≤ (77/225+ε)*a.Δ x+K := by
  rcases choose_roth_exponent hε with ⟨η,hη,hη1,hs⟩
  rcases hRoth η hη with ⟨B,hB⟩
  refine ⟨atlasConstant a (2+η) B,?_⟩
  apply atlas_bound a (by linarith) _ (by linarith) (by linarith) hs.le hB
  unfold finiteSlope
  apply div_nonneg <;> linarith
theorem atlas_discriminant_lower {S : Type*} (a : AtlasData S)
    (H cH : S → ℝ) (B T : ℝ)
    (hbudget : ∀ x, a.chart x = .finiteNode → a.L x ≤ 21*a.V x+B)
    (hL : ∀ x, a.chart x = .infinity → 0 ≤ a.L x)
    (herror : ∀ x, |cH x| ≤ T)
    (hH : ∀ x, H x = match a.chart x with
      | .infinity => a.V x+a.L x+cH x
      | _ => a.V x+cH x) :
    ∃ K : ℝ, ∀ x, 6*H x-K ≤ a.Δ x := by
  refine ⟨max (B+a.D+6*T) (a.D+6*T),?_⟩
  intro x
  have hd := a.discriminant x
  have hh := hH x
  have hmax1 := le_max_left (B+a.D+6*T) (a.D+6*T)
  have hmax2 := le_max_right (B+a.D+6*T) (a.D+6*T)
  cases hc : a.chart x with
  | core =>
    rw [hc] at hd hh
    have h := core_region_proper (a.V_nonneg x) hd hh (a.errorD x) (herror x)
    linarith
  | finiteNode =>
    rw [hc] at hd hh
    have h := finite_region_proper hd hh (hbudget x hc) (a.errorD x) (herror x)
    linarith
  | infinity =>
    rw [hc] at hd hh
    have h := infinity_region_proper (a.V_nonneg x) (hL x hc) hd hh (a.errorD x) (herror x)
    linarith
end ArithCoh.Parshin.Atlas
