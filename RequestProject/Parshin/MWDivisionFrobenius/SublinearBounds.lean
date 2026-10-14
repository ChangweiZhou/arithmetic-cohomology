import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Error
variable {X : Type*}
def UpperSmall (H E : X → ℝ) : Prop := ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ x, E x ≤ ε*H x+C
def Small (H E : X → ℝ) : Prop := UpperSmall H (fun x => |E x|)

theorem small_upper {H E : X → ℝ} (h : Small H E) : UpperSmall H E := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  exact ⟨C,fun x => (le_abs_self _).trans (hC x)⟩
theorem small_of_nonneg {H E : X → ℝ} (h : UpperSmall H E) (hE : ∀ x, 0 ≤ E x) : Small H E := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  exact ⟨C,fun x => by simpa only [abs_of_nonneg (hE x)] using hC x⟩

theorem upper_add {H E F : X → ℝ} (hE : UpperSmall H E) (hF : UpperSmall H F) :
    UpperSmall H (fun x => E x+F x) := by
  intro ε hε
  obtain ⟨C,hC⟩ := hE (ε/2) (by linarith)
  obtain ⟨D,hD⟩ := hF (ε/2) (by linarith)
  exact ⟨C+D,fun x => by have := hC x; have := hD x; linarith⟩

theorem upper_scale {H E : X → ℝ} (hH : ∀ x, 0 ≤ H x) (hE : UpperSmall H E)
    (a : ℝ) (ha : 0 ≤ a) : UpperSmall H (fun x => a*E x) := by
  intro ε hε
  obtain ⟨C,hC⟩ := hE (ε/(a+1)) (by positivity)
  refine ⟨a*C,fun x => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hC x) ha
  have hcoef : a*(ε/(a+1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<a+1)).mpr
    nlinarith
  have hc := mul_le_mul_of_nonneg_right hcoef (hH x)
  nlinarith

theorem upper_of_dominated {H E F : X → ℝ} (h : UpperSmall H E)
    (hdom : ∀ x, F x ≤ E x) : UpperSmall H F := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  exact ⟨C,fun x => (hdom x).trans (hC x)⟩

theorem upper_const (H : X → ℝ) (hH : ∀ x, 0 ≤ H x) (c : ℝ) : UpperSmall H (fun _ => c) := by
  intro ε hε
  refine ⟨c,fun x => ?_⟩
  nlinarith [hH x]

theorem small_linear_combination {H E F : X → ℝ} (hH : ∀ x, 0 ≤ H x)
    (hE : Small H E) (hF : Small H F) (a b : ℝ) : Small H (fun x => a*E x+b*F x) := by
  apply upper_of_dominated (upper_add (upper_scale hH hE |a| (abs_nonneg a)) (upper_scale hH hF |b| (abs_nonneg b)))
  intro x
  exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul])

theorem small_of_domination {H proximity E : X → ℝ} (hH : ∀ x, 0 ≤ H x)
    (hprox : UpperSmall H proximity) (a c : ℝ) (ha : 0 ≤ a)
    (hbound : ∀ x, |E x| ≤ a*proximity x+c) : Small H E :=
  upper_of_dominated (upper_add (upper_scale hH hprox a ha) (upper_const H hH c)) hbound

/-- The quantified constant bound really gives little-o on every filter
where the parameter height tends to infinity. -/
theorem littleO {H E : X → ℝ} (hH : ∀ x, 0 ≤ H x) (h : Small H E)
    {l : Filter X} (hlim : Filter.Tendsto H l Filter.atTop) : Asymptotics.IsLittleO l E H := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  obtain ⟨C,hC⟩ := h (ε/2) (by linarith)
  have he := hlim.eventually_ge_atTop (2*C/ε)
  filter_upwards [he] with x hx
  have hc : C ≤ (ε/2)*H x := by
    have hh := (div_le_iff₀ hε).mp hx
    linarith
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hH x)] using (show |E x| ≤ ε*H x by have := hC x; linarith)
end ArithCoh.Parshin.MWDivisionFrobenius.Error
