import RequestProject.Parshin.IntrinsicDescent.InertiaObstruction
import RequestProject.Parshin.AbsoluteBudgetCorestriction.NormParity
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.Ramification

theorem even_completion_sum {W : Type*} (s : Finset W) (e f d : W → ℕ) (r : ℕ)
    (he : ∀ w ∈ s, 0<e w ∧ Even (e w))
    (hd : ∀ w ∈ s, e w-1 ≤ d w)
    (hdegree : ∑ w ∈ s, e w*f w=r) :
    (r:ℝ)/2 ≤ ∑ w ∈ s, (f w:ℝ)*(d w:ℝ) := by
  have hlocal : ∀ w ∈ s, (f w:ℝ)*(e w:ℝ)/2 ≤ (f w:ℝ)*(d w:ℝ) := by
    intro w hw
    have hh := Inertia.even_different_mass (e w) (d w) (he w hw).1 (he w hw).2 (hd w hw)
    have hf : (0:ℝ) ≤ f w := by positivity
    nlinarith
  have hs := Finset.sum_le_sum hlocal
  have hc : (∑ w ∈ s, (f w:ℝ)*(e w:ℝ))=(r:ℝ) := by
    exact_mod_cast (show (∑ w ∈ s, f w*e w)=r by simpa [mul_comm] using hdegree)
  simpa only [← Finset.sum_div,hc] using hs

/-- Relative degree r cancels in the normalized cost. No inclusion of the
particular quadratic reconstruction field is a premise. -/
theorem intrinsic_prime_cost {P W : Type*} (oddPlaces : Finset P)
    (above : P → Finset W) (fbase : P → ℕ) (e f d : P → W → ℕ) (r : ℕ)
    (hr : 0<r) (hmass : 2 ≤ ∑ P ∈ oddPlaces, fbase P)
    (he : ∀ P ∈ oddPlaces, ∀ w ∈ above P, 0<e P w ∧ Even (e P w))
    (hd : ∀ P ∈ oddPlaces, ∀ w ∈ above P, e P w-1 ≤ d P w)
    (hdegree : ∀ P ∈ oddPlaces, ∑ w ∈ above P, e P w*f P w=r) :
    (1/24:ℝ) ≤
      (∑ P ∈ oddPlaces, (fbase P:ℝ)*(∑ w ∈ above P, (f P w:ℝ)*(d P w:ℝ)))/(24*(r:ℝ)) := by
  have hlocal : ∀ P ∈ oddPlaces,
      (fbase P:ℝ)*(r:ℝ)/2 ≤ (fbase P:ℝ)*(∑ w ∈ above P, (f P w:ℝ)*(d P w:ℝ)) := by
    intro P hP
    have hh := even_completion_sum (above P) (e P) (f P) (d P) r (he P hP) (hd P hP) (hdegree P hP)
    have hf : (0:ℝ) ≤ fbase P := by positivity
    nlinarith
  have hs := Finset.sum_le_sum hlocal
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hm : (2:ℝ) ≤ ∑ P ∈ oddPlaces, (fbase P:ℝ) := by exact_mod_cast hmass
  rw [← Finset.sum_div,← Finset.sum_mul] at hs
  apply (le_div_iff₀ (by positivity : (0:ℝ)<24*(r:ℝ))).mpr
  nlinarith
end ArithCoh.Parshin.IntrinsicDescent.Ramification
