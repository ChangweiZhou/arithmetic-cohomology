module
public import RequestProject.Parshin.Evaluation
public import RequestProject.Parshin.Multipoint
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination

/-! # Four-model lattice intersection and exact cokernel accounting

Adjunction and birational duality identify the geometric model lattices with
the coordinate conditions below. The intersection itself is calculated here,
not supplied as a geometric input. Smith normal form and valuation additivity
are the standard inputs to the separate accounting lemma.
-/
set_option autoImplicit false

@[expose] public section
open scoped BigOperators
namespace ArithCoh.Parshin

section Ring
variable {R : Type*} [CommRing R]

/-- Pairwise coprimality descends from the squares of the chosen roots. -/
theorem roots_coprime {q r a b : R} (hq : q^2 = a) (hr : r^2 = b)
    (hab : IsCoprime a b) : IsCoprime q r := by
  apply (IsCoprime.pow_iff (show 0 < (2:ℕ) by decide) (show 0 < (2:ℕ) by decide)).mp
  simpa only [hq, hr] using hab

/-- The fourth model's congruence, rewritten using the Bezout coefficient. -/
theorem fourth_model_congruence {a h q r₀ r₁ : R} (hinv : q ∣ a*h-1) :
    q ∣ r₀+a*r₁ ↔ q ∣ r₁+h*r₀ := by
  obtain ⟨z, hz⟩ := hinv
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨h*w-z*r₁, ?_⟩
    calc r₁+h*r₀ = h*(r₀+a*r₁)-(a*h-1)*r₁ := by ring
         _ = q*(h*w-z*r₁) := by rw [hw, hz]; ring
  · rintro ⟨w, hw⟩
    refine ⟨a*w-z*r₀, ?_⟩
    calc r₀+a*r₁ = a*(r₁+h*r₀)-(a*h-1)*r₀ := by ring
         _ = q*(a*w-z*r₀) := by rw [hw, hz]; ring

/-- Actual equality of the intersection with the span of the displayed basis.
The third coordinate is free. No intersection-index conclusion is assumed. -/
theorem four_model_intersection {qa qb qc a h r₀ r₁ r₂ : R}
    (hab : IsCoprime qa qb) (hinv : qc ∣ a*h-1) :
    (qa ∣ r₀ ∧ qb ∣ r₀ ∧ qc ∣ r₀+a*r₁) ↔
      ∃ u v w : R, r₀ = qa*qb*u ∧ r₁ = -h*qa*qb*u+qc*v ∧ r₂ = w := by
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    obtain ⟨u, hu⟩ := hab.mul_dvd h₀ h₁
    obtain ⟨v, hv⟩ := (fourth_model_congruence hinv).mp h₂
    refine ⟨u, v, r₂, hu, ?_, rfl⟩
    calc r₁ = -h*r₀+(r₁+h*r₀) := by ring
         _ = -h*qa*qb*u+qc*v := by rw [hv, hu]; ring
  · rintro ⟨u, v, w, h₀, h₁, h₂⟩
    refine ⟨?_, ?_, (fourth_model_congruence hinv).mpr ?_⟩
    · exact ⟨qb*u, by rw [h₀]; ring⟩
    · exact ⟨qa*u, by rw [h₀]; ring⟩
    · exact ⟨v, by rw [h₀, h₁]; ring⟩

def intersectionMatrix (qa qb qc h : R) : Matrix (Fin 3) (Fin 3) R :=
  !![qa*qb, 0, 0; -h*qa*qb, qc, 0; 0, 0, 1]

theorem intersectionMatrix_det (qa qb qc h : R) :
    (intersectionMatrix qa qb qc h).det = qa*qb*qc := by
  simp [intersectionMatrix, Matrix.det_fin_three]

/-- The displayed spanning vectors have unique coordinates over a domain;
thus the determinant calculation is for a basis, not merely generators. -/
theorem intersection_coordinates_unique [NoZeroDivisors R]
    {qa qb qc h u v w u' v' w' : R}
    (hqa : qa ≠ 0) (hqb : qb ≠ 0) (hqc : qc ≠ 0)
    (h₀ : qa*qb*u = qa*qb*u')
    (h₁ : -h*qa*qb*u+qc*v = -h*qa*qb*u'+qc*v') (h₂ : w = w') :
    u = u' ∧ v = v' ∧ w = w' := by
  have hu : u = u' := mul_left_cancel₀ (mul_ne_zero hqa hqb) h₀
  rw [hu] at h₁
  exact ⟨hu, mul_left_cancel₀ hqc (add_left_cancel h₁), h₂⟩

theorem bezout_root_congruence {qc c a h : R}
    (hroot : qc^2 = c) (hBezout : c ∣ a*h-1) : qc ∣ a*h-1 := by
  apply dvd_trans _ hBezout
  exact ⟨qc, by rw [← hroot]; ring⟩

/-- The three additional integral curve equations, without fractions. -/
theorem model_a (a b u : R) :
    (a*u)*(a*u-a)*(a*u+b) = a^2*(u*(u-1)*(a*u+b)) := by ring

theorem model_b (a b u : R) :
    (-b*u)*(-b*u-a)*(-b*u+b) = b^2*(u*(1-u)*(b*u+a)) := by ring

theorem model_c (a b c u : R) (hc : c = a+b) :
    (a+c*u)*(c*u)*(a+c*u+b) = c^2*(u*(u+1)*(a+c*u)) := by
  rw [hc]; ring
end Ring

/-- Local valuation bookkeeping from bt=fα and Smith length.
The hypotheses are the additive valuation rule and Smith length, rather than
an assumed global cokernel saving. -/
theorem local_cokernel_identity {b t f α length : ℝ}
    (hvaluation : b+t = f+α) (hSmith : t = length) :
    α-length = b-f := by linarith

/-- Summation and normalization of the local identity. -/
theorem global_cokernel_identity {ι : Type*} [Fintype ι]
    (b t f α weight : ι → ℝ) (d : ℝ)
    (hvaluation : ∀ i, b i+t i = f i+α i) :
    (∑ i, α i*weight i)/d - (∑ i, t i*weight i)/d =
      (∑ i, b i*weight i)/d - (∑ i, f i*weight i)/d := by
  have hlocal : ∀ i, (α i-t i)*weight i = (b i-f i)*weight i := by
    intro i
    congr 1
    linarith [hvaluation i]
  have hs := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hlocal i)
  simp_rw [sub_mul] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
  rw [← sub_div, ← sub_div, hs]
end ArithCoh.Parshin
