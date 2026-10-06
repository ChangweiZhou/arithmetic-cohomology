module
public import RequestProject.Parshin.Horikawa.Closing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Horikawa
open ArithCoh.Parshin.Atlas

/-- Continuity and nonvanishing on the specified compact smooth locus
supply a uniform intrinsic bound. No boundary metric extension is assumed. -/
theorem compact_phi_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {δ norm : X → ℝ} (hδ : Continuous δ) (hn : Continuous norm)
    (hpos : ∀ x, 0 < norm x) : ∃ C : ℝ, ∀ x, |phi (δ x) (Real.log (norm x))| ≤ C := by
  apply compact_remainder_bound
  unfold phi
  exact (continuous_const.sub hδ).sub (continuous_const.mul (hn.log (fun x => (hpos x).ne')))

theorem compact_exact {X : Type*} {e δ0 δ1 hyp Φ : X → ℝ} {C : ℝ}
    (he : ∀ x, e x = 1/3*δ0 x+3*δ1 x+4/3*hyp x+Φ x)
    (hΦ : ∀ x, |Φ x| ≤ C) :
    ∀ x, |e x-1/3*δ0 x-3*δ1 x-4/3*hyp x| ≤ C := by
  intro x
  have hh : e x-1/3*δ0 x-3*δ1 x-4/3*hyp x = Φ x := by rw [he x]; ring
  rw [hh]; exact hΦ x

theorem bounded_hyperelliptic {e Δ δ0 δ1 hyp Φ B C : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+Φ) (hΔ : Δ = δ0+δ1)
    (h0 : 0 ≤ δ0) (hB : hyp ≤ B) (hΦ : |Φ| ≤ C) :
    e ≤ 3*Δ+C+4/3*B := by have hp := (abs_le.mp hΦ).2; linarith

theorem bounded_horikawa {e Δ I Φ B C : ℝ}
    (he : e = 1/3*Δ+4/3*I+Φ) (hB : I ≤ B) (hΦ : |Φ| ≤ C) :
    e ≤ 1/3*Δ+C+4/3*B := by have hp := (abs_le.mp hΦ).2; linarith

theorem nonseparating_bound {e Δ δ0 δ1 hyp Φ B C : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+Φ) (hΔ : Δ = δ0+δ1)
    (h1 : δ1 = 0) (hB : hyp ≤ B) (hΦ : |Φ| ≤ C) :
    e ≤ 1/3*Δ+C+4/3*B := by have hp := (abs_le.mp hΦ).2; linarith

/-- This is an equivalence of remaining arithmetic targets on a compact
archimedean locus. Neither of the two global upper bounds is proved here. -/
theorem coefficient_three_iff_balance {X : Type*} {e Δ δ0 hyp Φ : X → ℝ} {C : ℝ}
    (hdeficit : ∀ x, e x-3*Δ x = 4/3*(hyp x-2*δ0 x)+Φ x)
    (hΦ : ∀ x, |Φ x| ≤ C) :
    (∃ K : ℝ, ∀ x, e x ≤ 3*Δ x+K) ↔
      (∃ B : ℝ, ∀ x, hyp x-2*δ0 x ≤ B) := by
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨3/4*(K+C),?_⟩
    intro x
    have hd := hdeficit x; have hk := hK x; have hp := (abs_le.mp (hΦ x)).1
    linarith
  · rintro ⟨B,hB⟩
    refine ⟨4/3*B+C,?_⟩
    intro x
    have hd := hdeficit x; have hb := hB x; have hp := (abs_le.mp (hΦ x)).2
    linarith
end ArithCoh.Parshin.Horikawa
