module
public import RequestProject.Parshin.K4Pencil.Height
public import RequestProject.Parshin.K4Pencil.Finite
public import RequestProject.Parshin.K4Pencil.BadSupport
public import RequestProject.Parshin.Multipoint
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
open Filter
namespace ArithCoh.Parshin.K4Pencil

def progressionConstant : ℝ :=
  12/7*(46*Real.log 2+8*Real.log 3-Real.log 10)-6*Real.log (2*Real.pi)

theorem noether_closing {n h e Δ δ J E : ℝ}
    (hN : noether 3 h e Δ δ)
    (hH : h ≤ 3*Real.log n-3/2*Real.log (Real.log n)-3/2*Real.log (2*Real.pi)-J)
    (hD : 21*Real.log n+Real.log 10-E ≤ Δ) :
    e ≤ 5/7*Δ-δ-18*Real.log (Real.log n)-12*J+12/7*E-
      12/7*Real.log 10-6*Real.log (2*Real.pi) := by
  unfold noether at hN
  linarith

theorem pencil_bound {S : Finset ℕ} {n : ℤ} {h e Δ δ J : ℝ}
    {localMass : ℕ → ℝ} {l : Fin 6 → ℝ}
    {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (hn : 1024 ≤ n) (hN : noether 3 h e Δ δ)
    (hl : ∀ i, Real.log (n:ℝ)/2 ≤ l i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef)
    (hh : h = 3*Real.log (n:ℝ)-J-1/2*Real.log (collarGram l A+E).det.re)
    (hS : ∀ p ∈ S, p.Prime)
    (hlocal : ∀ p ∈ finiteSupport S n \ S,
      (padicValInt p (D n):ℝ)*Real.log p ≤ localMass p)
    (hglobal : (∑ p ∈ finiteSupport S n \ S, localMass p) ≤ Δ) :
    e ≤ 5/7*Δ-δ-18*Real.log (Real.log (n:ℝ))-12*J+12/7*exceptionalCost S n-
      12/7*Real.log 10-6*Real.log (2*Real.pi) := by
  have hnR : (1:ℝ) < n := by exact_mod_cast (show (1:ℤ) < n by omega)
  exact noether_closing hN (height_from_gram hnR hl hA hE hh)
    (discriminant_growth hn hS hlocal hglobal)

theorem progression_bound {S : Finset ℕ} {n : ℤ} {h e Δ δ J : ℝ}
    (hS : ∀ p ∈ S, p.Prime) (hdiv : ∀ p ∈ S, (p:ℤ) ∣ B)
    (h₂ : 2 ∈ S) (h₃ : 3 ∈ S) (hn : M ∣ n)
    (hbound : e ≤ 5/7*Δ-δ-18*Real.log (Real.log (n:ℝ))-12*J+
      12/7*exceptionalCost S n-12/7*Real.log 10-6*Real.log (2*Real.pi)) :
    e ≤ 5/7*Δ-δ-18*Real.log (Real.log (n:ℝ))-12*J+progressionConstant := by
  rw [exceptionalCost_congruence hS hdiv h₂ h₃ hn] at hbound
  unfold progressionConstant
  linarith

/-- Plumbing supplies the six width ratios and the residue-frame limit.
The eventual half-width and determinant estimates are deductions. -/
theorem eventual_period_bounds {l : ℝ → Fin 6 → ℝ}
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hl : ∀ i, Tendsto (fun n => l n i/Real.log n) atTop (nhds 1))
    (hA : Tendsto (fun n => Complex.normSq (A n).det) atTop (nhds 1)) :
    ∀ᶠ n in atTop, (∀ i, Real.log n/2 ≤ l n i) ∧ 1/2 ≤ Complex.normSq (A n).det := by
  have hw : ∀ᶠ n in atTop, ∀ i, (1/2:ℝ) < l n i/Real.log n := by
    apply Filter.eventually_all.mpr
    intro i
    exact (hl i).eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  have ha : ∀ᶠ n in atTop, (1/2:ℝ) < Complex.normSq (A n).det :=
    hA.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ) < 1))
  filter_upwards [hw,ha,eventually_gt_atTop (1:ℝ)] with n hn hA hn1
  refine ⟨?_,hA.le⟩
  intro i
  have hlog := Real.log_pos hn1
  have ht := (lt_div_iff₀ hlog).mp (hn i)
  linarith

/-- An analytic threshold is existential. It is not asserted to be 1024. -/
theorem exists_analytic_threshold {l : ℝ → Fin 6 → ℝ}
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hl : ∀ i, Tendsto (fun n => l n i/Real.log n) atTop (nhds 1))
    (hA : Tendsto (fun n => Complex.normSq (A n).det) atTop (nhds 1)) :
    ∃ N : ℝ, 1024 ≤ N ∧ ∀ n, N ≤ n →
      (∀ i, Real.log n/2 ≤ l n i) ∧ 1/2 ≤ Complex.normSq (A n).det := by
  rcases Filter.eventually_atTop.mp (eventual_period_bounds hl hA) with ⟨N,hN⟩
  exact ⟨max 1024 N,le_max_left _ _,fun n hn => hN n ((le_max_right _ _).trans hn)⟩

def idealPenalty (d : ℕ) (I : ℝ) := Real.log I/(d:ℝ)

theorem idealPenalty_nonnegative {d : ℕ} {I : ℝ} (hd : 0 < d) (hI : 1 ≤ I) :
    0 ≤ idealPenalty d I := by
  unfold idealPenalty
  apply div_nonneg (Real.log_nonneg hI)
  exact_mod_cast hd.le

theorem finite_degree_scaling {n I F : ℝ} {d : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (hF : F = (Real.log (n^(3*d))-Real.log I)/(d:ℝ)) :
    F = 3*Real.log n-idealPenalty d I := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  rw [hF,Real.log_pow]
  unfold idealPenalty
  push_cast
  field_simp
  <;> ring

def witnessCost (n J : ℝ) :=
  3*Real.log n-3/2*Real.log (Real.log n)-3/2*Real.log 2-J

theorem witness_height {n h J : ℝ}
    (hh : h ≤ 3*Real.log n-3/2*Real.log (Real.log n)-3/2*Real.log (2*Real.pi)-J) :
    h ≤ witnessCost n J-3/2*Real.log Real.pi := by
  rw [log_two_pi] at hh
  unfold witnessCost
  linarith

theorem witness_absorption {n J Δ E : ℝ}
    (hD : 21*Real.log n+Real.log 10-E ≤ Δ) :
    witnessCost n J ≤ Δ/7+E/7-3/2*Real.log (Real.log n)-3/2*Real.log 2-
      Real.log 10/7-J := by
  unfold witnessCost
  linarith

/-- The numerical theorem holds eventually from period limits, local
thickness inequalities, the integral height identity and numerical Noether.
These geometric inputs are explicit and contain neither final bound. -/
theorem exists_pencil_threshold
    {S : Finset ℕ} {l : ℝ → Fin 6 → ℝ}
    {A E : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {h e Δ δ J : ℤ → ℝ} {localMass : ℤ → ℕ → ℝ} {Ngeom : ℝ}
    (hl : ∀ i, Tendsto (fun n => l n i/Real.log n) atTop (nhds 1))
    (hA : Tendsto (fun n => Complex.normSq (A n).det) atTop (nhds 1))
    (hS : ∀ p ∈ S, p.Prime)
    (hN : ∀ n : ℤ, 1024 ≤ n → noether 3 (h n) (e n) (Δ n) (δ n))
    (hE : ∀ n : ℤ, Ngeom ≤ (n:ℝ) → (E n).PosSemidef)
    (hh : ∀ n : ℤ, Ngeom ≤ (n:ℝ) →
      h n = 3*Real.log (n:ℝ)-J n-1/2*Real.log (collarGram (l n) (A n)+E n).det.re)
    (hlocal : ∀ n : ℤ, 1024 ≤ n → ∀ p ∈ finiteSupport S n \ S,
      (padicValInt p (D n):ℝ)*Real.log p ≤ localMass n p)
    (hglobal : ∀ n : ℤ, 1024 ≤ n →
      (∑ p ∈ finiteSupport S n \ S, localMass n p) ≤ Δ n) :
    ∃ N : ℝ, 1024 ≤ N ∧ ∀ n : ℤ, N ≤ (n:ℝ) →
      e n ≤ 5/7*Δ n-δ n-18*Real.log (Real.log (n:ℝ))-12*J n+
        12/7*exceptionalCost S n-12/7*Real.log 10-6*Real.log (2*Real.pi) := by
  rcases exists_analytic_threshold hl hA with ⟨Na,hNa,hperiod⟩
  refine ⟨max Na Ngeom,hNa.trans (le_max_left _ _),?_⟩
  intro n hn
  have hng : Ngeom ≤ (n:ℝ) := (le_max_right _ _).trans hn
  have hna : Na ≤ (n:ℝ) := (le_max_left _ _).trans hn
  have hnI : (1024:ℤ) ≤ n := by exact_mod_cast (hNa.trans hna)
  have hper := hperiod n hna
  exact pencil_bound hnI (hN n hnI) hper.1 hper.2 (hE n hng) (hh n hng)
    hS (hlocal n hnI) (hglobal n hnI)

theorem integer_threshold_of_real {P : ℤ → Prop}
    (h : ∃ N : ℝ, 1024 ≤ N ∧ ∀ n : ℤ, N ≤ (n:ℝ) → P n) :
    ∃ N : ℤ, 1024 ≤ N ∧ ∀ n : ℤ, N ≤ n → P n := by
  rcases h with ⟨N,hN,hP⟩
  have hceil := Int.le_ceil N
  refine ⟨Int.ceil N,?_,?_⟩
  · exact_mod_cast hN.trans hceil
  · intro n hn
    exact hP n (hceil.trans (by exact_mod_cast hn))

theorem general_pencil_closing {r b n h e Δ δ E C : ℝ}
    (hr : r < 27) (hN : noether 3 h e Δ δ)
    (hH : h ≤ 3*Real.log n-b/2*Real.log (Real.log n)+C)
    (hD : (27-r)*Real.log n-E ≤ Δ) :
    e ≤ (9+r)/(27-r)*Δ-δ-6*b*Real.log (Real.log n)+
      36/(27-r)*E+12*C+12*Real.log (2*Real.pi) := by
  have hp : 0 < 27-r := by linarith
  have hd : 27-r ≠ 0 := ne_of_gt hp
  unfold noether at hN
  apply (mul_le_mul_iff_of_pos_right hp).mp
  field_simp
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hH)]
end ArithCoh.Parshin.K4Pencil
