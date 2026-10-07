import RequestProject.Parshin.PrymSeparating.BidiskSeries
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparating

def plumbingModes {d : ℕ} (c : Fin d → ℕ → ℕ → ℂ) (ε : ℝ)
    (t : ℂ) (i : Fin d) (n : ℕ) :=
  diagonalSeries (c i) (n+1) t * (ε:ℂ)^(n+1)

def centralModes {d : ℕ} (c : Fin d → ℕ → ℕ → ℂ) (ε : ℝ)
    (i : Fin d) (n : ℕ) := c i (n+1) 0 * (ε:ℂ)^(n+1)

theorem plumbing_modes_bound {d : ℕ} (c : Fin d → ℕ → ℕ → ℂ)
    (M q ε : ℝ) (hM : 0 ≤ M) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (hcut : q*ε ≤ 1) (hc : ∀ i m n, ‖c i m n‖ ≤ M*q^(m+n))
    (t : ℂ) (ht : q^2*‖t‖ ≤ 1/2) (i : Fin d) (n : ℕ) :
    ‖plumbingModes c ε t i n‖ ≤ (2*M)*(q*ε)^n := by
  have hb := diagonal_cutoff_geometric (c i) M q ε hM hq hε (hc i) t ht (n+1)
  simp only [plumbingModes,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hε]
  apply hb.trans
  rw [pow_succ]
  have hnon : 0 ≤ 2*M*(q*ε)^n := by positivity
  nlinarith

theorem plumbing_modes_tendsto {X : Type*} {l : Filter X} {d : ℕ}
    (c : Fin d → ℕ → ℕ → ℂ) (M q ε : ℝ) (hM : 0 ≤ M) (hq : 0 ≤ q)
    (hc : ∀ i m n, ‖c i m n‖ ≤ M*q^(m+n))
    (t : X → ℂ) (ht : Tendsto t l (𝓝 0)) (i : Fin d) (n : ℕ) :
    Tendsto (fun x => plumbingModes c ε (t x) i n) l (𝓝 (centralModes c ε i n)) := by
  exact (diagonal_series_tendsto (c i) M q hM hq (hc i) (n+1) t ht).mul_const _

/-- The actual regular collar integral converges from the raw double Taylor
coefficient arrays. Neither coefficient limits nor a Gram limit are inputs.
The Cauchy coefficient bound and collar integral model remain explicit. -/
theorem plumbing_regular_collar_limit {X : Type*} {l : Filter X} {d : ℕ}
    (c : Fin d → ℕ → ℕ → ℂ) (M q ε : ℝ)
    (hM : 0 ≤ M) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hcut : q*ε < 1)
    (hc : ∀ i m n, ‖c i m n‖ ≤ M*q^(m+n))
    (t : X → ℂ) (ht : Tendsto t l (𝓝 0))
    (hsmall : ∀ x, q^2*‖t x‖ ≤ 1/2)
    (ρ : X → ℝ) (residue : X → Fin d → ℂ)
    (hρ : Tendsto ρ l (𝓝 0)) (hrange : ∀ᶠ x in l, 0 < ρ x ∧ ρ x ≤ 1) :
    Tendsto (fun x => PrymBoundaryAnalytic.infiniteCollarRegularMatrix
      (ρ x) (residue x) (plumbingModes c ε (t x))
      (plumbingModes (fun i m n => c i n m) ε (t x))) l
      (𝓝 (PrymBoundaryAnalytic.collarRegularLimit
        (centralModes c ε) (centralModes (fun i m n => c i n m) ε))) := by
  have hct : ∀ i m n, ‖c i n m‖ ≤ M*q^(m+n) := by
    intro i m n; simpa only [Nat.add_comm] using hc i n m
  apply PrymBoundaryAnalytic.infiniteCollarRegularMatrix_family_geometric_tendsto
    ρ residue _ _ _ _ (2*M) (q*ε) hρ hrange (by positivity)
    (by positivity) hcut
  · exact fun x i n => plumbing_modes_bound c M q ε hM hq hε
      (le_of_lt hcut) hc (t x) (hsmall x) i n
  · exact fun x i n => plumbing_modes_bound (fun i m n => c i n m) M q ε hM hq hε
      (le_of_lt hcut) hct (t x) (hsmall x) i n
  · exact fun i n => plumbing_modes_tendsto c M q ε hM hq hc t ht i n
  · exact fun i n => plumbing_modes_tendsto (fun i m n => c i n m) M q ε hM hq hct t ht i n

end ArithCoh.Parshin.PrymSeparating
