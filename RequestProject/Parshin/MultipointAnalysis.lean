module
public import RequestProject.Parshin.DiskEvaluation
public import RequestProject.Parshin.Multipoint

/-! # Evaluation rows and the multipoint theorem

The already-proved local disk estimate is connected to a global Hodge norm by
the standard polar-coordinate and restriction-of-integral inputs. Uniform
bounds on linear combinations control a whole row without a spurious sqrt(g).
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
open Complex Metric Real
open scoped RealInnerProductSpace
namespace ArithCoh.Parshin

theorem disk_evaluation_global {f : ℂ → ℂ} {c : ℂ} {r H : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r)) (hH : 0 ≤ H)
    (hrestriction : radialDiskEnergy f c r ≤ H^2) :
    ‖f c‖ ≤ H/(Real.sqrt Real.pi*r) := by
  have h := holomorphic_radial_evaluation hr hf
  have hs : Real.sqrt (radialDiskEnergy f c r) ≤ H :=
    (Real.sqrt_le_iff).mpr ⟨hH, hrestriction⟩
  have hd : 0 < Real.sqrt Real.pi*r := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hr
  exact h.trans ((div_le_div_iff_of_pos_right hd).mpr hs)

/-- Passing from all smaller closed disks to an open disk of radius r.
This discharges the boundary issue when a branch point lies on |z|=r. -/
theorem disk_evaluation_open_limit {value H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r)
    (hsmall : ∀ t : ℝ, 0 < t → t < r → value ≤ H/(Real.sqrt Real.pi*t)) :
    value ≤ H/(Real.sqrt Real.pi*r) := by
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  apply (le_div_iff₀ (mul_pos hs hr)).mpr
  by_contra hn
  have hlarge : H < value*(Real.sqrt Real.pi*r) := lt_of_not_ge hn
  have hC : 0 < value*Real.sqrt Real.pi := by nlinarith
  have hfrac : H/(value*Real.sqrt Real.pi) < r := (div_lt_iff₀ hC).mpr (by nlinarith)
  obtain ⟨t, ht, htr⟩ := exists_between hfrac
  have htpos : 0 < t := lt_of_le_of_lt (div_nonneg hH (le_of_lt hC)) ht
  have hupper := (le_div_iff₀ (mul_pos hs htpos)).mp (hsmall t htpos htr)
  have hlower := (div_lt_iff₀ hC).mp ht
  nlinarith

/-- Choosing the row itself as a test vector removes the dimension factor.
Complex evaluation rows may equally be viewed in the underlying real space. -/
theorem evaluation_row_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} {B : ℝ} (hB : 0 ≤ B)
    (hlinear : ∀ x : E, |inner ℝ x v| ≤ B*‖x‖) : ‖v‖ ≤ B := by
  have h := hlinear v
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg v]

/-- Direct composition of degree, point metrics, and the Hadamard bound. -/
theorem multipoint_bmy {g : ℕ} {h e Δ δ ℓ I : ℝ} {D s r p : Fin g → ℝ}
    (hN : noether (g:ℝ) h e Δ δ)
    (hdegree : h = (∑ j, p j)+ℓ-I) (hpoint : ∀ j, p j=D j-s j)
    (hHadamard : ℓ ≤ -(g:ℝ)/2*Real.log Real.pi+∑ j, (s j+r j)) :
    e ≤ 12*((∑ j,D j)-I+(∑ j,r j))-Δ-δ+comparisonConstant g := by
  exact bmy_cost hN (metric_cancellation hdegree hpoint hHadamard)

/-- The Belyi corollary, including finite witness bounds and the radii cost. -/
theorem belyi_from_standard_inputs {g : ℕ} {n h e Δ δ ℓ I : ℝ}
    {D s r p : Fin g → ℝ} (hN : noether (g:ℝ) h e Δ δ)
    (hdegree : h = (∑ j, p j)+ℓ-I) (hpoint : ∀ j, p j=D j-s j)
    (hHadamard : ℓ ≤ -(g:ℝ)/2*Real.log Real.pi+∑ j, (s j+r j))
    (hfinite : ∀ j, D j ≤ 3*n^2*Real.log 2+2*n^3) (hI : 0 ≤ I)
    (hdisks : (∑ j, r j) ≤ (g:ℝ)*Real.log 2) :
    h ≤ belyiHeightBound g n ∧ e+Δ+δ ≤ belyiSumBound g n := by
  have hH := metric_cancellation hdegree hpoint hHadamard
  have hE := cost_of_pointwise_bound hfinite hI hdisks
  have hb := belyi_height hE hH
  exact ⟨hb, belyi_sum hN hb⟩
end ArithCoh.Parshin
