import RequestProject.Parshin.PrymDoubleConic.PolynomialGrowth
import RequestProject.Parshin.Transition.Asymptotics
import RequestProject.Parshin.Horikawa.Compact

/-!
The fixed-family consumers. Bounds on the polynomial and its tail are proved
separately. Geometric comparison and numerical Noether/Horikawa identities
remain inputs, as in the paper. None of the final W, D, or slope bounds is
stored as a desired conclusion in an input structure.

All invariants in this file are normalized by extension degree. A raw
determinant degree must be divided by that degree before applying these
statements to a splitting/stable-reduction extension.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymDoubleConic

theorem discriminant_error_from_comparison (n : ℕ) (hn : 12 ≤ n)
    (D C : ℝ)
    (hComparison : |D - Real.log (|((boundaryPolynomial.eval (n : ℤ) : ℤ) : ℝ)|)| ≤ C) :
    |D - 26*Real.log (n : ℝ)| ≤ C + boundaryLogConstant := by
  have hp := boundary_log_error n hn
  have ht := abs_add_le (D - Real.log (|((boundaryPolynomial.eval (n : ℤ) : ℤ) : ℝ)|))
    (Real.log (|((boundaryPolynomial.eval (n : ℤ) : ℤ) : ℝ)|) - 26*Real.log (n : ℝ))
  have heq : D - 26*Real.log (n : ℝ) =
      (D - Real.log (|((boundaryPolynomial.eval (n : ℤ) : ℤ) : ℝ)|)) +
      (Real.log (|((boundaryPolynomial.eval (n : ℤ) : ℤ) : ℝ)|) - 26*Real.log (n : ℝ)) := by ring
  rw [heq]
  exact ht.trans (add_le_add hComparison hp)

theorem noether_fixed_family_error {h W D delta constant L CH CD Cdelta : ℝ}
    (hNoether : 12*h = W + D + delta + constant)
    (hHeight : |h - 3*L| ≤ CH) (hBoundary : |D - 26*L| ≤ CD)
    (hDelta : |delta| ≤ Cdelta) :
    |W - 10*L| ≤ 12*CH + CD + Cdelta + |constant| := by
  obtain ⟨hhlo, hhhi⟩ := abs_le.mp hHeight
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hBoundary
  obtain ⟨hflo, hfhi⟩ := abs_le.mp hDelta
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le constant, le_abs_self constant]

/-- Both the upper estimate and absolute slope error follow from Noether,
the actual frame height error and proved polynomial comparison. -/
theorem noether_slope_error {h W D delta constant L CH CD Cdelta : ℝ}
    (hNoether : 12*h = W + D + delta + constant)
    (hHeight : |h - 3*L| ≤ CH) (hBoundary : |D - 26*L| ≤ CD)
    (hDelta : |delta| ≤ Cdelta) :
    |W - (5/13 : ℝ)*D| ≤ 12*CH + (18/13 : ℝ)*CD + Cdelta + |constant| := by
  obtain ⟨hhlo, hhhi⟩ := abs_le.mp hHeight
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hBoundary
  obtain ⟨hflo, hfhi⟩ := abs_le.mp hDelta
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le constant, le_abs_self constant]

/-- The independent Horikawa calculation retains the smooth interior
hyperelliptic order rather than dropping it from the global budget. -/
theorem horikawa_slope_error {W D D₀ D₁ I Phi L CD C₁ CI CPhi : ℝ}
    (hHorikawa : W = (1/3 : ℝ)*D₀ + 3*D₁ + (4/3 : ℝ)*I + Phi)
    (hSplit : D = D₀ + D₁)
    (hBoundary : |D - 26*L| ≤ CD) (hSeparating0 : 0 ≤ D₁)
    (hSeparating : D₁ ≤ C₁) (hInterior : |I - L| ≤ CI)
    (hPhi : |Phi| ≤ CPhi) :
    |W - (5/13 : ℝ)*D| ≤ (2/39 : ℝ)*CD + (8/3 : ℝ)*C₁ +
      (4/3 : ℝ)*CI + CPhi := by
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hBoundary
  obtain ⟨hilo, hihi⟩ := abs_le.mp hInterior
  obtain ⟨hplo, hphi⟩ := abs_le.mp hPhi
  apply abs_le.mpr
  constructor <;> linarith

theorem corrected_packet_tail_error {W D L CW CD : ℝ}
    (hW : |W - 10*L| ≤ CW) (hD : |D - 26*L| ≤ CD) :
    |(7*W - 5*D)/12 + 5*L| ≤ (7*CW + 5*CD)/12 := by
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp hW
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hD
  apply abs_le.mpr
  constructor <;> linarith

theorem normalized_corrected_degree_tail_error {rawDegree d W D L CW CD : ℝ}
    (hd : 0 < d)
    (hDegree : rawDegree = 441*(d*W) - 315*(d*D))
    (hW : |W - 10*L| ≤ CW) (hD : |D - 26*L| ≤ CD) :
    |rawDegree/d + 3780*L| ≤ 441*CW + 315*CD := by
  have heq : rawDegree/d = 441*W - 315*D := by
    rw [hDegree]
    field_simp [ne_of_gt hd]
  rw [heq]
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp hW
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hD
  apply abs_le.mpr
  constructor <;> linarith

/-- A cofinal normalized family with these derived errors has sharp
limiting ratio5/13. This does not imply any uniform bound on all moduli. -/
theorem fixed_family_ratio_limit {X : Type*} {l : Filter X}
    {W D L : X → ℝ} {CW CD : ℝ}
    (hL : Tendsto L l atTop)
    (hW : ∀ x, |W x - 10*L x| ≤ CW)
    (hD : ∀ x, |D x - 26*L x| ≤ CD) :
    Tendsto (fun x => W x/D x) l (𝓝 (5/13 : ℝ)) := by
  convert Transition.bounded_ratio_limit hL (by norm_num : (26 : ℝ) ≠ 0) hW hD using 1
  norm_num

theorem shifted_log_tendsto :
    Tendsto (fun n : ℕ => Real.log ((n+12 : ℕ) : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 12))

theorem fixed_family_shifted_ratio_limit {W D : ℕ → ℝ} {CW CD : ℝ}
    (hW : ∀ n, |W n - 10*Real.log ((n+12 : ℕ) : ℝ)| ≤ CW)
    (hD : ∀ n, |D n - 26*Real.log ((n+12 : ℕ) : ℝ)| ≤ CD) :
    Tendsto (fun n => W n/D n) atTop (𝓝 (5/13 : ℝ)) :=
  fixed_family_ratio_limit shifted_log_tendsto hW hD

/-- The full corrected packet target on this family follows from the
complete W/D errors, with a fixed H. No raw torsion bound is used. -/
theorem corrected_packet_upper_from_tail {W D L CW CD : ℝ}
    (hL : 0 ≤ L) (hW : |W - 10*L| ≤ CW) (hD : |D - 26*L| ≤ CD) :
    (7*W - 5*D)/12 ≤ (4/3 : ℝ)*D + (7/12 : ℝ)*(CW + 3*CD) := by
  obtain ⟨hwlo, hwhi⟩ := abs_le.mp hW
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hD
  linarith

end ArithCoh.Parshin.PrymDoubleConic
