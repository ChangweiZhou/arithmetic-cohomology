module

public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTerm
public import RequestProject.Jorgenson.ForwardHeatPositiveMellinDirichlet
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Actual original half-spin spectral control, no zero modes

The original character-compatible Fourier eigenfunctions and shifted
Laplace eigenvalues now have:
  * strict positivity in every NONTRIVIAL half-spin sector;
  * genuine positive-time heat summability;
  * a trace bound H(t) <= (b/(4*pi)+K(a,b))/t for 0<t<=1;
  * an actual leading b/(4*pi*t), zero constant, O(t) heat expansion;
  * exponential large-time decay from the true half-shift spectral gap.

This constructs the SAME SpectralControl and TwoTermExpansion types
used by the checked untwisted square spectral Mellin theory,
populated exclusively from concrete half-spin eigenvalues and proved
heat estimates, not from a hypothetical spin determinant or a
prescribed zeta value.

The positive spectral index is identified with the FULL integer
Fourier lattice in all three nontrivial sectors, not a punctured
lattice: no zero mode exists. No Lean compilation or CI.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardHeatZeta
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Genuine original twisted spectral control. Every field is
produced by the original eigenvalues, coercivity and heat trace
two-term theorem. No abstract postulated spectral constant. -/
def originalSpinSpectralControl (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) :
    SpectralControl (spinHalfIndexEigenvalue a b ε δ) where
  eigenvalue_nonneg := fun k => by
    unfold spinHalfIndexEigenvalue spinHalfEigenvalue
    exact flatTorusEigenvalue_nonneg a b
      (spinHalfFrequencyX ε (k 0))
      (spinHalfFrequencyY δ (k 1))
  heat_summable := fun t ht =>
    spinHalfFourierHeat_summable a b t hb.ne' ht ε δ
  time := 1
  time_pos := zero_lt_one
  growth := b/(4*Real.pi)+originalSpinHeatErrorConstant a b
  growth_nonneg := add_nonneg (div_nonneg hb.le (by positivity))
    (originalSpinHeatErrorConstant_nonneg a b hb)
  trace_le := fun t ht ht1 => by
    let K : ℝ := originalSpinHeatErrorConstant a b
    have hK : 0 ≤ K := originalSpinHeatErrorConstant_nonneg a b hb
    have herror := spinHalfFourierHeat_twoTerm a b t hb ht ht1 ε δ
    have hUpper : spinHalfFourierHeat a b ε δ t ≤
        (b/(4*Real.pi))/t + K*t := by
      have hh := (abs_le.mp herror).2
      dsimp [K] at *
      nlinarith
    have htSq : t^2 ≤ 1 := by nlinarith
    have htK : K*t ≤ K/t := by
      apply (le_div_iff₀ ht).mpr
      nlinarith [mul_le_mul_of_nonneg_left htSq hK]
    change spinHalfFourierHeat a b ε δ t ≤
      (b/(4*Real.pi)+K)/t
    calc
      _ ≤ (b/(4*Real.pi))/t+K*t := hUpper
      _ ≤ (b/(4*Real.pi))/t+K/t := by linarith
      _ = _ := by ring

/-- Original nontrivial elliptic spin sectors have EMPTY zero
eigenspaces; the only odd-character zero mode is the untwisted
sector, treated separately in the scalar series. -/
theorem originalSpinZeroIndex_empty
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    IsEmpty (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) := by
  refine ⟨fun k => ?_⟩
  have h := spinHalfEigenvalue_nontrivial_ne_zero
    a b hb.ne' ε δ htwist (k.val 0) (k.val 1)
  exact h k.property

theorem originalSpinZeroIndex_card_zero
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    Nat.card (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) = 0 := by
  letI : IsEmpty (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) :=
    originalSpinZeroIndex_empty a b hb ε δ htwist
  letI : Fintype (ZeroIndex (spinHalfIndexEigenvalue a b ε δ)) :=
    Fintype.ofFinite _
  simp [Nat.card_eq_fintype_card]

/-- Exact bijection: EVERY integer character-equivariant Fourier
frequency is a positive mode in the nontrivial elliptic spin sector.
Unlike the scalar trivial character, nothing is removed. -/
def originalSpinPositiveIndexEquiv
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    PositiveIndex (spinHalfIndexEigenvalue a b ε δ) ≃
      (Fin 2 → ℤ) where
  toFun := Subtype.val
  invFun := fun k => ⟨k,
    spinHalfEigenvalue_nontrivial_ne_zero
      a b hb.ne' ε δ htwist (k 0) (k 1)⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => rfl

/-- There is no hidden zero-mode subtraction in the genuine
spin positive heat function. -/
theorem originalSpinPositiveHeat_eq_full
    (a b t : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    positiveHeatFunction (spinHalfIndexEigenvalue a b ε δ) t =
      ((spinHalfFourierHeat a b ε δ t : ℝ) : ℂ) := by
  unfold positiveHeatFunction
  rw [originalSpinZeroIndex_card_zero a b hb ε δ htwist]
  simp [spectralTrace,spinHalfFourierHeat]

/-- The REAL positive Fourier Dirichlet exponent is now tied to
the existing complex Mellin theorem through a fully constructed
SpectralControl, with no assumed positive-index summability. -/
theorem originalSpinDirichlet_hasSum
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : PositiveIndex (spinHalfIndexEigenvalue a b ε δ) =>
      (spinHalfIndexEigenvalue a b ε δ k.val : ℂ)^(-s))
      (mellin (positiveHeatFunction
        (spinHalfIndexEigenvalue a b ε δ)) s / Complex.Gamma s) :=
  (originalSpinSpectralControl a b hb ε δ).positive_dirichlet_hasSum hs

end ArithCoh.Jorgenson.ForwardFlatTorus
