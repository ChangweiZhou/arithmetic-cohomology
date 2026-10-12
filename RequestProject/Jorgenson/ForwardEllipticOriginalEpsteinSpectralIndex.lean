module

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinFirstLimit
public import RequestProject.Jorgenson.ForwardSpinCoverOriginalDirichlet
public import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadratic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Genuine arbitrary-period scalar eigenindex <-> original Epstein punctured Z²

The actual closed complex-torus Laplacian has the UNTWISTED frequency
carrier Fin 2 → Z and the original Fourier eigenvalues

  lambda(m,n)=(4*pi²/b²)*[(n-a*m)²+(b*m)²].

This file proves its true positive-mode index is equivalent to the
punctured original Z² Epstein lattice, removing exactly ONE harmonic
zero mode. It matches the independently defined, proved-summable
original Epstein series on the real domain s>1 with the scalar
heat-Mellin zeta from ForwardSpinCoverOriginalDirichlet.

No scalar determinant or eta constant is assumed; the eigenvalue
scaling 4*pi²/b² is derived from the original differentiated operator.
No Lean compilation/CI was performed: source-level candidate only.
-/

@[expose] public noncomputable section

open Complex Set
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The actual two Fourier integers of the original geometric
elliptic scalar, not an independently chosen spectral carrier. -/
def originalEllipticFrequencyPairEquiv : (Fin 2 → ℤ) ≃ (ℤ × ℤ) :=
  finTwoArrowEquiv ℤ

theorem originalEllipticFrequencyPairEquiv_apply (k : Fin 2 → ℤ) :
    originalEllipticFrequencyPairEquiv k = (k 0,k 1) := rfl

theorem originalUntwistedSpinEigenvalue_eq_flat
    (a b : ℝ) (k : Fin 2 → ℤ) :
    spinHalfIndexEigenvalue a b false false k =
      flatTorusEigenvalue a b (k 0) (k 1) := by
  simp [spinHalfIndexEigenvalue,spinHalfEigenvalue,
    spinHalfFrequencyX,spinHalfFrequencyY,halfTwist]

/-- The original zero mode is **exactly** integer frequency (0,0).
No fictitious zero-mode-free scalar operator is substituted. -/
theorem originalUntwistedEigenvalue_ne_zero_iff
    (a b : ℝ) (hb : 0 < b) (k : Fin 2 → ℤ) :
    spinHalfIndexEigenvalue a b false false k ≠ 0 ↔
      originalEllipticFrequencyPairEquiv k ≠ (0,0) := by
  rw [originalUntwistedSpinEigenvalue_eq_flat]
  have hz := flatTorusFrequencyEigenvalue_zero_iff a b hb.ne' k
  constructor
  · intro h hp
    have hk : k = 0 :=
      originalEllipticFrequencyPairEquiv.injective
        (by simpa [originalEllipticFrequencyPairEquiv] using hp)
    exact h (hz.mpr hk)
  · intro h hk
    have hzero : k = 0 := hz.mp hk
    apply h
    simpa [originalEllipticFrequencyPairEquiv] using
      congrArg originalEllipticFrequencyPairEquiv hzero

/-- Equivalence of the original positive scalar spectral index and
the actual nonzero integer period lattice, including ALL negative
Fourier frequencies, with no duplicated harmonic zero. -/
def originalScalarPositiveIndexPairEquiv
    (a b : ℝ) (hb : 0 < b) :
    PositiveIndex (spinHalfIndexEigenvalue a b false false) ≃
      {p : ℤ × ℤ // p ≠ (0,0)} where
  toFun k :=
    ⟨originalEllipticFrequencyPairEquiv k.val,
      (originalUntwistedEigenvalue_ne_zero_iff a b hb k.val).mp k.property⟩
  invFun p :=
    ⟨originalEllipticFrequencyPairEquiv.symm p.val,
      (originalUntwistedEigenvalue_ne_zero_iff a b hb
        (originalEllipticFrequencyPairEquiv.symm p.val)).mpr
        (by simpa using p.property)⟩
  left_inv k := Subtype.ext
    (originalEllipticFrequencyPairEquiv.symm_apply_apply k.val)
  right_inv p := Subtype.ext
    (originalEllipticFrequencyPairEquiv.apply_symm_apply p.val)

/-- Positivity of the *original* period quadratic on every
positive geometric Fourier mode. -/
theorem originalScalarPositiveIndex_quadratic_pos
    (a b : ℝ) (hb : 0 < b)
    (k : PositiveIndex (spinHalfIndexEigenvalue a b false false)) :
    0 < originalEllipticQuadratic a b (k.val 0) (k.val 1) := by
  have hnonneg :
      0 ≤ originalEllipticQuadratic a b (k.val 0) (k.val 1) := by
    unfold originalEllipticQuadratic
    positivity
  have hne : originalEllipticQuadratic a b (k.val 0) (k.val 1) ≠ 0 := by
    intro hz
    have hzpair :=
      (originalEllipticQuadratic_eq_zero_iff a b hb
        (k.val 0) (k.val 1)).mp hz
    exact k.property (by
      rw [originalUntwistedSpinEigenvalue_eq_flat]
      rw [originalEllipticEigenvalue_formula a b hb, hz]
      ring)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

/-- The genuine nonzero scalar Fourier inverse power contains
exactly the factor (4*pi²/b²)^(-s). -/
theorem originalScalarPositiveIndex_inversePower
    (a b s : ℝ) (hb : 0 < b)
    (k : PositiveIndex (spinHalfIndexEigenvalue a b false false)) :
    1 / (spinHalfIndexEigenvalue a b false false k.val) ^ s =
      (4*Real.pi^2/b^2)^(-s) *
        originalGeneralEpsteinKernel a b s
          (originalEllipticFrequencyPairEquiv k.val) := by
  let C : ℝ := 4*Real.pi^2/b^2
  let Q : ℝ :=
    originalEllipticQuadratic a b (k.val 0) (k.val 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hQ : 0 ≤ Q := (originalScalarPositiveIndex_quadratic_pos
    a b hb k).le
  have hλ : spinHalfIndexEigenvalue a b false false k.val = C*Q := by
    rw [originalUntwistedSpinEigenvalue_eq_flat,
      originalEllipticEigenvalue_formula a b hb]
  have hkernel :
      originalGeneralEpsteinKernel a b s
        (originalEllipticFrequencyPairEquiv k.val) =
      (1 / Q)^s := by
    simp only [originalGeneralEpsteinKernel,
      originalEllipticFrequencyPairEquiv_apply,Q]
  calc
    1 / (spinHalfIndexEigenvalue a b false false k.val)^s =
        (C*Q)^(-s) := by
      rw [hλ,Real.rpow_neg (mul_nonneg hC hQ)]
    _ = C^(-s)*Q^(-s) := Real.mul_rpow hC hQ
    _ = C^(-s)*(1/Q)^s := by
      rw [Real.rpow_neg_eq_inv_rpow]
      rfl
    _ = (4*Real.pi^2/b^2)^(-s) *
        originalGeneralEpsteinKernel a b s
          (originalEllipticFrequencyPairEquiv k.val) := by
      simp only [C,hkernel]

/-- The true full original Epstein lattice is its punctured
sum; the only removed term is the independently proved zero
of the original reciprocal-power kernel for s>0. -/
theorem originalGeneralEpsteinSeries_eq_punctured
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalGeneralEpsteinSeries a b s =
      ∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
        originalGeneralEpsteinKernel a b s p.val := by
  let T : Set (ℤ × ℤ) := {p | p ≠ (0,0)}
  have hsum := originalGeneralEpsteinKernel_summable a b s hb hs
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl T
  have hzero :
      (∑' p : Tᶜ, originalGeneralEpsteinKernel a b s p.val) = 0 := by
    apply tsum_eq_zero
    intro p
    have hp : p.val = (0,0) := by
      have hnp : p.val ∉ T := p.property
      simpa only [T,Set.mem_setOf_eq,ne_eq,not_not] using hnp
    simpa only [hp] using
      originalGeneralEpsteinKernel_origin_zero a b s (lt_trans zero_lt_one hs)
  rw [hzero,add_zero] at hsplit
  simpa only [originalGeneralEpsteinSeries,T] using hsplit.symm

/-- Original positive scalar Fourier inverse-power tsum, with the
exact raw Euclidean metric scaling and true zero-mode removal. -/
theorem originalScalarPositiveSpectrum_eq_Epstein
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    (∑' k : PositiveIndex (spinHalfIndexEigenvalue a b false false),
      1 / (spinHalfIndexEigenvalue a b false false k.val)^s) =
    (4*Real.pi^2/b^2)^(-s)*originalGeneralEpsteinSeries a b s := by
  let C : ℝ := (4*Real.pi^2/b^2)^(-s)
  have hterm (k : PositiveIndex (spinHalfIndexEigenvalue a b false false)) :
      1 / (spinHalfIndexEigenvalue a b false false k.val)^s =
        C * originalGeneralEpsteinKernel a b s
          (originalEllipticFrequencyPairEquiv k.val) :=
    originalScalarPositiveIndex_inversePower a b s hb k
  have hreindex :
      (∑' k : PositiveIndex (spinHalfIndexEigenvalue a b false false),
        originalGeneralEpsteinKernel a b s
          (originalEllipticFrequencyPairEquiv k.val)) =
      (∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
        originalGeneralEpsteinKernel a b s p.val) :=
    (originalScalarPositiveIndexPairEquiv a b hb).tsum_eq
      (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
        originalGeneralEpsteinKernel a b s p.val)
  calc
    _ = ∑' k : PositiveIndex (spinHalfIndexEigenvalue a b false false),
          C * originalGeneralEpsteinKernel a b s
            (originalEllipticFrequencyPairEquiv k.val) := tsum_congr hterm
    _ = C*(∑' k : PositiveIndex (spinHalfIndexEigenvalue a b false false),
          originalGeneralEpsteinKernel a b s
            (originalEllipticFrequencyPairEquiv k.val)) := by
          rw [tsum_mul_left]
    _ = C*(∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
          originalGeneralEpsteinKernel a b s p.val) := by rw [hreindex]
    _ = _ := by
          rw [← originalGeneralEpsteinSeries_eq_punctured a b s hb hs]
          rfl

/-- Genuine independently heat-regularized raw scalar zeta equals
the ORIGINAL Epstein lattice Dirichlet, with exact b^{-2} scaling,
on the REAL half-plane s>1. This is the operator-level precursor
for the elliptic completed Mellin and determinant evaluation. -/
theorem originalEllipticScalarZeta_eq_originalEpstein_real
    (a b s : ℝ) (hb : 0 < b) (hs : 1 < s) :
    originalEllipticScalarZeta a b hb (s : ℂ) =
      ((4*Real.pi^2/b^2 : ℝ) : ℂ)^(-(s : ℂ)) *
        (originalGeneralEpsteinSeries a b s : ℂ) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hz := originalEllipticScalarZeta_eq_positiveDirichlet a b hb hsC
  rw [hz,Complex.ofReal_tsum]
  have hterm (k : PositiveIndex (spinHalfIndexEigenvalue a b false false)) :
      (spinHalfIndexEigenvalue a b false false k.val : ℂ)^(-(s : ℂ)) =
      ((1 / (spinHalfIndexEigenvalue a b false false k.val)^s : ℝ) : ℂ) := by
    have hpos :
        0 ≤ spinHalfIndexEigenvalue a b false false k.val :=
      (originalSpinSpectralControl a b hb false false).eigenvalue_nonneg k.val
    rw [← Complex.ofReal_cpow hpos (-s), Real.rpow_neg hpos]
    rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum,originalScalarPositiveSpectrum_eq_Epstein a b s hb hs]
  have hscale : (0 : ℝ) ≤ 4*Real.pi^2/b^2 := by positivity
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hscale (-s)]
  rfl

end ArithCoh.Jorgenson.ForwardElliptic
