module

public import RequestProject.Jorgenson.ForwardOriginalRawScalarDeterminantEtaCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported source-bound cores.
Original imports and all unmoved bytes are preserved; retained historical
commentary and remaining proof bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardSpinCoverMellinDirectSum
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Genuine index-two elliptic cover determinant ratio

The three original covering heat traces and their independent
scalar/half-spin heat traces have been constructed from explicit
Fourier eigenvalues and global parity/shear equivalences. Their
independently constructed heat-Mellin regularized spectral zetas
are equal on the ACTUAL neighborhood Re(s)>-1:

  Z_cover(s) = Z_scalar(s) + Z_spin(s).

This module extracts the derivative identity and regularized
DETERMINANT multiplicativity, not as hypotheses or record fields:

  Z'_cover(0)=Z'_scalar(0)+Z'_spin(0),
  det'_cover=det'_scalar * det_spin,
  det_spin=det'_cover / det'_scalar.

Every determinant on the RHS is independently DEFINED via its OWN
previously constructed zeta derivative. In particular no eta value,
Kronecker constant, or Quillen frame is assumed to obtain the ratio.

The original scalar and covering sectors both have Z(0)=-1,
whereas nontrivial spin has Z(0)=0. This zero-mode distinction is
retained in all three determinant factors.

Next original-object step: prove the scalar/cover Mellin functions
agree with their positive Fourier Dirichlet series for Re(s)>1,
then evaluate the arbitrary-tau scalar eta determinant and apply
the true elliptic metric-rescaling law.

No Lean/Lake compilation, CI, or new branch. Source candidate.
-/

@[expose] public noncomputable section

open Complex Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The original scalar heat-Mellin continuation is actually
holomorphic at zero. Its derivative is not installed as a
free constant. -/
theorem originalEllipticScalarZeta_differentiableAt_zero
    (a b : ℝ) (hb : 0 < b) :
    DifferentiableAt ℂ (originalEllipticScalarZeta a b hb) 0 := by
  have hM := originalSpinMellinRemainder_differentiableAt
    a b hb false false (by norm_num : (-1 : ℝ) < (0 : ℂ).re)
  have hP : DifferentiableAt ℂ
      (fun s : ℂ => (((b/(4*Real.pi) : ℝ) : ℂ))/(s-1)) 0 :=
    (differentiableAt_const _).div
      (differentiableAt_id.sub_const 1) (by norm_num)
  have hN : DifferentiableAt ℂ
      (fun s : ℂ => s*(originalSpinMellinRemainder
        a b hb false false s +
          (((b/(4*Real.pi) : ℝ) : ℂ))/(s-1))-1) 0 :=
    (differentiableAt_id.mul (hM.add hP)).sub_const 1
  have hG : DifferentiableAt ℂ (fun s : ℂ =>
      Complex.Gamma (s+1)) 0 := by
    have h1 : DifferentiableAt ℂ Complex.Gamma ((fun s : ℂ => s + 1) 0) := by
      simpa using Complex.differentiableAt_Gamma_one
    have h := DifferentiableAt.comp (0 : ℂ) h1
      ((differentiableAt_id (x := (0 : ℂ))).add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  exact hN.div hG (by simp [Complex.Gamma_one])

/-- The original nontrivial spin zeta is genuinely holomorphic
at zero by its own Mellin remainder and the Gamma functional
calculus. This is not inferred from the covering zeta equality. -/
theorem originalSpinZeta_differentiableAt_zero
    (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (htwist : ε = true ∨ δ = true) :
    DifferentiableAt ℂ (originalSpinZeta a b hb ε δ htwist) 0 := by
  have hM := originalSpinMellinRemainder_differentiableAt
    a b hb ε δ (by norm_num : (-1 : ℝ) < (0 : ℂ).re)
  have hP : DifferentiableAt ℂ
      (fun s : ℂ => (((b/(4*Real.pi) : ℝ) : ℂ))/(s-1)) 0 :=
    (differentiableAt_const _).div
      (differentiableAt_id.sub_const 1) (by norm_num)
  have hN : DifferentiableAt ℂ
      (fun s : ℂ => s*(originalSpinMellinRemainder
        a b hb ε δ s +
          (((b/(4*Real.pi) : ℝ) : ℂ))/(s-1))) 0 :=
    differentiableAt_id.mul (hM.add hP)
  have hG : DifferentiableAt ℂ (fun s : ℂ =>
      Complex.Gamma (s+1)) 0 := by
    have h1 : DifferentiableAt ℂ Complex.Gamma ((fun s : ℂ => s + 1) 0) := by
      simpa using Complex.differentiableAt_Gamma_one
    have h := DifferentiableAt.comp (0 : ℂ) h1
      ((differentiableAt_id (x := (0 : ℂ))).add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  exact hN.div hG (by simp [Complex.Gamma_one])

/-- The actual covering zeta equality holds on a GENUINE complex
neighborhood of zero, hence has equal derivatives at zero.
This is stronger than a real-half-plane Dirichlet equality. -/
theorem originalCoverZeta_deriv_zero_eq_scalar_add_spin
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    deriv (originalEllipticCoverZeta c a b hb) 0 =
      deriv (originalEllipticScalarZeta a b hb) 0 +
      deriv (originalSpinZeta a b hb
        (spinCoverEpsilon c) (spinCoverDelta c)
        (spinCoverCharacter_nontrivial c)) 0 := by
  have hs : 0 ∈ ({s : ℂ | -1 < s.re} : Set ℂ) := by
    norm_num
  have hopen :
      IsOpen ({s : ℂ | -1 < s.re} : Set ℂ) :=
    isOpen_lt continuous_const Complex.continuous_re
  have heq :
      (originalEllipticCoverZeta c a b hb) =ᶠ[𝓝 (0 : ℂ)]
      (fun s : ℂ =>
        originalEllipticScalarZeta a b hb s +
        originalSpinZeta a b hb
          (spinCoverEpsilon c) (spinCoverDelta c)
          (spinCoverCharacter_nontrivial c) s) := by
    exact Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{s : ℂ | -1 < s.re}, hopen.mem_nhds hs,
        fun s hs => originalCoverZeta_eq_scalar_add_spin c a b hb hs⟩
  have hD := Filter.EventuallyEq.deriv_eq heq
  rw [hD]
  exact deriv_fun_add
    (originalEllipticScalarZeta_differentiableAt_zero a b hb)
    (originalSpinZeta_differentiableAt_zero a b hb
      (spinCoverEpsilon c) (spinCoverDelta c)
      (spinCoverCharacter_nontrivial c))

/-- Literal index-two cover determinant from the actual covering
heat zeta, not an eta-valued prescribed constant. -/
def originalEllipticCoverDeterminant (c : SpinDoubleCoverKind)
    (a b : ℝ) (hb : 0 < b) : ℂ :=
  Complex.exp (-deriv (originalEllipticCoverZeta c a b hb) 0)

/-- MAIN actual determinant PRODUCT formula for each of the
three covering tori. This uses only the previously constructed
Mellin-heat direct sum, no eta, theta constant or conditional
Quillen metric equality. -/
theorem originalEllipticCoverDeterminant_eq_scalar_mul_spin
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalEllipticCoverDeterminant c a b hb =
      originalEllipticScalarDeterminant a b hb *
        originalSpinZetaDeterminant a b hb
          (spinCoverEpsilon c) (spinCoverDelta c)
          (spinCoverCharacter_nontrivial c) := by
  unfold originalEllipticCoverDeterminant
    originalEllipticScalarDeterminant
    originalSpinZetaDeterminant
  rw [originalCoverZeta_deriv_zero_eq_scalar_add_spin c a b hb]
  rw [show -(deriv (originalEllipticScalarZeta a b hb) 0 +
      deriv (originalSpinZeta a b hb
        (spinCoverEpsilon c) (spinCoverDelta c)
        (spinCoverCharacter_nontrivial c)) 0) =
      -deriv (originalEllipticScalarZeta a b hb) 0 +
        -deriv (originalSpinZeta a b hb
          (spinCoverEpsilon c) (spinCoverDelta c)
          (spinCoverCharacter_nontrivial c)) 0 by ring,
    Complex.exp_add]

/-- The original scalar determinant is nonzero by its ACTUAL
complex-exponential definition, so the quotient normalization
is legitimate without a nonvanishing hypothesis. -/
theorem originalEllipticScalarDeterminant_ne_zero
    (a b : ℝ) (hb : 0 < b) :
    originalEllipticScalarDeterminant a b hb ≠ 0 := by
  unfold originalEllipticScalarDeterminant
  exact Complex.exp_ne_zero _

/-- ACTUAL spin determinant = determinant of geometric index-two
cover divided by the scalar base determinant. This is the precise
spectral comparison needed for the elliptic a(1) anchor. -/
theorem originalSpinZetaDeterminant_eq_cover_div_scalar
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinZetaDeterminant a b hb
      (spinCoverEpsilon c) (spinCoverDelta c)
      (spinCoverCharacter_nontrivial c) =
      originalEllipticCoverDeterminant c a b hb /
        originalEllipticScalarDeterminant a b hb := by
  apply (eq_div_iff
    (originalEllipticScalarDeterminant_ne_zero a b hb)).mpr
  rw [originalEllipticCoverDeterminant_eq_scalar_mul_spin]
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
