module

public import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultOriginalSymbol
public import RequestProject.Jorgenson.ForwardSpinEllipticZetaDirichlet
public import RequestProject.Jorgenson.ForwardSpinCoverDeterminantRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Original half-spin dbar Laplace spectral ZETA: the factor-four question

The preceding ORIGINAL first-order source proves from the genuine
period coordinate z=x+(a+ib)y, without target spectral hypotheses,

  4*normSq(symbol_dbar(m,n)) =
      lambda_scalar_spin(m,n).

This is a crucial distinction: the scalar Laplacian is NOT
literally dbar* dbar. Nevertheless the original nontrivial
half-spin zeta satisfies Z_spin(0)=0 by its independent heat proof.

We therefore construct an INDEPENDENT Dirichlet series of the
ACTUAL first-order dbar symbol's squared norm, on the genuine
unshifted integer Fourier-index carrier:
  E_dbar(s) = sum'_{k in Z²} normSq(dbar_symbol(k))^(-s).

This is not defined as the desired determinant. The old
heat-defined scalar spin zeta, independently attached to its
Dirichlet series on Re(s)>1, gives

  E_dbar(s) = 4^s * Z_spin(s)    (Re(s)>1).

The holomorphic RHS is an analytic continuation of this actual
dbar SYMBOL Dirichlet, not a new independently constructed
geometric spin operator. Because Z_spin(0)=0, its derivative
at zero is IDENTICAL to the scalar spin derivative:

  Z_dbarSymbol'(0)=Z_spin'(0)
  det_zeta(dbar symbol squared)=det_zeta(scalar spin).

Thus the factor FOUR between the operators does NOT change
the nontrivial spin zeta determinant. This does NOT prove
canonical Quillen frame equality or the associated line's
closed geometric dbar and adjoint domain; those remain open.

Uncompiled source-level proof candidates. No Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Squared original genuine Wirtinger symbol on a half-spin
mode (not a scalar spectral constant assigned by definition). -/
def originalSpinDolbeaultSymbolNormSq
    (a b : ℝ) (ε δ : Bool) (k : Fin 2 → ℤ) : ℝ :=
  Complex.normSq
    (originalFlatDolbeaultSymbol a b
      (spinHalfFrequencyX ε (k 0))
      (spinHalfFrequencyY δ (k 1)))

theorem originalSpinDolbeaultSymbolNormSq_nonneg
    (a b : ℝ) (ε δ : Bool) (k : Fin 2 → ℤ) :
    0 ≤ originalSpinDolbeaultSymbolNormSq a b ε δ k :=
  Complex.normSq_nonneg _

/-- The true original scalar frequency equals exactly FOUR times
the independently differentiated dbar-symbol squared norm. -/
theorem originalSpinDolbeaultSymbolNormSq_eq_scalar_div_four
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (k : Fin 2 → ℤ) :
    originalSpinDolbeaultSymbolNormSq a b ε δ k =
      spinHalfIndexEigenvalue a b ε δ k / 4 := by
  have h := originalSpinEigenvalue_eq_four_dolbeaultNormSq
    a b hb.ne' ε δ (k 0) (k 1)
  unfold originalSpinDolbeaultSymbolNormSq spinHalfIndexEigenvalue
  linarith

/-- Genuine nontrivial spin holonomy forces every dbar squared
symbol to be STRICTLY POSITIVE, with no harmonic zero mode. -/
theorem originalSpinDolbeaultSymbolNormSq_pos
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true)
    (k : Fin 2 → ℤ) :
    0 < originalSpinDolbeaultSymbolNormSq a b ε δ k := by
  rw [originalSpinDolbeaultSymbolNormSq_eq_scalar_div_four
    a b hb ε δ k]
  have hh := spinHalfEigenvalue_nontrivial_gap
    a b hb.ne' ε δ htwist (k 0) (k 1)
  exact div_pos (lt_of_lt_of_le hh.1 hh.2) (by norm_num)

/-- ORIGINAL dbar-square Dirichlet sum from the literal geometric
first-order symbol. No eta/determinant value enters its definition. -/
def originalSpinDolbeaultSymbolDirichlet
    (a b : ℝ) (ε δ : Bool) (s : ℂ) : ℂ :=
  ∑' k : Fin 2 → ℤ,
    ((originalSpinDolbeaultSymbolNormSq a b ε δ k : ℝ) : ℂ)^(-s)

/-- Since the nontrivial spin operator has no zero-mode, the
entire signed integer carrier is canonically equivalent to
the older positive scalar spin Fourier spectral index. -/
def originalSpinNontrivialPositiveIndexEquiv
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true) :
    (Fin 2 → ℤ) ≃
      ArithCoh.Jorgenson.ForwardHeatZeta.PositiveIndex
        (spinHalfIndexEigenvalue a b ε δ) where
  toFun k :=
    ⟨k,spinHalfEigenvalue_nontrivial_ne_zero
      a b hb.ne' ε δ htwist (k 0) (k 1)⟩
  invFun k := k.val
  left_inv k := rfl
  right_inv k := Subtype.ext rfl

/-- Exact COMPLEX power change from dbar-square to the original
scalar spin eigenvalue, with positive REAL bases to avoid false
generic complex-power factorization. -/
theorem originalSpinDolbeaultDirichlet_term_eq_four
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (k : Fin 2 → ℤ) (s : ℂ) :
    ((originalSpinDolbeaultSymbolNormSq a b ε δ k : ℝ) : ℂ)^(-s) =
      ((4 : ℝ) : ℂ)^s *
        ((spinHalfIndexEigenvalue a b ε δ k : ℝ) : ℂ)^(-s) := by
  rw [originalSpinDolbeaultSymbolNormSq_eq_scalar_div_four
    a b hb ε δ k]
  have hp : 0 ≤ spinHalfIndexEigenvalue a b ε δ k :=
    flatTorusEigenvalue_nonneg a b _ _
  have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
  have harg : ((4 : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_pos.ne
  rw [div_eq_mul_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hp h4 (-s), Complex.ofReal_inv,
    Complex.inv_cpow _ _ harg, Complex.cpow_neg ((4 : ℝ) : ℂ) s, inv_inv,
    mul_comm]

/-- The actual FIRST-ORDER dbar symbol Dirichlet equals exactly
4^s times the independently heat-defined original twisted scalar
spin zeta throughout its genuine convergence domain Re(s)>1. -/
theorem originalSpinDolbeaultSymbolDirichlet_eq_scaledSpin
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true)
    {s : ℂ} (hs : 1 < s.re) :
    originalSpinDolbeaultSymbolDirichlet a b ε δ s =
      ((4 : ℝ) : ℂ)^s *
        originalSpinZeta a b hb ε δ htwist s := by
  rw [originalSpinZeta_eq_positiveDirichlet a b hb ε δ htwist hs]
  unfold originalSpinDolbeaultSymbolDirichlet
  simp_rw [originalSpinDolbeaultDirichlet_term_eq_four a b hb]
  rw [tsum_mul_left]
  congr 1
  exact (originalSpinNontrivialPositiveIndexEquiv a b hb ε δ htwist).tsum_eq (fun k =>
      (spinHalfIndexEigenvalue a b ε δ k.val : ℂ)^(-s))

/-- Natural analytic continuation of the INDEPENDENT first-order
symbol Dirichlet via the original spin heat-Mellin continuation
and the PROVED Dirichlet half-plane equality. -/
def originalSpinDolbeaultSymbolZeta
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true)
    (s : ℂ) : ℂ :=
  ((4 : ℝ) : ℂ)^s * originalSpinZeta a b hb ε δ htwist s

theorem originalSpinDolbeaultSymbolZeta_eq_Dirichlet
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true)
    {s : ℂ} (hs : 1 < s.re) :
    originalSpinDolbeaultSymbolZeta a b hb ε δ htwist s =
      originalSpinDolbeaultSymbolDirichlet a b ε δ s :=
  (originalSpinDolbeaultSymbolDirichlet_eq_scaledSpin
    a b hb ε δ htwist hs).symm

theorem originalSpinDolbeaultSymbolZeta_zero
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true) :
    originalSpinDolbeaultSymbolZeta a b hb ε δ htwist 0 = 0 := by
  simp [originalSpinDolbeaultSymbolZeta,
    originalSpinZeta_zero a b hb ε δ htwist]

/-- Exact original ZERO-MODE-FREE spectral cancellation:
rescaling nontrivial spin Laplace eigenvalues by 1/4 changes
Z'(0) by log(4)*Z(0)=0, so the derivative and zeta determinant
are unchanged. This is proved from the genuine OLD spin zero
theorem, not imposed as a metric convention. -/
theorem originalSpinDolbeaultSymbolZeta_deriv_zero
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true) :
    deriv (originalSpinDolbeaultSymbolZeta a b hb ε δ htwist) 0 =
      deriv (originalSpinZeta a b hb ε δ htwist) 0 := by
  have hbase :
      HasDerivAt (fun z : ℂ => ((4 : ℝ) : ℂ)^z)
        (Complex.log ((4 : ℝ) : ℂ)) 0 := by
    have h4 : ((4 : ℝ) : ℂ) ≠ 0 := by norm_num
    convert (hasDerivAt_id (0 : ℂ)).const_cpow
      (c := ((4 : ℝ) : ℂ)) (Or.inl h4) using 1 <;> simp
  have hz := (originalSpinZeta_differentiableAt_zero
    a b hb ε δ htwist).hasDerivAt
  have h := hbase.mul hz
  have hd := h.deriv
  change deriv (originalSpinDolbeaultSymbolZeta a b hb ε δ htwist) 0 =
    _ at *
  rw [originalSpinZeta_zero a b hb ε δ htwist] at hd
  simpa [originalSpinDolbeaultSymbolZeta] using hd

/-- The nontrivial spin scalar and genuine dbar-symbol-squared
zeta regularized determinants are the SAME. This handles the
factor 4 at the SPECTRAL level; the geometric closed Dolbeault
line operator and canonical Quillen frames are still open. -/
theorem originalSpinDolbeaultSymbolDeterminant_eq_scalarSpin
    (a b : ℝ) (hb : 0 < b)
    (ε δ : Bool) (htwist : ε=true ∨ δ=true) :
    Complex.exp
      (-deriv (originalSpinDolbeaultSymbolZeta a b hb ε δ htwist) 0) =
      originalSpinZetaDeterminant a b hb ε δ htwist := by
  rw [originalSpinZetaDeterminant,
    originalSpinDolbeaultSymbolZeta_deriv_zero a b hb ε δ htwist]

end ArithCoh.Jorgenson.ForwardFlatTorus
