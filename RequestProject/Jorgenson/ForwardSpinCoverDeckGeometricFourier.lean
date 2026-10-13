module

public import RequestProject.Jorgenson.ForwardSpinCoverDeckFourierCore

public import RequestProject.Jorgenson.ForwardSpinCoverDeckGeometricL2
public import RequestProject.Jorgenson.ForwardFlatTorusComplexSpectrum
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The ACTUAL GEOMETRIC deck translation diagonalizes in the original Fourier basis

The previous source constructed the deck homeomorphism of the
complex-period reduced-cover quotient and its genuine Haar/
normalized Euclidean L² composition unitary.

This source checks its action on the ACTUAL Fourier plane waves,
not on a freely chosen coefficient involution. The genuine half
primitive-period translation has character

    exp(2*pi*i*(frequency)/2) = (-1)^frequency.

Using the existing original global x/y/diagonal parity/shear integer
bijections, we identify this character with the EXACT deck sign
constructed in ForwardSpinCoverDeckFourierCore. Consequently the
genuine covering quotient L² Fourier basis is diagonalized by the
geometric deck unitary with true ±1 eigenvalues.

This is the crucial finite-frequency bridge from geometric deck
translation to the old parity coefficients. The domain-level,
closed operator and Quillen comparisons remain separate further
tasks; none is assumed here.

The original geometric unitary and signed Fourier characters are retained.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance spinDeckFourierCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

/-- The actual Fourier character at a HALF turn is (-1)^n for
ANY signed integer n, including all negative frequencies. -/
theorem originalCoverFourier_halfPeriod (n : ℤ) :
    fourier n (((1/2 : ℝ) : UnitAddCircle)) = (-1 : ℂ)^n := by
  rw [fourier_coe_apply]
  have heq :
      (2*(Real.pi : ℂ)*Complex.I*(n : ℂ)*
          (((1/2 : ℝ) : ℂ))) / (1 : ℂ) =
      (n : ℂ)*((Real.pi : ℂ)*Complex.I) := by
    push_cast
    ring
  simp only [Complex.ofReal_one]
  rw [heq,Complex.exp_int_mul,Complex.exp_pi_mul_I]

/-- The original Fourier basis characters are multiplicative in
the geometric torus ARGUMENT, independent of their integer index. -/
theorem originalCover_mFourier_add_argument
    (k : Fin 2 → ℤ) (x y : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier k (x+y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k y := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,Pi.add_apply]
  simp_rw [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [← Finset.prod_mul_distrib]

/-- Which ORIGINAL integer index detects the nontrivial deck
character: first for x and diagonal, second for y. -/
def originalCoverDeckIntegerParity (c : SpinDoubleCoverKind)
    (p : ℤ × ℤ) : ℤ :=
  match c with
  | .x => p.1
  | .y => p.2
  | .diagonal => p.1

/-- The true geometric half-period gives the exact Fourier sign
(-1)^r or (-1)^n for the originally computed covering indices. -/
theorem originalCover_mFourier_halfTurn
    (c : SpinDoubleCoverKind) (p : ℤ × ℤ) :
    UnitAddTorus.mFourier ![p.1,p.2]
      (originalCoverDeckHalfTurn c) =
      (-1 : ℂ)^(originalCoverDeckIntegerParity c p) := by
  rcases p with ⟨r,n⟩
  cases c <;>
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      originalCoverDeckHalfTurn, originalCoverDeckIntegerParity,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      originalCoverFourier_halfPeriod, fourier_eval_zero, mul_one, one_mul]

private theorem originalCover_negOne_even (m : ℤ) :
    (-1 : ℂ)^(2*m) = 1 :=
  (show Even (2*m : ℤ) from ⟨m,by ring⟩).neg_one_zpow

private theorem originalCover_negOne_odd (m : ℤ) :
    (-1 : ℂ)^(2*m+1) = -1 :=
  (show Odd (2*m+1 : ℤ) from ⟨m,by ring⟩).neg_one_zpow

/-- The parity sign derived from the ACTUAL geometric half-period
is identical to the old combinatorially constructed cover deck
involution. This uses the precise diagonal sheared index parity. -/
theorem originalCoverDeckSign_eq_halfPeriod
    (c : SpinDoubleCoverKind) (p : ℤ × ℤ) :
    spinCoverDeckSign c p =
      (-1 : ℂ)^(originalCoverDeckIntegerParity c p) := by
  cases c with
  | x =>
      obtain ⟨q,rfl⟩ := xSpinCoverParityEquiv.surjective p
      rcases q with ⟨m,n⟩ | ⟨m,n⟩
      · simpa [spinCoverDeckSign,spinDoubleCoverParityEquiv,
          xSpinCoverParityEquiv,originalCoverDeckIntegerParity] using
            (originalCover_negOne_even m).symm
      · simpa [spinCoverDeckSign,spinDoubleCoverParityEquiv,
          xSpinCoverParityEquiv,originalCoverDeckIntegerParity] using
            (originalCover_negOne_odd m).symm
  | y =>
      obtain ⟨q,rfl⟩ := ySpinCoverParityEquiv.surjective p
      rcases q with ⟨m,n⟩ | ⟨m,n⟩
      · simpa [spinCoverDeckSign,spinDoubleCoverParityEquiv,
          ySpinCoverParityEquiv,originalCoverDeckIntegerParity] using
            (originalCover_negOne_even n).symm
      · simpa [spinCoverDeckSign,spinDoubleCoverParityEquiv,
          ySpinCoverParityEquiv,originalCoverDeckIntegerParity] using
            (originalCover_negOne_odd n).symm
  | diagonal =>
      obtain ⟨q,rfl⟩ := diagonalSpinCoverParityEquiv.surjective p
      rcases q with ⟨m,n⟩ | ⟨m,n⟩
      · simpa [spinCoverDeckSign,spinDoubleCoverParityEquiv,
          diagonalSpinCoverParityEquiv,
          originalCoverDeckIntegerParity] using
            (originalCover_negOne_even m).symm
      · simpa [spinCoverDeckSign,spinDoubleCoverParityEquiv,
          diagonalSpinCoverParityEquiv,
          originalCoverDeckIntegerParity] using
            (originalCover_negOne_odd m).symm

/-- An ACTUAL Fourier mode is a +1 or -1 deck eigenfunction
of the geometric quotient translation. No formal spin-line
isometry is postulated to identify the eigenvalue. -/
theorem originalCoverDeck_mFourier_eigen
    (c : SpinDoubleCoverKind) (k : FlatTorusFrequency)
    (z : UnitAddTorus (Fin 2)) :
    UnitAddTorus.mFourier k (originalCoverDeckHalfTurn c + z) =
      spinCoverDeckSign c (k 0,k 1) *
        UnitAddTorus.mFourier k z := by
  rw [originalCover_mFourier_add_argument,
    originalCoverDeckSign_eq_halfPeriod c (k 0,k 1),
    ← originalCover_mFourier_halfTurn c (k 0,k 1)]
  have hk : ![k 0, k 1] = k := by
    funext i
    fin_cases i <;> rfl
  rw [hk]

/-- The TRUE geometric deck composition unitary acts on the actual
Fourier L² modes by the previous original parity eigenvalues. -/
theorem originalCoverDeckTorusL2_mFourier
    (c : SpinDoubleCoverKind) (k : FlatTorusFrequency) :
    originalCoverDeckTorusL2Equiv c
      (UnitAddTorus.mFourierLp 2 k) =
        spinCoverDeckSign c (k 0,k 1) •
          UnitAddTorus.mFourierLp 2 k := by
  apply Lp.ext
  have h0 := originalCoverDeckTorusL2_coeFn c
    (UnitAddTorus.mFourierLp 2 k)
  have h1 := (originalCoverDeckTorus_measurePreserving c).quasiMeasurePreserving.ae
      (UnitAddTorus.coeFn_mFourierLp 2 k)
  have h2 := UnitAddTorus.coeFn_mFourierLp 2 k
  have h3 := Lp.coeFn_smul (spinCoverDeckSign c (k 0,k 1))
    (UnitAddTorus.mFourierLp 2 k)
  filter_upwards [h0,h1,h2,h3] with z hz hz1 hz2 hz3
  calc
    _ = (UnitAddTorus.mFourierLp 2 k)
          (originalCoverDeckHalfTurn c + z) := hz
    _ = UnitAddTorus.mFourier k
          (originalCoverDeckHalfTurn c + z) := hz1
    _ = spinCoverDeckSign c (k 0,k 1) *
          UnitAddTorus.mFourier k z :=
      originalCoverDeck_mFourier_eigen c k z
    _ = (spinCoverDeckSign c (k 0,k 1) •
          UnitAddTorus.mFourierLp 2 k) z := by
        rw [hz3]
        change _ = spinCoverDeckSign c (k 0,k 1) * (UnitAddTorus.mFourierLp 2 k) z
        rw [hz2]

/-- Crucial geometric J09d Fourier-level endpoint: the actual
complex-period quotient L² deck UNITARY (constructed by translation)
has the precise positive/negative Fourier basis eigenvalues of the old
original spin-cover parity equivalence. -/
theorem originalCoverDeckGeometricL2_fourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    originalCoverDeckGeometricL2Equiv c a b hb
      (flatComplexFourierBasis
        (ForwardElliptic.originalCoverReducedA c a)
        (ForwardElliptic.originalCoverReducedB c b)
        (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' k) =
      spinCoverDeckSign c (k 0,k 1) •
        flatComplexFourierBasis
          (ForwardElliptic.originalCoverReducedA c a)
          (ForwardElliptic.originalCoverReducedB c b)
          (ForwardElliptic.originalCoverReducedB_pos c b hb).ne' k := by
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let hB := (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  rw [flatComplexFourierBasis_apply]
  change
    ((flatComplexQuotientL2Equiv A B hB).symm.trans
      (originalCoverDeckTorusL2Equiv c) |>.trans
        (flatComplexQuotientL2Equiv A B hB))
      (flatComplexQuotientL2Equiv A B hB
        (UnitAddTorus.mFourierLp 2 k)) =
      _
  simp only [LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rw [originalCoverDeckTorusL2_mFourier,
    map_smul]

end ArithCoh.Jorgenson.ForwardFlatTorus
