module

public import RequestProject.Jorgenson.ForwardSpinCoverReducedPeriodSpectrum
public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSpectralIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Actual index-two COVER positive Fourier zeta versus reduced RAW scalar

Starting from three independently constructed COVERING Fourier operators,
prove their *actual* nonzero eigenvalue index equivalences, retaining
the only scalar zero frequency and the real primitive length factor.

For c=x,y,diagonal, the integer Fourier label is always the original
signed pair p=(r,n). The genuine zero spectrum is p=(0,0), so the
positive cover frequencies are reindexed bijectively by the same
punctured lattice as the independently constructed raw scalar
operator at the reduced modulus tau_c.

For Re(s)>1 this yields
  Z_cover,c(s) = L_c^(2s)*Z_raw,tau_c(s),

where (tau_c,L_c²)=(tau/2,4),(2*tau,1),((1+tau)/2,4).
The scaling is derived mode-by-mode from the true differential
expression, NOT installed as a determinant comparison.

The analytic continuation at zero and its eta evaluation are
separate producers in the next modules; equality on Re(s)>1
cannot itself be differentiated at zero.

No Lean compilation, tests or CI. Source-level candidate.
-/

@[expose] public noncomputable section

open Complex Set
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- Positive spectrum of the original cover, with the literal
frequency pair retained in both directions. -/
def originalCoverPositiveIndexPairEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    PositiveIndex (spinDoubleCoverIndexEigenvalue c a b) ≃
      {p : ℤ × ℤ // p ≠ (0,0)} where
  toFun k :=
    ⟨k.val, fun h =>
      k.property
        ((spinDoubleCoverEigenvalue_zero_iff c a b hb.ne' k.val).mpr h)⟩
  invFun p :=
    ⟨p.val, fun h =>
      p.property
        ((spinDoubleCoverEigenvalue_zero_iff c a b hb.ne' p.val).mp h)⟩
  left_inv k := Subtype.ext rfl
  right_inv p := Subtype.ext rfl

/-- Positive scalar-spectrum zeta at the REDUCED cover modulus,
indexed by the SAME literal integer pair as the covering operator. -/
theorem originalReducedScalarZeta_eq_puncturedFourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta
      (originalCoverReducedA c a)
      (originalCoverReducedB c b)
      (originalCoverReducedB_pos c b hb) s =
    ∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
      (flatTorusEigenvalue
        (originalCoverReducedA c a)
        (originalCoverReducedB c b)
        (p.val.1 : ℝ) (p.val.2 : ℝ) : ℂ)^(-s) := by
  let A := originalCoverReducedA c a
  let B := originalCoverReducedB c b
  let hB : 0 < B := originalCoverReducedB_pos c b hb
  have hspectral :=
    originalEllipticScalarZeta_eq_positiveDirichlet A B hB hs
  rw [hspectral]
  have heq := (originalScalarPositiveIndexPairEquiv A B hB).tsum_eq
    (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
      (flatTorusEigenvalue A B (p.val.1 : ℝ) (p.val.2 : ℝ) : ℂ)^(-s))
  rw [← heq]
  apply tsum_congr
  intro k
  rw [originalUntwistedSpinEigenvalue_eq_flat]
  change
    (flatTorusEigenvalue A B (k.val 0) (k.val 1) : ℂ)^(-s) =
      (flatTorusEigenvalue A B
        ((originalEllipticFrequencyPairEquiv k.val).1 : ℝ)
        ((originalEllipticFrequencyPairEquiv k.val).2 : ℝ) : ℂ)^(-s)
  rw [originalEllipticFrequencyPairEquiv_apply]

/-- The original COVERING heat-defined spectral zeta is indexed
by the same punctured Z² lattice, with NO missing negative modes. -/
theorem originalCoverZeta_eq_puncturedFourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticCoverZeta c a b hb s =
      ∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
        (spinDoubleCoverIndexEigenvalue c a b p.val : ℂ)^(-s) := by
  rw [originalEllipticCoverZeta_eq_positiveDirichlet c a b hb hs]
  exact (originalCoverPositiveIndexPairEquiv c a b hb).tsum_eq
    (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
      (spinDoubleCoverIndexEigenvalue c a b p.val : ℂ)^(-s))

/-- Both the original reduced scalar frequency and its primitive
length square are strictly positive on a nonzero index. -/
theorem originalReducedScalarFrequency_pos
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : {p : ℤ × ℤ // p ≠ (0,0)}) :
    0 < flatTorusEigenvalue
        (originalCoverReducedA c a) (originalCoverReducedB c b)
        (p.val.1 : ℝ) (p.val.2 : ℝ) := by
  let A := originalCoverReducedA c a
  let B := originalCoverReducedB c b
  have hB : 0 < B := originalCoverReducedB_pos c b hb
  have hnot : p.val.1 ≠ 0 ∨ p.val.2 ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply p.property
    exact Prod.ext hn.1 hn.2
  have hreal : (p.val.1 : ℝ) ≠ 0 ∨ (p.val.2 : ℝ) ≠ 0 := by
    rcases hnot with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  exact flatTorusEigenvalue_pos A B _ _ hB.ne' hreal

/-- Scale the COMPLEX inverse power of a true positive Fourier
eigenvalue. The division/cpow law is valid because both REAL
bases are independently positive. -/
theorem originalCoverMode_complexCpow_eq_reduced
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : {p : ℤ × ℤ // p ≠ (0,0)}) (s : ℂ) :
    (spinDoubleCoverIndexEigenvalue c a b p.val : ℂ)^(-s) =
      ((originalCoverLengthSquare c : ℝ) : ℂ)^s *
        (flatTorusEigenvalue
          (originalCoverReducedA c a)
          (originalCoverReducedB c b)
          (p.val.1 : ℝ) (p.val.2 : ℝ) : ℂ)^(-s) := by
  have hlam := originalReducedScalarFrequency_pos c a b hb p
  have hL := originalCoverLengthSquare_pos c
  rw [originalCoverIndexEigenvalue_eq_reducedRaw_div c a b hb p.val]
  push_cast
  generalize flatTorusEigenvalue (originalCoverReducedA c a)
    (originalCoverReducedB c b) ((p.val).1 : ℝ) ((p.val).2 : ℝ) = x at hlam ⊢
  generalize originalCoverLengthSquare c = L at hL ⊢
  have hdiv : (x : ℂ) / (L : ℂ) = (x : ℂ) * ((L⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  have hinv : ((L⁻¹ : ℝ) : ℂ) ^ (-s) = (L : ℂ) ^ s := by
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _
      (by rw [Complex.arg_ofReal_of_nonneg hL.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg, inv_inv]
  rw [hdiv, Complex.mul_cpow_ofReal_nonneg hlam.le (inv_nonneg.mpr hL.le) (-s),
    hinv]
  ring

/-- MAIN first J09 bridge on the original complex convergence
half-plane. It uses TWO independently defined heat-Mellin zetas
and a proven pointwise eigenvalue/carrying-index comparison. -/
theorem originalEllipticCoverZeta_eq_reducedScalar_onDirichlet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticCoverZeta c a b hb s =
      ((originalCoverLengthSquare c : ℝ) : ℂ)^s *
        originalEllipticScalarZeta
          (originalCoverReducedA c a)
          (originalCoverReducedB c b)
          (originalCoverReducedB_pos c b hb) s := by
  rw [originalCoverZeta_eq_puncturedFourier c a b hb hs,
    originalReducedScalarZeta_eq_puncturedFourier c a b hb hs]
  simp_rw [originalCoverMode_complexCpow_eq_reduced c a b hb]
  rw [tsum_mul_left]

end ArithCoh.Jorgenson.ForwardElliptic
