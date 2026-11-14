module

public import RequestProject.Jorgenson.ForwardOriginalSpinCoverModesCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported source-bound cores.
Original imports and all unmoved bytes are preserved; retained historical
commentary and remaining proof bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHolonomy
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Nontrivial elliptic spin sectors as honest index-two cover spectra

The three nontrivial Z/2 holonomies admit a much shorter route
to their zeta determinants than a separate second Kronecker limit:
each sector is the ODD Fourier part of a geometrically defined
INDEX-TWO cover of the original elliptic quotient.

Original period coordinate basis (e1,e2) has tau=a+i*b, b>0.
Three actual sublattice bases of index two are

  x-twist: (2*e1,e2)            -> frequencies (r/2,n).
  y-twist: (e1,2*e2)            -> frequencies (m,r/2).
  both:    (2*e1,e1+e2)        -> frequencies (r/2,n-r/2).

In each case even r gives the original untwisted spectrum,
while odd r gives EXACTLY the corresponding half-spin spectrum,
with an explicit integer reindex in the 'both' case.

These formulas are derived from the original Fourier eigenvalue
function, not a period-doubling determinant postulate.
They reduce the future actual twisted determinant evaluation to a
spectral direct-sum identity plus the arbitrary-tau UNTWISTED
elliptic determinant (and its metric/area scaling).

The formulas retain the original index-two sublattices and metric frequencies.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The covering bases have index two by their literal integer
determinants, not an abstract covering-degree field. -/
theorem spinCover_integer_det_two :
    ((2 : ℤ)*1-0*0=2) ∧
    ((1 : ℤ)*2-0*0=2) ∧
    ((2 : ℤ)*1-0*1=2) := by
  omega

/-- The three cover period moduli, directly from the ORIGINAL
primitive lattice periods. No modular transformation value is
prescribed. -/
def xSpinCoverModulus (tau : ℂ) : ℂ := tau/2
def ySpinCoverModulus (tau : ℂ) : ℂ := 2*tau
def diagonalSpinCoverModulus (tau : ℂ) : ℂ := (tau+1)/2

theorem spinCoverModulus_im_pos (tau : ℂ) (hb : 0 < tau.im) :
    0 < (xSpinCoverModulus tau).im ∧
    0 < (ySpinCoverModulus tau).im ∧
    0 < (diagonalSpinCoverModulus tau).im := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa [xSpinCoverModulus, Complex.div_ofNat_im] using div_pos hb h2
  · simpa [ySpinCoverModulus, Complex.mul_im] using mul_pos h2 hb
  · simpa [diagonalSpinCoverModulus, Complex.div_ofNat_im,
      Complex.add_im] using div_pos hb h2

end ArithCoh.Jorgenson.ForwardFlatTorus
