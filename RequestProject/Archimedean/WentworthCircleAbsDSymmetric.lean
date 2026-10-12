module

public import RequestProject.Archimedean.WentworthCircleAbsDGraph
public import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

/-!
# Hermitian symmetry of the TRUE two-sided |D| circle Fourier multiplier

The genuine probability-Haar L² circle has signed Fourier modes
n in ℤ, not just the positive-frequency toy model. Its genuine
unbounded frequency operator |D| was already constructed on its
maximal weighted ℓ² domain, and the graph was proved closed and
densely defined.

Here we prove off-diagonal Hermitian symmetry directly from the
EXACT two-sided Parseval inner product and the REAL frequency |n|.
No bounded extension, Fourier model for the geometric exterior
DtN, or self-adjointness assertion is inserted.

The real-part form of the identity is the ingredient for proving
that the ORIGINAL geometric defect Λ_ext - |D| has a symmetric
real quadratic form on the actual harmonic exterior core.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped Topology InnerProductSpace ComplexConjugate

/-- On the ACTUAL maximal two-sided Fourier weighted domain,
the signed-frequency |D| is Hermitian symmetric in the genuine
complex probability-Haar L² inner product.

The proof compares Fourier coefficients mode by mode, using
the REAL equality conj(|n|)=|n| for every positive, negative,
and zero integer frequency. -/
theorem absD_hermitian_symmetric (f g : absDDomain) :
    inner ℂ (absD f) g.val = inner ℂ f.val (absD g) := by
  calc
    inner ℂ (absD f) g.val =
        inner ℂ (transform (absD f)) (transform g.val) :=
      (transform.inner_map_map _ _).symm
    _ = inner ℂ (transform f.val) (transform (absD g)) := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      apply tsum_congr
      intro n
      change inner ℂ (coeff (absD f) n) (coeff g.val n) =
        inner ℂ (coeff f.val n) (coeff (absD g) n)
      rw [coeff_absD, coeff_absD]
      change inner ℂ ((frequency n : ℂ) • coeff f.val n) (coeff g.val n) =
        inner ℂ (coeff f.val n) ((frequency n : ℂ) • coeff g.val n)
      rw [inner_smul_left, inner_smul_right]
      simp only [Complex.conj_ofReal]
    _ = inner ℂ f.val (absD g) := transform.inner_map_map _ _

/-- Real Hilbert-form symmetry of the actual unbounded two-sided
Fourier operator, including the constant frequency and both
negative and positive modes. -/
theorem absD_real_symmetric (f g : absDDomain) :
    (inner ℂ f.val (absD g)).re =
      (inner ℂ g.val (absD f)).re := by
  have h :=
    congrArg Complex.re (absD_hermitian_symmetric g f)
  have hs : (inner ℂ (absD g) f.val).re =
      (inner ℂ f.val (absD g)).re :=
    inner_re_symm (𝕜 := ℂ) (absD g) f.val
  exact hs.symm.trans h

/-- Off-diagonal imaginary ambiguity is absent for the
SELF-pairing of the actual |D|, since Hermitian symmetry
identifies the pairing with its own conjugate. -/
theorem absD_energy_im_zero (f : absDDomain) :
    (inner ℂ f.val (absD f)).im = 0 := by
  have h := absD_hermitian_symmetric f f
  have hc : conj (inner ℂ f.val (absD f)) =
      inner ℂ f.val (absD f) := by
    calc
      conj (inner ℂ f.val (absD f)) =
          inner ℂ (absD f) f.val := by
            simpa only [Complex.star_def] using
              (inner_conj_symm (absD f) f.val)
      _ = inner ℂ f.val (absD f) := h
  exact Complex.conj_eq_iff_im.mp hc

end ArithCoh.Archimedean.WentworthCircle
end
