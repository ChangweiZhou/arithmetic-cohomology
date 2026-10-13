module

public import RequestProject.Archimedean.WentworthRealHaarProjectionCore

set_option autoImplicit false

/-!
# The real projection of the complex span of REAL traces

The previously published complex Fourier-span theorem is insufficient
to establish density of actual real boundary data. The missing
functional-analytic bridge is a theorem about the genuine Haar H:

If each generator x is FIXED by the genuine real-part projection P,
then P applied to the COMPLEX linear span of these generators lands
inside their REAL linear span.

The proof does not identify complex- and real-valued H. Rather, it
tracks simultaneously P(x) and P(i x) through complex-span induction.
The reality of a generator implies P(i x)=0 pointwise a.e.; complex
scalar multiplication then reduces to the two REAL coefficients.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open MeasureTheory Set Filter
open ArithCoh.Archimedean

/-- If an element of the genuine complex Haar circle space is real
(meaning P h=h), then its imaginary rotation has zero REAL projection. -/
theorem realProjection_I_smul_eq_zero_of_fixed
    (h : H) (hh : realProjection h = h) :
    realProjection (Complex.I • h) = 0 := by
  have hreal : (h : Angle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      (fun θ => scalarRealProjection (h θ)) := by
    have hp := scalarRealProjection.coeFn_compLpL h
    change (realProjection h : Angle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      (fun θ => scalarRealProjection (h θ)) at hp
    rw [hh] at hp
    exact hp
  apply Lp.ext
  filter_upwards [
    scalarRealProjection.coeFn_compLpL (Complex.I • h),
    Lp.coeFn_smul Complex.I h,
    hreal,
    Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
  ] with θ hp hs hre hz
  change (realProjection (Complex.I • h)) θ =
    scalarRealProjection ((Complex.I • h) θ) at hp
  have hs' : (Complex.I • h) θ = Complex.I * h θ := by
    simpa only [Pi.smul_apply, smul_eq_mul] using hs
  have hz' : (0 : H) θ = 0 := hz
  have him : (h θ).im = 0 := by
    simpa only [scalarRealProjection_apply, Complex.ofReal_im] using
      congrArg Complex.im hre
  calc
    (realProjection (Complex.I • h)) θ =
        scalarRealProjection ((Complex.I • h) θ) := hp
    _ = scalarRealProjection (Complex.I * h θ) :=
      congrArg scalarRealProjection hs'
    _ = 0 := by
      simp only [scalarRealProjection_apply, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, him,
        sub_zero, Complex.ofReal_zero]
    _ = (0 : H) θ := hz'.symm

/-- Genuine real projection of a complex scalar multiple decomposes
into two REAL-linear terms: the real coefficient acts on P(h) and
the imaginary coefficient acts on P(i h). This does not claim P
is complex-linear. -/
theorem realProjection_complex_smul
    (c : ℂ) (h : H) :
    realProjection (c • h) =
      c.re • realProjection h +
        c.im • realProjection (Complex.I • h) := by
  have hsplit : c • h =
      c.re • h + c.im • (Complex.I • h) := by
    calc
      c • h = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • h := by
        rw [Complex.re_add_im]
      _ = c.re • h + c.im • (Complex.I • h) := by
        rw [add_smul, mul_smul]
        rfl
  rw [hsplit, map_add, map_smul, map_smul]

/-- The same decomposition after multiplying the original function
by i. It is the key extra induction invariant required for real span. -/
theorem realProjection_I_complex_smul
    (c : ℂ) (h : H) :
    realProjection (Complex.I • (c • h)) =
      (-c.im) • realProjection h +
        c.re • realProjection (Complex.I • h) := by
  have he : Complex.I • (c • h) = (Complex.I * c) • h := by
    rw [smul_smul]
  rw [he, realProjection_complex_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add,
    sub_zero, add_zero]

/-- A purely REAL-linear algebra theorem on the ORIGINAL Haar L²:
when all the generators of a complex span are actual real boundary
functions, projecting that complex span takes values in the
REAL span of those same generators.

In particular, this theorem is not allowed to replace the REAL
span by its complexification in later density arguments. -/
theorem realProjection_complexSpan_subset_realSpan
    (s : Set H) (hs : ∀ h ∈ s, realProjection h = h)
    (h : H) (hh : h ∈ Submodule.span ℂ s) :
    realProjection h ∈ Submodule.span ℝ s := by
  let R : Submodule ℝ H := Submodule.span ℝ s
  have hp : ∀ x : H, x ∈ Submodule.span ℂ s →
      realProjection x ∈ R ∧
        realProjection (Complex.I • x) ∈ R := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        have hfix := hs x hx
        constructor
        · rw [hfix]
          exact Submodule.subset_span hx
        · rw [realProjection_I_smul_eq_zero_of_fixed x hfix]
          exact R.zero_mem
    | zero =>
        constructor
        · simp
        · simp
    | add x y _ _ hx hy =>
        rcases hx with ⟨hxr, hxi⟩
        rcases hy with ⟨hyr, hyi⟩
        constructor
        · rw [map_add]
          exact R.add_mem hxr hyr
        · rw [smul_add, map_add]
          exact R.add_mem hxi hyi
    | smul c x _ hx =>
        rcases hx with ⟨hxr, hxi⟩
        constructor
        · rw [realProjection_complex_smul]
          exact R.add_mem (R.smul_mem c.re hxr)
            (R.smul_mem c.im hxi)
        · rw [realProjection_I_complex_smul]
          exact R.add_mem (R.smul_mem (-c.im) hxr)
            (R.smul_mem c.re hxi)
  exact (hp h hh).1

end ArithCoh.Archimedean.WentworthCircle
end
