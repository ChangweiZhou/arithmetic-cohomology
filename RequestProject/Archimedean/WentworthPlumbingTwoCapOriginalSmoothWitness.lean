module

public import RequestProject.Archimedean.WentworthPlumbingTwoCapClosedDtN
public import RequestProject.Archimedean.WentworthPlumbingParameterPolarSeam
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexSmoothWitness

set_option autoImplicit false

/-!
# SAME-WITNESS two-cap physical boundary traces and outward normal sum

The preceding two-cap sewing operator was constructed from the
ACTUAL closed harmonic exterior DtN operators. To connect it to
the original smooth harmonic PDE rather than to independently
declared boundary normal vectors, this source retains on EACH
side TWO original compact-exterior REAL smooth harmonic
boundary/normal relation witnesses (real and imaginary parts).

For the physical nonzero plumbing parameter t, the original
reciprocal-coordinate identification is
   z_minus=t/z_plus, theta_minus=arg(t)-theta_plus.
The boundary condition below is therefore
   f_minus = S_t f_plus
on the ACTUAL complex Haar L² circle, with S_t the previously
constructed measure-preserving angular pullback. This is
matching of ONE boundary function, not two unrelated inputs.

From the four genuine original smooth harmonic relation
memberships and the exact boundary matching, we prove the
two-cap sewn SCALED normal on this concrete smooth source is
   n_plus + S_t n_minus,
where n_plus,n_minus are the original scaled OUTWARD normals
of the supplied original compact harmonic representatives.
No separate normal-to-jump premise is introduced.

This is a mathematical bridge on an explicit ORIGINAL smooth
harmonic matching source. It does NOT construct the complete
global smoothing X_t, prove density of the MATCHED two-cap
smooth source in the full sewn H¹ graph, or identify the
Arakelov-metric physical global Neumann jump. Those remain
separate producer gates.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean
open ArithCoh.Archimedean.WentworthCircle

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
local notation "HC" => WentworthCircle.H
local notation "E" => WentworthCircle.realBoundarySubspace

/-- The actual smooth harmonic exterior real/imaginary
boundary-normal pairs on ONE original compact complex-fibre
curve. No imaginary-valued harmonic datum is invented:
the two members are in the previously constructed ORIGINAL
real harmonic exterior relation. -/
structure OriginalCapSmoothHarmonicPair
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a) where
  vr : E
  vi : E
  nr : E
  ni : E
  hR : (((vr : E) : HC), ((nr : E) : HC)) ∈
    complexFibreActualExteriorRealDtNRelation
      cap.C σ cap.hSmooth cap.P cap.A cap.j a cap.hA
  hI : (((vi : E) : HC), ((ni : E) : HC)) ∈
    complexFibreActualExteriorRealDtNRelation
      cap.C σ cap.hSmooth cap.P cap.A cap.j a cap.hA

/-- Complex Haar boundary value from the SAME original
real/imag original smooth harmonic compact-exterior witnesses. -/
def OriginalCapSmoothHarmonicPair.value
    {a : ℝ} {cap : OriginalCompactExteriorCap σ a}
    (w : OriginalCapSmoothHarmonicPair σ cap) : HC :=
  (w.vr : HC) + Complex.I • (w.vi : HC)

/-- Physical complex Haar normal from the SAME original
two real smooth harmonic compact exterior witnesses. -/
def OriginalCapSmoothHarmonicPair.normal
    {a : ℝ} {cap : OriginalCompactExteriorCap σ a}
    (w : OriginalCapSmoothHarmonicPair σ cap) : HC :=
  (w.nr : HC) + Complex.I • (w.ni : HC)

/-- The actual original compact-exterior harmonic witness
source lies in the previously constructed UNBOUNDED complex
geometric DtN domain, not merely in abstract L². -/
theorem OriginalCapSmoothHarmonicPair.value_mem_absDDomain
    {a : ℝ} {cap : OriginalCompactExteriorCap σ a}
    (w : OriginalCapSmoothHarmonicPair σ cap) :
    w.value ∈ absDDomain := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  obtain ⟨hx, _⟩ :=
    complexFibreActualExteriorOriginalSmoothComplexPair_normal
      cap.C σ cap.hSmooth cap.P cap.A cap.j
      a cap.b cap.hab cap.hA cap.hB
      w.vr w.vi w.nr w.ni w.hR w.hI
  rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
    cap.C σ cap.hSmooth cap.P cap.A cap.j
      a cap.b cap.hab cap.hA cap.hB] at hx
  exact hx

/-- On each ORIGINAL compact exterior, the existing closed
complex DtN normal equals the concrete normal supplied by
the SAME original globally smooth harmonic representatives.
The result is not a normal chosen to make the equation hold. -/
theorem OriginalCapSmoothHarmonicPair.scaledNormal_eq
    {a : ℝ} {cap : OriginalCompactExteriorCap σ a}
    (w : OriginalCapSmoothHarmonicPair σ cap) :
    cap.scaledNormal ⟨w.value, w.value_mem_absDDomain⟩ =
      w.normal := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  obtain ⟨hx, hn⟩ :=
    complexFibreActualExteriorOriginalSmoothComplexPair_normal
      cap.C σ cap.hSmooth cap.P cap.A cap.j
      a cap.b cap.hab cap.hA cap.hB
      w.vr w.vi w.nr w.ni w.hR w.hI
  unfold OriginalCompactExteriorCap.scaledNormal
    OriginalCapSmoothHarmonicPair.value
    OriginalCapSmoothHarmonicPair.normal
  convert hn using 1

/-- The two independent ORIGINAL smooth compact-exterior
harmonic scalar sources have the SAME physical sewn boundary
value after the ACTUAL angular coordinate identification of
z_plus*z_minus=t. This is a meaningful boundary matching
condition, not a supplied normal identity. -/
structure MatchedOriginalTwoCapSmoothHarmonicPair
    {a : ℝ}
    (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) where
  plusSource : OriginalCapSmoothHarmonicPair σ plus
  minusSource : OriginalCapSmoothHarmonicPair σ minus
  boundaryMatch :
    minusSource.value =
      sewingHaarCLM (t.arg : Angle) plusSource.value

/-- For an ACTUAL pair of original smooth compact-surface
harmonic representatives satisfying the physical plumbing
boundary condition, the previously constructed sewn two-cap
DtN operator equals the SUM of their original physical
outward scaled normals after the required angular reversal.

This is not just a definition of that normal sum: the two
normal values come from source relation memberships, and
the comparison to the independently constructed closed
unbounded DtN operator is proved for BOTH caps. -/
theorem MatchedOriginalTwoCapSmoothHarmonicPair.scaledNormal_eq
    {a : ℝ}
    (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ)
    (w : MatchedOriginalTwoCapSmoothHarmonicPair σ plus minus t) :
    twoCapSewnScaledNormal σ plus minus t
      ⟨w.plusSource.value,
        w.plusSource.value_mem_absDDomain⟩ =
    w.plusSource.normal +
      sewingHaarCLM (t.arg : Angle) w.minusSource.normal := by
  let phi : Angle := (t.arg : Angle)
  let f : absDDomain :=
    ⟨w.plusSource.value, w.plusSource.value_mem_absDDomain⟩
  let g : absDDomain :=
    ⟨w.minusSource.value, w.minusSource.value_mem_absDDomain⟩
  have hSeam :
      (⟨sewingHaarCLM phi f.val,
        sewingHaarCLM_mem_absDDomain phi f⟩ : absDDomain) = g := by
    apply Subtype.ext
    exact w.boundaryMatch.symm
  change plus.scaledNormal f +
    sewingHaarCLM phi (minus.scaledNormal
      ⟨sewingHaarCLM phi f.val,
        sewingHaarCLM_mem_absDDomain phi f⟩) =
    w.plusSource.normal + sewingHaarCLM phi w.minusSource.normal
  rw [hSeam, w.plusSource.scaledNormal_eq,
    w.minusSource.scaledNormal_eq]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
