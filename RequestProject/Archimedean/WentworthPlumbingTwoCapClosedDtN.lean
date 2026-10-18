module

public import RequestProject.Archimedean.WentworthPlumbingHaarModeAndGraph
public import RequestProject.Archimedean.WentworthPlumbingTwoCapGeometricCorrection
public import RequestProject.Archimedean.WentworthActualClosedGeometricDtNTransferAction

set_option autoImplicit false

/-!
# The TWO-CAP original exterior DtN sum on the TRUE sewn Haar H¹ domain

Each cap below is an ORIGINAL projective smooth complex arithmetic
curve fibre, original area/metric/frame package and actual local
complex coordinate chart with the same inner logarithmic radius a.
Its normal is the ORIGINAL closed geometric complexified exterior
DtN partial operator, NOT an independently postulated |D|+Q model.

The exact physical angular sewing is the measured AddCircle map
theta -> arg(t)-theta, realized by the already constructed
norm-preserving complex Haar pullback S_t. Its full signed-Fourier
H¹ invariance and |D| commutation are proved upstream from the
physical Fourier character law, not assumed here.

We now define the TWO ORIGINAL SCALED EXTERIOR NORMALS on ONE
boundary Hilbert space:
  N_sewn^scaled f := Lambda_plus f + S_t Lambda_minus(S_t f).

The source-level operator identity is
  N_sewn^scaled f =
      2|D|f + [Q_plus + S_t Q_minus S_t]f,
where both Q are true original geometric nuclear corrections.
Both positive and negative Fourier modes, and the actual
one-dimensional zero mode, are handled. This is the correct
sewn boundary-operator candidate for a balanced separating
plumbing seam.

CRITICAL DISTINCTION: the original compact smoothing family
X_t, the physical metric Dirichlet problems on its cut surfaces,
and the equality of their raw outward normals with this sewn
candidate are NOT constructed here. The coefficient 1/exp(a)
needed for Euclidean *unscaled* normal and the actual length
2pi*exp(a) must enter the later physical jump comparison and
primed determinant, not be hidden in the operator definition.

SOURCE ONLY. No Lean/lake compilation, CI, or axiom audit.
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

/-- An ORIGINAL geometric compact exterior cap, retaining
its actual projective curve, smooth complex fibre, area density,
frame partition and local coordinate disk. The logarithmic inner
radius a is common to both sides of the balanced neck. -/
structure OriginalCompactExteriorCap (a : ℝ) where
  C : ProjectiveFlatRelativeCurve K
  hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)
  P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)
  A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)
  j : ComplexFibreLineFrameChartIndex C σ
    (SheafOfModules.unit C.X.ringCatSheaf)
  b : ℝ
  hab : a < b
  hA : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
    (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) j).target
  hB : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
    (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) j).target

/-- The ACTUAL bounded original compact-surface exterior normal
defect, never a freely chosen Fourier perturbation. -/
noncomputable def OriginalCompactExteriorCap.Q
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a) :
    HC →L[ℂ] HC := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  exact complexFibreActualExteriorBoundedFourierDefectComplex
    cap.C σ cap.hSmooth cap.P cap.A cap.j
    a cap.b cap.hab cap.hA cap.hB

/-- The actual ORIGINAL closed unbounded complex exterior DtN
normal, on the complete maximal Fourier H¹ domain established
by the preceding one-cap geometric graph-core candidate. -/
noncomputable def OriginalCompactExteriorCap.scaledNormal
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a)
    (f : absDDomain) : HC := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  exact complexFibreActualExteriorComplexDtNPartial
    cap.C σ cap.hSmooth cap.P cap.A cap.j
      a cap.b cap.hab cap.hA cap.hB
    ⟨f.val, by
      rw [complexFibreActualExteriorComplexDtNPartial_domain_eq
        cap.C σ cap.hSmooth cap.P cap.A cap.j
          a cap.b cap.hab cap.hA cap.hB]
      exact f.property⟩

/-- For every original geometric compact exterior, the
UNBOUNDED normal is the genuine signed Fourier |D| plus the
original bounded Green/DtN correction. -/
theorem OriginalCompactExteriorCap.scaledNormal_eq_absD_add_Q
    {a : ℝ} (cap : OriginalCompactExteriorCap σ a)
    (f : absDDomain) :
    cap.scaledNormal f = absD f + cap.Q f.val := by
  letI : TopologicalSpace (ComplexRationalPoint cap.C σ) :=
    complexRationalPointTopology cap.C σ
  unfold OriginalCompactExteriorCap.scaledNormal
    OriginalCompactExteriorCap.Q
  exact complexFibreActualExteriorComplexDtNPartial_apply
    cap.C σ cap.hSmooth cap.P cap.A cap.j
      a cap.b cap.hab cap.hA cap.hB f

/-- Put the two ORIGINAL compact-exterior bounded geometric
corrections on the same genuine physical boundary circle,
using the exact phase of the noncentral plumbing parameter. -/
noncomputable def twoCapSewnQ
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) : HC →L[ℂ] HC :=
  plus.Q + sewingSandwich (t.arg : Angle) minus.Q

/-- The ORIGINAL positive-side normal and properly transported
ORIGINAL negative-side normal share the same physical boundary
data f after the EXACT holomorphic plumbing angular involution.

No unrelated second boundary value is introduced. -/
noncomputable def twoCapSewnScaledNormal
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain) : HC :=
  plus.scaledNormal f +
    sewingHaarCLM (t.arg : Angle)
      (minus.scaledNormal
        ⟨sewingHaarCLM (t.arg : Angle) f.val,
         sewingHaarCLM_mem_absDDomain (t.arg : Angle) f⟩)

/-- The source-level TWO-CAP unbounded boundary operator law:
  Lambda_plus + S_t Lambda_minus S_t =
      2|D| + Q_plus + S_t Q_minus S_t.

The entire ORIGINAL complex signed-Fourier H¹ graph is retained.
Neither complex value conjugation nor a same-sign Fourier
diagonalization of the second exterior is assumed. -/
theorem twoCapSewnScaledNormal_action
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain) :
    twoCapSewnScaledNormal σ plus minus t f =
      (2 : ℂ) • absD f + (twoCapSewnQ σ plus minus t) f.val := by
  let U := sewingHaarCLM (t.arg : Angle)
  let g : absDDomain :=
    ⟨U f.val, sewingHaarCLM_mem_absDDomain (t.arg : Angle) f⟩
  have hG : absD g = U (absD f) :=
    sewingHaarCLM_absD_commute (t.arg : Angle) f
  have hBack : U (absD g) = absD f := by
    rw [hG]
    exact sewingHaarCLM_involutive (t.arg : Angle) (absD f)
  change plus.scaledNormal f + U (minus.scaledNormal g) =
    (2 : ℂ) • absD f +
      (plus.Q + sewingSandwich (t.arg : Angle) minus.Q) f.val
  rw [plus.scaledNormal_eq_absD_add_Q,
      minus.scaledNormal_eq_absD_add_Q]
  rw [map_add, hBack]
  simp only [ContinuousLinearMap.add_apply,
    sewingSandwich, ContinuousLinearMap.comp_apply]
  simp only [two_smul]
  abel

/-- The source-level sewn scaled normal correction is exactly
the original two-cap bounded operator Q_sewn, including the
angularly twisted second true geometric exterior. -/
theorem twoCapSewnScaledNormal_error
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) (f : absDDomain) :
    twoCapSewnScaledNormal σ plus minus t f -
      (2 : ℂ) • absD f =
    (twoCapSewnQ σ plus minus t) f.val := by
  rw [twoCapSewnScaledNormal_action]
  exact add_sub_cancel_left _ _

/-- Both genuine original geometric DtN normal defects obey
their individual four-family nuclear presentation mass bound
after physical angular transport, hence the two-cap correction
has a quantitative source-level O(epsilon_plus+epsilon_minus)
operator norm bound. -/
theorem twoCapSewnQ_norm_le
    {a : ℝ} (plus minus : OriginalCompactExteriorCap σ a)
    (t : ℂ) :
    ‖twoCapSewnQ σ plus minus t‖ ≤
    twoCapOneSideMassBound (Real.exp (a-plus.b)) +
    twoCapOneSideMassBound (Real.exp (a-minus.b)) := by
  have hPlus :=
    complexFibreActualExteriorBoundedFourierDefectComplex_rankOne_opNorm_le
      plus.C σ plus.hSmooth plus.P plus.A plus.j
        a plus.b plus.hab plus.hA plus.hB
  have hMinus :=
    complexFibreActualExteriorBoundedFourierDefectComplex_rankOne_opNorm_le
      minus.C σ minus.hSmooth minus.P minus.A minus.j
        a minus.b minus.hab minus.hA minus.hB
  have hSew := sewingSandwich_norm_le
    (t.arg : Angle) minus.Q
  calc
    ‖twoCapSewnQ σ plus minus t‖ =
      ‖plus.Q + sewingSandwich (t.arg : Angle) minus.Q‖ := rfl
    _ ≤ ‖plus.Q‖ + ‖sewingSandwich (t.arg : Angle) minus.Q‖ :=
      norm_add_le _ _
    _ ≤ ‖plus.Q‖ + ‖minus.Q‖ :=
      add_le_add_left hSew _
    _ ≤ twoCapOneSideMassBound (Real.exp (a-plus.b)) +
       twoCapOneSideMassBound (Real.exp (a-minus.b)) :=
      add_le_add hPlus hMinus

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
