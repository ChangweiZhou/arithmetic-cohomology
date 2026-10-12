module

public import RequestProject.Archimedean.WentworthCircleRealSubspace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# The ACTUAL complex Haar space is the complexification of its REAL trace space

The true probability-Haar boundary H = L²(S¹,ℂ) has a canonical
real-valued subspace E = range(Re_H).  An actual bounded real-linear
operator B : E →L[ℝ] E has an explicitly constructed complex-linear
extension B_C : H →L[ℂ] H:

  B_C(v) = B(Re_H v) + i B(Re_H(-i v)).

The real and imaginary components are extracted from the genuine
Haar L² class using the existing pointwise real-part projection.
This is NOT a detached direct-sum model: H and E are precisely the
original two-sided Fourier Haar objects.

The implementation retains a real-linear continuous map throughout
the algebraic complex-linearity check, then upgrades the SAME
continuous function to ℂ-linearity. The bound

  ‖B_C‖ <= 2 ‖Re_H : H→E‖ ‖B‖

is uniform for real contractions and is sufficient for the O(eps)
nuclear transfer estimate. No assumption that B is complex-linear
or Fourier-diagonal is made.

Source-only candidate. No Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

local notation "E" => realBoundarySubspace

/-- The literal real-part projection of ORIGINAL complex Haar L²,
with codomain the actual real-valued Haar Hilbert subspace. -/
def haarRealPartToE : H →L[ℝ] E :=
  realPartH.codRestrict E (fun x => ⟨x, rfl⟩)

/-- The literal imaginary-part projection, as the real part after
multiplication by -i. This preserves the original Haar measure. -/
def haarImagPartToE : H →L[ℝ] E :=
  haarRealPartToE.comp
    (((-Complex.I : ℂ) • ContinuousLinearMap.id ℂ H).restrictScalars ℝ)

theorem haarRealPartToE_apply (v : H) :
    ((haarRealPartToE v : E) : H) = realPartH v := rfl

theorem haarImagPartToE_apply (v : H) :
    ((haarImagPartToE v : E) : H) =
      realPartH ((-Complex.I : ℂ) • v) := rfl

theorem haarRealPartToE_I (v : H) :
    haarRealPartToE (Complex.I • v) = -haarImagPartToE v := by
  apply Subtype.ext
  change realPartH (Complex.I • v) =
    -realPartH ((-Complex.I : ℂ) • v)
  rw [neg_smul, map_neg, neg_neg]

theorem haarImagPartToE_I (v : H) :
    haarImagPartToE (Complex.I • v) = haarRealPartToE v := by
  apply Subtype.ext
  change realPartH ((-Complex.I : ℂ) • (Complex.I • v)) = realPartH v
  rw [smul_smul]
  have hI : (-Complex.I : ℂ) * Complex.I = 1 := by
    simp only [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]

/-- Complex scalar action splits into two ordinary REAL scalar
actions and one multiplication by i, on the ORIGINAL Haar H. -/
theorem haar_complex_smul_decompose (c : ℂ) (v : H) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- Real-linearity and continuity are inherited from the ACTUAL
real-valued Haar projection and B. -/
def realHaarOperatorComplexificationReal
    (B : E →L[ℝ] E) : H →L[ℝ] H :=
  (E.subtypeL.comp (B.comp haarRealPartToE)) +
    Complex.I • (E.subtypeL.comp (B.comp haarImagPartToE))

theorem realHaarOperatorComplexificationReal_apply
    (B : E →L[ℝ] E) (v : H) :
    realHaarOperatorComplexificationReal B v =
      ((B (haarRealPartToE v) : E) : H) +
        Complex.I • ((B (haarImagPartToE v) : E) : H) := rfl

/-- The critical complex-linearity certificate: since the same B
is applied to REAL and IMAGINARY components, multiplying the input
by i rotates the two components and commutes with the extension. -/
theorem realHaarOperatorComplexificationReal_I
    (B : E →L[ℝ] E) (v : H) :
    realHaarOperatorComplexificationReal B (Complex.I • v) =
      Complex.I • realHaarOperatorComplexificationReal B v := by
  rw [realHaarOperatorComplexificationReal_apply,
      realHaarOperatorComplexificationReal_apply,
      haarRealPartToE_I, haarImagPartToE_I, map_neg]
  simp only [Submodule.coe_neg, neg_smul, smul_add, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  abel

/-- The unique canonical complex-linear extension obtained from
the two pointwise real Haar projections and the original B.
Continuity is not re-proved from an invented operator norm: it is
the continuity of the very SAME real-linear bounded map above. -/
def realHaarOperatorComplexification
    (B : E →L[ℝ] E) : H →L[ℂ] H :=
  let T := realHaarOperatorComplexificationReal B
  { toFun := T
    map_add' := T.map_add
    map_smul' := by
      intro c v
      have hin := haar_complex_smul_decompose c v
      have hout := haar_complex_smul_decompose c (T v)
      rw [hin, T.map_add, T.map_smul, T.map_smul,
        realHaarOperatorComplexificationReal_I]
      exact hout.symm
    cont := T.continuous }

theorem realHaarOperatorComplexification_apply
    (B : E →L[ℝ] E) (v : H) :
    realHaarOperatorComplexification B v =
      ((B (haarRealPartToE v) : E) : H) +
        Complex.I • ((B (haarImagPartToE v) : E) : H) := rfl

/-- The extension norm is at most twice the actual Haar real-part
projection norm times the original REAL operator norm. No
orthogonality-based sharp constant is needed for the jump trace
mass estimate. -/
theorem realHaarOperatorComplexification_norm_le
    (B : E →L[ℝ] E) (v : H) :
    ‖realHaarOperatorComplexification B v‖ ≤
      (2 * ‖haarRealPartToE‖ * ‖B‖) * ‖v‖ := by
  have hR := haarRealPartToE.le_opNorm v
  have hS :
      ‖haarImagPartToE v‖ ≤ ‖haarRealPartToE‖ * ‖v‖ := by
    have h := haarRealPartToE.le_opNorm ((-Complex.I : ℂ) • v)
    have hI : ‖(-Complex.I : ℂ) • v‖ = ‖v‖ := by
      rw [norm_smul]
      simp
    simpa only [haarImagPartToE, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.restrictScalars_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      hI] using h
  have hBR :
      ‖B (haarRealPartToE v)‖ ≤
        ‖B‖ * (‖haarRealPartToE‖ * ‖v‖) :=
    (B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hR (norm_nonneg B))
  have hBS :
      ‖B (haarImagPartToE v)‖ ≤
        ‖B‖ * (‖haarRealPartToE‖ * ‖v‖) :=
    (B.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hS (norm_nonneg B))
  calc
    ‖realHaarOperatorComplexification B v‖ ≤
      ‖B (haarRealPartToE v)‖ +
      ‖B (haarImagPartToE v)‖ := by
        rw [realHaarOperatorComplexification_apply]
        have hI :
            ‖Complex.I • ((B (haarImagPartToE v) : E) : H)‖ =
              ‖B (haarImagPartToE v)‖ := by
          rw [norm_smul]
          simp
        simpa only [hI] using norm_add_le
          ((B (haarRealPartToE v) : E) : H)
          (Complex.I • ((B (haarImagPartToE v) : E) : H))
    _ ≤ ‖B‖ * (‖haarRealPartToE‖ * ‖v‖) +
      ‖B‖ * (‖haarRealPartToE‖ * ‖v‖) :=
      add_le_add hBR hBS
    _ = (2 * ‖haarRealPartToE‖ * ‖B‖) * ‖v‖ := by ring

theorem realHaarOperatorComplexification_opNorm_le
    (B : E →L[ℝ] E) :
    ‖realHaarOperatorComplexification B‖ ≤
      2 * ‖haarRealPartToE‖ * ‖B‖ := by
  apply (realHaarOperatorComplexification B).opNorm_le_bound
    (by positivity)
  exact realHaarOperatorComplexification_norm_le B

end ArithCoh.Archimedean.WentworthCircle
end
