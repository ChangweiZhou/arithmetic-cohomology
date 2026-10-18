module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSeamRawPairSameSewing
public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalNoncollapse
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology

set_option autoImplicit false

/-!
# REAL FULL-DISK SEWN POINT EQUALITY PRESERVES t AND NEVER COLLAPSES ONE ORIGINAL CURVE

The full physical moving-cut RAW carrier comes from ONE fixed pair
of genuine smooth projective compact complex-fibre curves and
the true t-dependent balanced seam. Its literal sewing map is
defined using the earlier old original `CutGlued` quotient
at nonzero t and the old two-full-curve marked-point Quot at zero.

This source establishes the full relative RAW-to-SEWN map's
necessary global equivalence laws, reusing rather than
re-proving the exact original noncollapse results:

1. Equal sewn points have EXACTLY the same complex parameter t.
   In particular no physical seam pairing crosses two different
   complex values of t.
2. At t=0 both entire original compact curves are uncut.
   Same-component sewing equality is equality of the SAME
   original complex curve point, by the already established
   centralPlus/centralMinus injectivity.
3. Cross-component central sewing equality is possible ONLY
   for the ACTUAL two original marked centers. It is equivalent
   to the t=0 physical seam coordinate triple (0,0,0),
   whose raw pair was previously proved identical to the old
   central marked Quot identification.
4. At nonzero t, each SAME-component sewn equality reduces
   literally to the previous physical fixed-t `inclPlus`
   or `inclMinus` noncollapse theorem. Thus the only
   possible nontrivial global equivalences must be
   CROSS-CURVE seam pairs.

This narrows the remaining physical graph identification to
one exact converse on nonzero t: identify every old original
cross-curve `CutGlued` equality with a triple
  (t,z,w), |z|=|w|=sqrt(|t|), zw=t.
Its forward implication and compactness over arbitrary compact
base sets were already proved. No abstract quotient equality
or axiom of separation is used.

SOURCE ONLY: no Lean/lake compilation, CI, new branch or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance fullEqPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullEqMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Equal REAL original full-disk sewn points must have the
SAME actual complex smoothing parameter, including at zero. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_eq_parameter
    (x y : P.FullRawPoints)
    (h : P.fullRawSewing x = P.fullRawSewing y) :
    x.val.1 = y.val.1 := by
  apply Subtype.ext
  calc
    x.val.1.val = P.extendedParameter (P.fullRawSewing x) :=
      (P.fullRawSewing_parameter x).symm
    _ = P.extendedParameter (P.fullRawSewing y) :=
      congrArg P.extendedParameter h
    _ = y.val.1.val := P.fullRawSewing_parameter y

/-- The complete original central zero sewing equality on
two positive marked/uncut curve points is simply equality
of those original compact-curve points; no same-side
central collapse can be produced by the marked Quot. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlusRaw_noCollapse
    (p q : ComplexRationalPoint P.plus.C σ)
    (h : P.fullRawSewing (P.centralPlusIntoFullRaw p) =
      P.fullRawSewing (P.centralPlusIntoFullRaw q)) :
    p = q := by
  rw [P.fullRawSewing_centralPlus,
    P.fullRawSewing_centralPlus] at h
  exact P.centralPlus_injective (Sum.inr.inj h)

/-- The original full-curve negative central raw inclusion
is independently injective under the same real central Quot. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinusRaw_noCollapse
    (p q : ComplexRationalPoint P.minus.C σ)
    (h : P.fullRawSewing (P.centralMinusIntoFullRaw p) =
      P.fullRawSewing (P.centralMinusIntoFullRaw q)) :
    p = q := by
  rw [P.fullRawSewing_centralMinus,
    P.fullRawSewing_centralMinus] at h
  exact P.centralMinus_injective (Sum.inr.inj h)

/-- The ONLY central cross-component original raw sewing
identifications are the two actual original marked centers. -/
theorem OriginalFixedTwoCurvePlumbing.centralRaw_cross_iff
    (p : ComplexRationalPoint P.plus.C σ)
    (q : ComplexRationalPoint P.minus.C σ) :
    P.fullRawSewing (P.centralPlusIntoFullRaw p) =
        P.fullRawSewing (P.centralMinusIntoFullRaw q) ↔
      p = P.plus.j.center ∧ q = P.minus.j.center := by
  rw [P.fullRawSewing_centralPlus,
    P.fullRawSewing_centralMinus]
  exact P.central_cross_iff p q

/-- The actual t=0 seam point over the REAL original
complex parameter zero exists in the SAME closed compact
balanced-coordinate family. Its two raw endpoints are
the old primitive central marked quotient points. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralPhysicalSeam :
    P.FullPhysicalSeam := by
  refine ⟨(P.fullZero,(0,0)),?_⟩
  change ‖(0 : ℂ)‖ = balancedRadius (0 : ℂ) ∧
    ‖(0 : ℂ)‖ = balancedRadius (0 : ℂ) ∧
    (0 : ℂ) * (0 : ℂ) = 0
  simp [balancedRadius]

/-- Central cross-component full original sewn equality is
exactly the ordered physical zero-parameter seam pair,
with both points drawn from the SAME old projective curves. -/
theorem OriginalFixedTwoCurvePlumbing.centralRaw_cross_eq_seam
    (p : ComplexRationalPoint P.plus.C σ)
    (q : ComplexRationalPoint P.minus.C σ)
    (h : P.fullRawSewing (P.centralPlusIntoFullRaw p) =
      P.fullRawSewing (P.centralMinusIntoFullRaw q)) :
    P.centralPlusIntoFullRaw p =
        P.fullSeamPlusRaw P.centralPhysicalSeam ∧
      P.centralMinusIntoFullRaw q =
        P.fullSeamMinusRaw P.centralPhysicalSeam := by
  obtain ⟨hp,hq⟩ := (P.centralRaw_cross_iff p q).mp h
  subst p
  subst q
  have hSeam :=
    P.fullSeamRawPair_at_zero P.centralPhysicalSeam rfl
  exact ⟨hSeam.1.symm,hSeam.2.symm⟩

/-- At nonzero t, physical sewing on the SAME positive
original cut component inherits exactly the previously
proved fixed-t quotient injection, without a new theorem
about an arbitrary model surface. -/
theorem OriginalFixedTwoCurvePlumbing.oldPlusRaw_noCollapse
    (t : P.Parameter)
    (p q : (P.fibreData t.val t.property).plus.CutPoint)
    (h : P.fullRawSewing
        (P.oldRawIntoFullRaw
          ⟨t,Sum.inl p⟩) =
        P.fullRawSewing
          (P.oldRawIntoFullRaw ⟨t,Sum.inl q⟩)) :
    p = q := by
  rw [P.fullRawSewing_old,P.fullRawSewing_old] at h
  have hOld : (P.fibreData t.val t.property).inclPlus p =
      (P.fibreData t.val t.property).inclPlus q :=
    sigma_mk_injective (Sum.inl.inj h)
  exact (P.fibreData t.val t.property).inclPlus_injective hOld

theorem OriginalFixedTwoCurvePlumbing.oldMinusRaw_noCollapse
    (t : P.Parameter)
    (p q : (P.fibreData t.val t.property).minus.CutPoint)
    (h : P.fullRawSewing
        (P.oldRawIntoFullRaw
          ⟨t,Sum.inr p⟩) =
        P.fullRawSewing
          (P.oldRawIntoFullRaw ⟨t,Sum.inr q⟩)) :
    p = q := by
  rw [P.fullRawSewing_old,P.fullRawSewing_old] at h
  have hOld : (P.fibreData t.val t.property).inclMinus p =
      (P.fibreData t.val t.property).inclMinus q :=
    sigma_mk_injective (Sum.inl.inj h)
  exact (P.fibreData t.val t.property).inclMinus_injective hOld

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
