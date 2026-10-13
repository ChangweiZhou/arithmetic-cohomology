module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenChart
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreSource
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedFamilyCompactness

set_option autoImplicit false

/-!
# BOTH ORIGINAL FIXED COMPACT-CURVE CORES NOW EXTEND AS POINT MAPS THROUGH t=0

The original noncentral Wentworth family had two genuine
fixed open exterior core embeddings
  D* × (C_plus minus its initial closed marked disk)
  D* × (C_minus minus its initial closed marked disk).
Their relative chosen complex curve charts were already
proved source-level analytic on the entire punctured
family. The newly constructed original analytic node
chart now extends across t=0 as an actual open embedding
into the ONE extended topological total family.

To complete the global analytic atlas on the extended
family, the two OLD original compact-curve core regions
must also survive at t=0, with the SAME points and
unchanged chosen local charts. It would be mathematically
wrong to use only an isolated central Quot or to choose
a new model surface at zero.

This module creates the genuine UNPUNCTURED base disk
  D = {t:ℂ | |t|<exp(2*a0)}
and, from the SAME two original projective compact curves,
the two fixed product regions
  D×originalPlusFixedExterior,
  D×originalMinusFixedExterior.

The original total point maps are defined literally:
  t!=0: the PREVIOUS already constructed noncentral
        original fixed-core point at EXACTLY t;
  t=0:  the original full-curve marked central Quot
        component point represented by the SAME compact
        projective complex-fibre point.

Both maps preserve the SAME COMPLEX deformation
parameter, including at t=0. Their restrictions to
the punctured disk and the central fibre equal the
already constructed old original maps, by literal
case analysis. There is no extra t-dependent curve
or boundary atlas choice.

The first subsequent gate is to prove these whole-disk
old-core maps are OPEN EMBEDDINGS into the NEW final
extended topology, using the already source-proved
central node local open chart. Then lift the unchanged
old chosen charts with base coordinate t across zero.

The present file makes NO assertion of globally
analytic/sheaf gluing, central properness or flatness.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- The ACTUAL UNPUNCTURED original complex
smoothing parameter disk, with t=0 now included. -/
def OriginalFixedTwoCurvePlumbing.fullAdmissible
    (t : ℂ) : Prop :=
  ‖t‖ < (Real.exp a0)^2

/-- Unlike the old parameter space, this base contains 0
and is genuinely OPEN in the original complex topology. -/
theorem OriginalFixedTwoCurvePlumbing.fullAdmissible_isOpen :
    IsOpen {t : ℂ | P.fullAdmissible t} := by
  have hEq : {t : ℂ | P.fullAdmissible t} =
      Metric.ball (0 : ℂ) ((Real.exp a0)^2) := by
    ext t
    simp only [OriginalFixedTwoCurvePlumbing.fullAdmissible,
      Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
  rw [hEq]
  exact Metric.isOpen_ball

/-- Actual complex base points t, including the central
parameter t=0, in the SAME old initial marked-radius disk. -/
abbrev OriginalFixedTwoCurvePlumbing.FullParameter :=
  {t : ℂ // P.fullAdmissible t}

/-- The central complex zero parameter actually belongs
to the fixed original full parameter disk. -/
def OriginalFixedTwoCurvePlumbing.fullZero :
    P.FullParameter :=
  ⟨0,by
    change ‖(0 : ℂ)‖ < (Real.exp a0)^2
    simp [Real.exp_pos]⟩

/-- Every noncentral old original parameter includes in
the new original unpunctured disk with the SAME complex t. -/
def OriginalFixedTwoCurvePlumbing.noncentralToFull
    (t : P.Parameter) : P.FullParameter :=
  ⟨t.val,t.property.2⟩

/-- The ACTUAL unpunctured positive core source is
the product of the real original COMPLEX full disk and
the original unchanged compact-curve open exterior. -/
abbrev OriginalFixedTwoCurvePlumbing.ExtendedPlusCore :=
  P.FullParameter ×
    {p : ComplexRationalPoint P.plus.C σ //
      p ∈ P.plus.originalExteriorOpen}

/-- The independently original negative fixed exterior
uses the SAME new full complex parameter disk. -/
abbrev OriginalFixedTwoCurvePlumbing.ExtendedMinusCore :=
  P.FullParameter ×
    {q : ComplexRationalPoint P.minus.C σ //
      q ∈ P.minus.originalExteriorOpen}

/-- Actual extended ORIGINAL positive fixed exterior
curve point, with the SAME compact projective point
on both sides of t=0. At t!=0 reuse the already
constructed physical sewing quotient point; at zero
use the original full-curve marked-node central Quot. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
    (x : P.ExtendedPlusCore) : P.ExtendedPoints := by
  by_cases ht : x.1.val ≠ 0
  · let t : P.Parameter := ⟨x.1.val,ht,x.1.property⟩
    exact Sum.inl (P.fixedPlusCoreIntoTotal (t,x.2))
  · exact Sum.inr (P.centralPlus x.2.val)

/-- The SAME literal original construction for the other
old independent original compact negative complex curve. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
    (x : P.ExtendedMinusCore) : P.ExtendedPoints := by
  by_cases ht : x.1.val ≠ 0
  · let t : P.Parameter := ⟨x.1.val,ht,x.1.property⟩
    exact Sum.inl (P.fixedMinusCoreIntoTotal (t,x.2))
  · exact Sum.inr (P.centralMinus x.2.val)

/-- Relative first complex coordinate t is preserved
EXACTLY by the positive original full-disk core
map, including the central original compact curve. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_parameter
    (x : P.ExtendedPlusCore) :
    P.extendedParameter (P.extendedPlusCoreIntoTotal x) =
      x.1.val := by
  unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
  split_ifs with ht
  · rfl
  · have hz : x.1.val = 0 := of_not_not ht
    exact hz.symm

theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_parameter
    (x : P.ExtendedMinusCore) :
    P.extendedParameter (P.extendedMinusCoreIntoTotal x) =
      x.1.val := by
  unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
  split_ifs with ht
  · rfl
  · have hz : x.1.val = 0 := of_not_not ht
    exact hz.symm

/-- At the literal old ORIGINAL noncentral parameter t,
the extended plus-core inclusion RESTRICTS to the PREVIOUS
actual physical sewing quotient core map, not a newly
identified isomorphic copy of it. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_old
    (x : P.FixedPlusCore) :
    P.extendedPlusCoreIntoTotal
      (P.noncentralToFull x.1,x.2) =
      Sum.inl (P.fixedPlusCoreIntoTotal x) := by
  unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
  simp only [dif_pos x.1.property.1]

theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_old
    (x : P.FixedMinusCore) :
    P.extendedMinusCoreIntoTotal
      (P.noncentralToFull x.1,x.2) =
      Sum.inl (P.fixedMinusCoreIntoTotal x) := by
  unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
  simp only [dif_pos x.1.property.1]

/-- At t=0 the ACTUAL extended plus-core map is the
SAME old full original central compact-curve point
in the already constructed marked-node Quot. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_zero
    (p : {x : ComplexRationalPoint P.plus.C σ //
      x ∈ P.plus.originalExteriorOpen}) :
    P.extendedPlusCoreIntoTotal (P.fullZero,p) =
      Sum.inr (P.centralPlus p.val) := by
  unfold OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal
  simp only [dif_neg (by simp)]

theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_zero
    (q : {x : ComplexRationalPoint P.minus.C σ //
      x ∈ P.minus.originalExteriorOpen}) :
    P.extendedMinusCoreIntoTotal (P.fullZero,q) =
      Sum.inr (P.centralMinus q.val) := by
  unfold OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal
  simp only [dif_neg (by simp)]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
