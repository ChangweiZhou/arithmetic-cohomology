module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreOpenEmbeddings

set_option autoImplicit false

/-!
# NO COLLAPSE OF EITHER ORIGINAL FULL-DISK CURVE CORE ACROSS THE CENTRAL NODE

The repaired global t=0 topology now includes as genuine gluing
sources BOTH products of the original unpunctured complex t-disk
with the unchanged positive/negative original fixed open exteriors.

Continuity follows from that new final topology, but injectivity
is a separate ORIGINAL-geometric fact, independent of any topology.

If two old projective-curve exterior points have the same image
in the one extended sewn family, their ORIGINAL complex parameter
must be equal (the actual parameter map is unchanged).
At nonzero parameter their images belong to the OLD physical
sewn quotient: the previously proved original fixed-plus or
fixed-minus noncollapse implies equality of the same original
projective curve point. At t=0 their images belong to the old
central marked Quot: its previously proved original full-curve
plus and minus inclusion maps are separately injective.

There can be NO cross-parameter collapse; the real t coordinate
is preserved by the same actual old and central constructions.
No abstract `IsEmbedding` assumption is made.

These injectivity results are valid for BOTH the old three-piece
and corrected five-piece extended topologies because the
underlying original point carrier is definitionally unchanged.
The remaining topological obligation is OPENNESS of arbitrary
original full-disk core image subsets IN THE CORRECTED topology,
with its new five original geometric source tests.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance noCollapsePlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance noCollapseMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Same image of the true original full-disk PLUS compact-curve
exterior points forces the EXACT same original complex parameter,
including over t=0; this is not a statement about a freely
reparametrized normalization of the base disk. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCore_image_same_parameter
    (x y : P.ExtendedPlusCore)
    (heq : P.extendedPlusCoreIntoTotal x =
      P.extendedPlusCoreIntoTotal y) :
    x.1.val = y.1.val := by
  calc
    x.1.val = P.extendedParameter (P.extendedPlusCoreIntoTotal x) :=
      (P.extendedPlusCore_parameter x).symm
    _ = P.extendedParameter (P.extendedPlusCoreIntoTotal y) :=
      congrArg P.extendedParameter heq
    _ = y.1.val := P.extendedPlusCore_parameter y

/-- Same ORIGINAL negative fixed-core sewn point forces the
same complex smoothing parameter, including at the node. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCore_image_same_parameter
    (x y : P.ExtendedMinusCore)
    (heq : P.extendedMinusCoreIntoTotal x =
      P.extendedMinusCoreIntoTotal y) :
    x.1.val = y.1.val := by
  calc
    x.1.val = P.extendedParameter (P.extendedMinusCoreIntoTotal x) :=
      (P.extendedMinusCore_parameter x).symm
    _ = P.extendedParameter (P.extendedMinusCoreIntoTotal y) :=
      congrArg P.extendedParameter heq
    _ = y.1.val := P.extendedMinusCore_parameter y

/-- GENUINE original unpunctured PLUS fixed projective
curve exterior point map has no collapse, including
the central original two-curve marked Quot at t=0.
The proof uses the OLD real original noncentral
fixed-plus-core injectivity on D* and the old original
central full-curve plus inclusion injection at zero. -/
theorem OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal_injective :
    Function.Injective P.extendedPlusCoreIntoTotal := by
  rintro ⟨t,p⟩ ⟨s,q⟩ heq
  have hts : t.val = s.val :=
    P.extendedPlusCore_image_same_parameter (t,p) (s,q) heq
  have hts' : t = s := Subtype.ext hts
  subst s
  by_cases ht : t.val ≠ 0
  · let oldt : P.Parameter := ⟨t.val,ht,t.property⟩
    have hOld : P.fixedPlusCoreIntoTotal (oldt,p) =
        P.fixedPlusCoreIntoTotal (oldt,q) := by
      have he := heq
      simp only [OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal,
        dif_pos ht] at he
      exact Sum.inl.inj he
    have hPQ := congrArg Prod.snd
      (P.fixedPlusCoreIntoTotal_injective hOld)
    exact congrArg (fun u => (t,u)) hPQ
  · have hCentral : P.centralPlus p.val =
        P.centralPlus q.val := by
      have he := heq
      simp only [OriginalFixedTwoCurvePlumbing.extendedPlusCoreIntoTotal,
        dif_neg ht] at he
      exact Sum.inr.inj he
    have hPQ : p = q := Subtype.ext
      (P.centralPlus_injective hCentral)
    exact congrArg (fun u => (t,u)) hPQ

/-- INJECTIVITY for the independent unchanged negative
compact original curve full-disk exterior map, using
its own previously source-proved physical noncentral
sewing injection and original central marked Quot injection. -/
theorem OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal_injective :
    Function.Injective P.extendedMinusCoreIntoTotal := by
  rintro ⟨t,p⟩ ⟨s,q⟩ heq
  have hts : t.val = s.val :=
    P.extendedMinusCore_image_same_parameter (t,p) (s,q) heq
  have hts' : t = s := Subtype.ext hts
  subst s
  by_cases ht : t.val ≠ 0
  · let oldt : P.Parameter := ⟨t.val,ht,t.property⟩
    have hOld : P.fixedMinusCoreIntoTotal (oldt,p) =
        P.fixedMinusCoreIntoTotal (oldt,q) := by
      have he := heq
      simp only [OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal,
        dif_pos ht] at he
      exact Sum.inl.inj he
    have hPQ := congrArg Prod.snd
      (P.fixedMinusCoreIntoTotal_injective hOld)
    exact congrArg (fun u => (t,u)) hPQ
  · have hCentral : P.centralMinus p.val =
        P.centralMinus q.val := by
      have he := heq
      simp only [OriginalFixedTwoCurvePlumbing.extendedMinusCoreIntoTotal,
        dif_neg ht] at he
      exact Sum.inr.inj he
    have hPQ : p = q := Subtype.ext
      (P.centralMinus_injective hCentral)
    exact congrArg (fun u => (t,u)) hPQ

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
