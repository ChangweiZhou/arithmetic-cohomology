module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreAnalyticTransitions
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMinusCoreNeckAnalytic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition

set_option autoImplicit false

/-!
# TRUE ORIGINAL JOINT RECIPROCAL AS A HOLOMORPHIC OPEN PARTIAL HOMEOMORPHISM

The old real original fixed-t plumbing reciprocal was
already constructed as an open holomorphic partial
homeomorphism of the punctured complex coordinate plane.

For a RELATIVE holomorphic family, the actual coordinate
transition MUST be jointly holomorphic in the complex
smoothing parameter t as well as in the curve coordinate.
Here it is literally
    (t,z) ↦ (t,t/z),
not a real angular reversal or anti-holomorphic conjugate.

On the ACTUAL open set where BOTH t and z are nonzero,
this is an involution: t/(t/z)=z. Its source and target
are the SAME genuine open subset of ℂ².

This file constructs an honest Mathlib
  OpenPartialHomeomorph (ℂ×ℂ) (ℂ×ℂ),
with the two directions both equal to this real original
complex function, continuous and open in both coordinates.
It also proves ANALYTICITY of both directions on the
ENTIRE actual punctured source using complex
`AnalyticAt.fst`, `AnalyticAt.snd`, `AnalyticAt.div`
and `AnalyticAt.prod`.

A general lemma proves that the composition of two
analytic genuine open partial homeomorphisms is
analytic on the ACTUAL source of their composition.
This will allow the negative old chosen-chart / new
joint neck inverse to be compared to an explicitly
constructed holomorphic partial map, rather than an
unjustified inverse-function regularity assertion.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- Actual joint open source of the original relative
complex reciprocal (t,z) -> (t,t/z). Both complex
coordinates must be nonzero, not merely the real angle. -/
def originalJointReciprocalDomain : Set (ℂ × ℂ) :=
  {tz | tz.1 ≠ 0 ∧ tz.2 ≠ 0}

/-- The original relative reciprocal is the SAME map
in both directions, because t/(t/z)=z for t,z != 0.
This is an ACTUAL complex two-variable open partial
homeomorphism and not a formal boundary isometry. -/
noncomputable def originalJointReciprocalOpenPartial :
    OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := fun tz => (tz.1,tz.1/tz.2)
  invFun := fun tz => (tz.1,tz.1/tz.2)
  source := originalJointReciprocalDomain
  target := originalJointReciprocalDomain
  map_source' := by
    intro tz hz
    exact ⟨hz.1,div_ne_zero hz.1 hz.2⟩
  map_target' := by
    intro tz hz
    exact ⟨hz.1,div_ne_zero hz.1 hz.2⟩
  left_inv' := by
    intro tz hz
    apply Prod.ext
    · rfl
    · exact plumbingExchange_involutive tz.1 tz.2 hz.1 hz.2
  right_inv' := by
    intro tz hz
    apply Prod.ext
    · rfl
    · exact plumbingExchange_involutive tz.1 tz.2 hz.1 hz.2
  open_source := by
    have hU : IsOpen ({z : ℂ | z ≠ 0}) :=
      (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
    change IsOpen
      ((Prod.fst ⁻¹' {z : ℂ | z ≠ 0}) ∩
        (Prod.snd ⁻¹' {z : ℂ | z ≠ 0}))
    exact (hU.preimage continuous_fst).inter
      (hU.preimage continuous_snd)
  open_target := by
    have hU : IsOpen ({z : ℂ | z ≠ 0}) :=
      (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
    change IsOpen
      ((Prod.fst ⁻¹' {z : ℂ | z ≠ 0}) ∩
        (Prod.snd ⁻¹' {z : ℂ | z ≠ 0}))
    exact (hU.preimage continuous_fst).inter
      (hU.preimage continuous_snd)
  continuousOn_toFun := by
    intro tz hz
    exact (continuousAt_fst.prodMk
      (continuousAt_fst.div continuousAt_snd hz.2)).continuousWithinAt
  continuousOn_invFun := by
    intro tz hz
    exact (continuousAt_fst.prodMk
      (continuousAt_fst.div continuousAt_snd hz.2)).continuousWithinAt

/-- The real original relative reciprocal's function is
literally (t,z)→(t,t/z), on its whole domain. -/
theorem originalJointReciprocalOpenPartial_apply
    (tz : ℂ × ℂ) :
    originalJointReciprocalOpenPartial tz =
      (tz.1,tz.1/tz.2) := rfl

/-- Both complex variables of the REAL original
reciprocal coordinate change are jointly analytic,
with no isolated-fibre substitution. -/
theorem originalJointReciprocalOpenPartial_analytic :
    AnalyticOnNhd ℂ originalJointReciprocalOpenPartial
      originalJointReciprocalOpenPartial.source := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change AnalyticAt ℂ
    (fun tz : ℂ × ℂ => (tz.1,tz.1/tz.2)) (t,z)
  exact analyticAt_fst.prod
    (analyticAt_fst.div analyticAt_snd hz)

/-- Its genuine inverse is the SAME holomorphic
complex function on the SAME punctured source. -/
theorem originalJointReciprocalOpenPartial_symm_analytic :
    AnalyticOnNhd ℂ originalJointReciprocalOpenPartial.symm
      originalJointReciprocalOpenPartial.target := by
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change AnalyticAt ℂ
    (fun tz : ℂ × ℂ => (tz.1,tz.1/tz.2)) (t,z)
  exact analyticAt_fst.prod
    (analyticAt_fst.div analyticAt_snd hz)

/-- ACTUAL COMPLEX-ANALYTIC COMPOSITION of two genuine
relative partial homeomorphism charts, on the precise
open source inherited from their original chart sources.
No abstract inverse analyticity assertion is needed. -/
theorem analyticTransition_originalRelativeTrans
    (A B : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    (hA : AnalyticOnNhd ℂ A A.source)
    (hB : AnalyticOnNhd ℂ B B.source) :
    AnalyticOnNhd ℂ (A.trans B) (A.trans B).source := by
  intro w hw
  change AnalyticAt ℂ (fun x : ℂ × ℂ => B (A x)) w
  exact (hB (A w) hw.2).comp (hA w hw.1)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
