module

public import RequestProject.DRR.Divisor.CurveInsertionH0Naturality
public import RequestProject.DRR.Divisor.DoubleTwistCommutation

/-!
# Two original Cartier insertions on the UNCHANGED S6 Čech complex

The established single-divisor insertion constructs the original kernel
inclusion and its actual finite Čech model. The existing
`commonCechTruncationMap_comp` proves that successive insertions act
on those same original S6 cochains and cycle modules by the composite
of the TWO geometric sheaf injections.

There is NO assumption that kernel or middle H¹ vanish. The resulting
chain map retains the full H¹ quotient.

The separately constructed `doubleTwistDownCommutes` gives an actual
isomorphism of the two opposite kernel-twist orders. The final S6
exchange is reduced here to one SPECIFIC commutative square of the
original sheaf injections. That square's geometric proof from the
ideal-multiplication maps, the supported quotient comparisons and the
Koszul sign are not supplied by this module.

This is not a CUBE or determinant isometry. The source has NOT been
typechecked or audited by Lean.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- ORIGINAL geometric inclusion N(-F)(-E) → N: insert E into
N(-F), then insert F into N. -/
def originalOrderedSheafInjection (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) (N : C.X.Modules) :
    twistDown E.ι (twistDown F.ι N) ⟶ N :=
  (insertionSequence E.ι (twistDown F.ι N)).f ≫
    (insertionSequence F.ι N).f

/-- The SAME original composite inclusion on the actual S6 Čech
truncation, with its original degree-one cycle module. -/
def originalOrderedCechInjection (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) (N : C.X.Modules) :
    TwoTermHom
      (commonCechTruncation C (twistDown E.ι (twistDown F.ι N)))
      (commonCechTruncation C N) :=
  commonCechTruncationMap C (originalOrderedSheafInjection C E F N)

/-- The constructed two-stage S6 map equals the composition of the
TWO original ambient geometric insertion maps, not an arbitrarily
chosen cohomological or determinant comparison. -/
theorem originalOrderedCechInjection_eq_twoStage
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalOrderedCechInjection C E F N =
      (ExtensionModel.ambientInjection (curveInsertionExact C F N hN)).comp
        (ExtensionModel.ambientInjection
          (curveInsertionExact C E (twistDown F.ι N)
            (locallyRankOne_twistDown F.ι N F.cartier hN))) := by
  unfold originalOrderedCechInjection originalOrderedSheafInjection
  rw [commonCechTruncationMap_comp,
    ← curveInsertionExact_injection C F N hN,
    ← curveInsertionExact_injection C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)]

/-- On actual H0 the two-stage S6 injection agrees with composition
of the two independent geometric cohomology inclusions. No finite
model substitution or H¹-acyclicity is involved. -/
theorem originalOrderedCechInsertionH0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0
      (commonCechTruncation C (twistDown E.ι (twistDown F.ι N)))) :
    commonCechTruncationH0 C N
      ((originalOrderedCechInjection C E F N).H0map x) =
    acyclicInsertionInjection F N
      (acyclicInsertionInjection E (twistDown F.ι N)
        (commonCechTruncationH0 C
          (twistDown E.ι (twistDown F.ι N)) x)) := by
  let hNF : LocallyRankOne (twistDown F.ι N) :=
    locallyRankOne_twistDown F.ι N F.cartier hN
  have hE := curveInsertionH0_injection C E (twistDown F.ι N) hNF x
  have hF := curveInsertionH0_injection C F N hN
    ((ExtensionModel.ambientInjection
      (curveInsertionExact C E (twistDown F.ι N) hNF)).H0map x)
  rw [originalOrderedCechInjection_eq_twoStage]
  change
    commonCechTruncationH0 C N
      ((ExtensionModel.ambientInjection
          (curveInsertionExact C F N hN)).H0map
        ((ExtensionModel.ambientInjection
          (curveInsertionExact C E (twistDown F.ι N) hNF)).H0map x)) = _
  exact hF.trans (congrArg (acyclicInsertionInjection F N) hE)
  exact hN

/-- The first actual quotient restriction vanishes on the original
double kernel. This is the genuine exactness of the ORIGINAL E
insertion, including its finite-flat geometric support H0. -/
theorem originalOrderedCechFirstRestriction_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0
      (commonCechTruncation C (twistDown E.ι (twistDown F.ι N)))) :
    curveInsertionQuotientH0 C E (twistDown F.ι N)
      ((ExtensionModel.ambientProjection
        (curveInsertionExact C E (twistDown F.ι N)
          (locallyRankOne_twistDown F.ι N F.cartier hN))).H0map
        ((ExtensionModel.ambientInjection
          (curveInsertionExact C E (twistDown F.ι N)
            (locallyRankOne_twistDown F.ι N F.cartier hN))).H0map x)) = 0 := by
  let hNF : LocallyRankOne (twistDown F.ι N) :=
    locallyRankOne_twistDown F.ι N F.cartier hN
  rw [curveInsertionH0_projection C E (twistDown F.ι N) hNF]
  rw [curveInsertionH0_injection C E (twistDown F.ι N) hNF]
  exact (acyclicInsertionRestriction_exact E (twistDown F.ι N) hNF).apply_apply_eq_zero _

/-- After both genuine inclusions, the original restriction to the
LAST divisor F vanishes on the true H0 of the double Cartier kernel.
This is the source-level quotient-filtration zero square, and does not
assume H1 vanishing for the kernel or original coefficient N. -/
theorem originalOrderedCechLastRestriction_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0
      (commonCechTruncation C (twistDown E.ι (twistDown F.ι N)))) :
    curveInsertionQuotientH0 C F N
      ((ExtensionModel.ambientProjection
        (curveInsertionExact C F N hN)).H0map
        ((originalOrderedCechInjection C E F N).H0map x)) = 0 := by
  rw [curveInsertionH0_projection C F N hN]
  rw [originalOrderedCechInsertionH0 C E F N hN]
  exact (acyclicInsertionRestriction_exact F N hN).apply_apply_eq_zero _

/-- One SPECIFIC original-sheaf multiplication square implies
commutativity of the two actual original S6 Čech chain maps.
The sole premise is an equation between the already constructed
geometric sheaf injections, NOT the CUBE/DRR conclusion.
Proving this precise sheaf square remains separate. -/
theorem originalOrderedCech_exchange_of_originalSheafSquare
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (hSquare :
      (doubleTwistDownCommutes C E F N hN).hom ≫
        originalOrderedSheafInjection C F E N =
          originalOrderedSheafInjection C E F N) :
    originalOrderedCechInjection C E F N =
      (originalOrderedCechInjection C F E N).comp
        (commonCechTruncationMap C
          (doubleTwistDownCommutes C E F N hN).hom) := by
  unfold originalOrderedCechInjection
  rw [← commonCechTruncationMap_comp]
  exact congrArg (commonCechTruncationMap C) hSquare.symm

end ArithCoh.DRR.Divisor
