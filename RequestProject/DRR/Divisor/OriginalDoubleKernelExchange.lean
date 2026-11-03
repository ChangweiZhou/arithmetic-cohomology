module

public import RequestProject.DRR.Divisor.NestedIdealActionSheafExchange
public import RequestProject.DRR.Divisor.OriginalDoubleTwistSwapAgreement
public import RequestProject.DRR.Divisor.DoubleKernelActionNaturality

/-!
# Original DOUBLE-CARTIER KERNEL inclusion exchange on genuine sheaf maps

All needed underlying original maps have now been constructed:

1. `twistDownTensorIso` followed by the original Cartier kernel
   inclusion IS sheafified ideal multiplication (Round 16).
2. `originalOrderedSheafInjection_doubleTensorAction` identifies the
   ENTIRE double original insertion with two nested actions (Round 17).
3. The old common-frame tensor commutor equals the normalized genuine
   sheafified symmetry (Round 18).
4. The old frame-built associator has the correct nested pure-section
   normalization, and the nested action exchange is proved as equality
   of WHOLE SHEAF MAPS by local sheaf descent (this round).

This file conjugates that entire nested-action exchange back to the
ORIGINAL arithmetic curve double kernel, using exactly the original
two `twistDownTensorIso` maps. It then applies the already proved
`commonCechTruncationMap_comp` reducer to obtain the actual
ORIGINAL S6 smart-truncation chain-map exchange.

No new Picard-class equality, arbitrary determinant scalar, H¹
vanishing or abstract CUBE is assumed.

This closes the D2 SOURCE-KERNEL/S6 CHAIN-MAP EXCHANGE only as
UNCOMPILED Lean source candidates. The original *supported quotient
determinant* filtration, Koszul sign, actual two-stage
`arithmeticInsertion` map comparison, canonical graded
CUBE/VAR, embedding independence and geometric base change remain OPEN.
No Lean compilation or axiom audit has been run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.HorizontalIteration ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Genuine tensor presentation of the ORIGINAL double kernel
N(-F)(-E), built only from the TWO existing actual
Cartier multiplication/tensor isomorphisms. -/
def originalDoubleKernelTensorIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    sheafTensor
      (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
      (sheafTensor
        (twistDown F.ι (SheafOfModules.unit C.X.ringCatSheaf)) N) ≅
      twistDown E.ι (twistDown F.ι N) :=
  sheafTensorIso
    (Iso.refl (twistDown E.ι
      (SheafOfModules.unit C.X.ringCatSheaf)))
    (twistDownTensorIso F.ι N hN) ≪≫
      twistDownTensorIso E.ι (twistDown F.ι N)
        (locallyRankOne_twistDown F.ι N F.cartier hN)

/-- The ORIGINAL double geometric kernel inclusion is exactly its
tensor presentation followed by the two ORIGINAL nested sheafified
ideal multiplications. This is the unchanged Round-17 theorem
specialized to the named genuine tensor presentation. -/
theorem originalDoubleKernelTensorIso_inclusion
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleKernelTensorIso C E F N hN).hom ≫
      originalOrderedSheafInjection C E F N =
    originalNestedIdealAction E.ι F.ι N := by
  exact originalOrderedSheafInjection_doubleTensorAction C E F N hN

/-- The ORIGINAL normalized two-Cartier kernel interchange respects
the same two tensor presentations and is literally the intrinsic
nested associator–braiding–associator map between their sources.
This is an equality of original sheaf morphisms, not of Picard classes. -/
theorem originalDoubleTwistNormalizedSwap_tensorPresentations
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleKernelTensorIso C E F N hN).hom ≫
      (doubleTwistNormalizedSwapIso C E F N hN).hom =
    (originalNestedTensorSwap
      (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
      (twistDown F.ι (SheafOfModules.unit C.X.ringCatSheaf))
      N
      (locallyRankOne_twistDownUnit E)
      (locallyRankOne_twistDownUnit F)
      hN).hom ≫
        (originalDoubleKernelTensorIso C F E N hN).hom := by
  dsimp [originalDoubleKernelTensorIso,
    doubleTwistNormalizedSwapIso, originalNestedTensorSwap]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id, Category.id_comp, sheafTensorIso,
    sheafTensorMap_id]

/-- The ORIGINAL two geometric kernel inclusion maps on the actual
arithmetic curve commute under the ACTUAL original double-Cartier
kernel isomorphism. Neither a determinant class nor arbitrary
comparison scalar is needed. -/
theorem originalDoubleKernelSheafInsertion_exchange
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (doubleTwistNormalizedSwapIso C E F N hN).hom ≫
      originalOrderedSheafInjection C F E N =
        originalOrderedSheafInjection C E F N := by
  let IE := twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)
  let IF := twistDown F.ι (SheafOfModules.unit C.X.ringCatSheaf)
  let A := originalDoubleKernelTensorIso C E F N hN
  let B := originalDoubleKernelTensorIso C F E N hN
  have hA := originalDoubleKernelTensorIso_inclusion C E F N hN
  have hB := originalDoubleKernelTensorIso_inclusion C F E N hN
  have hSwap := originalDoubleTwistNormalizedSwap_tensorPresentations
    C E F N hN
  have hAct := originalNestedIdealAction_exchange E.ι F.ι N
    (locallyRankOne_twistDownUnit E)
    (locallyRankOne_twistDownUnit F) hN
  have h : A.hom ≫
      ((doubleTwistNormalizedSwapIso C E F N hN).hom ≫
        originalOrderedSheafInjection C F E N) =
      A.hom ≫ originalOrderedSheafInjection C E F N := by
    calc
      _ = (A.hom ≫
          (doubleTwistNormalizedSwapIso C E F N hN).hom) ≫
          originalOrderedSheafInjection C F E N := by
        rw [Category.assoc]
      _ = ((originalNestedTensorSwap IE IF N
            (locallyRankOne_twistDownUnit E)
            (locallyRankOne_twistDownUnit F) hN).hom ≫
              B.hom) ≫
          originalOrderedSheafInjection C F E N := by rw [hSwap]
      _ = (originalNestedTensorSwap IE IF N
            (locallyRankOne_twistDownUnit E)
            (locallyRankOne_twistDownUnit F) hN).hom ≫
          originalNestedIdealAction F.ι E.ι N := by
        rw [Category.assoc, hB]
      _ = originalNestedIdealAction E.ι F.ι N := hAct.symm
      _ = A.hom ≫ originalOrderedSheafInjection C E F N := hA.symm
  calc
    (doubleTwistNormalizedSwapIso C E F N hN).hom ≫
        originalOrderedSheafInjection C F E N =
      (A.inv ≫ A.hom) ≫
        ((doubleTwistNormalizedSwapIso C E F N hN).hom ≫
          originalOrderedSheafInjection C F E N) := by
        rw [A.inv_hom_id, Category.id_comp]
    _ = A.inv ≫
        (A.hom ≫
          ((doubleTwistNormalizedSwapIso C E F N hN).hom ≫
            originalOrderedSheafInjection C F E N)) := by
        rw [Category.assoc]
    _ = A.inv ≫
        (A.hom ≫ originalOrderedSheafInjection C E F N) := by
        rw [h]
    _ = (A.inv ≫ A.hom) ≫ originalOrderedSheafInjection C E F N := by
        rw [Category.assoc]
    _ = originalOrderedSheafInjection C E F N := by
        rw [A.inv_hom_id, Category.id_comp]

/-- EXACT original S6 two-stage source chain-map exchange, derived
from the genuine original geometric sheaf square. The old
frame-constructed and normalized sheaf swaps agree by the already
published original common-frame comparison. This preserves the
original full degree-one cycle/cokernel carrier rather than
discarding H¹ of N or the nested Cartier kernel. -/
theorem originalDoubleKernelS6Cech_exchange
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalOrderedCechInjection C E F N =
      (originalOrderedCechInjection C F E N).comp
        (commonCechTruncationMap C
          (doubleTwistDownCommutes C E F N hN).hom) := by
  apply originalOrderedCech_exchange_of_originalSheafSquare
    C E F N hN
  rw [doubleTwistDownCommutes_eq_normalized]
  exact originalDoubleKernelSheafInsertion_exchange C E F N hN

end ArithCoh.DRR.Divisor
