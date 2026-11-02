module

public import RequestProject.PNSerreDuality.S3BPolyData
public import RequestProject.PNSerreDuality.LaurentTotalWindow

/-!
# The all-column trace for the actual S3B matrices

This specializes the degree-local trace map to the untruncated S3B resolution. The
differentials are the polynomial coordinates of the actual varying-twist sheaf maps.
The comparison with the resolved sheaf's Čech complex is a separate augmentation theorem.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory ArithCoh.Projective

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- The Laurent Čech total of all actual S3B terms, with column `-j` equal to `E_j`. -/
abbrev s3bTotalCech : CochainComplex (ModuleCat R) ℤ :=
  (totT R N (s3bPolyData R N F hN) (allSlots (s3bPolyData R N F hN))
    (allSlots_ok (s3bPolyData R N F hN))).complex

/-- The Čech total of the transposed S3B matrices, retaining all columns. -/
abbrev s3bDualTotalCech : CochainComplex (ModuleCat R) ℤ :=
  (totG R N (s3bPolyData R N F hN) (allSlots (s3bPolyData R N F hN))
    (allSlots_ok (s3bPolyData R N F hN))).complex

/-- The actual degree-local residue-trace map for the untruncated S3B data. -/
def s3bTotalTraceMap :
    s3bDualTotalCech R N F hN ⟶ dualCx (s3bTotalCech R N F hN) N :=
  localTotTraceMap R N (s3bPolyData R N F hN) (allSlots (s3bPolyData R N F hN))
    (allSlots_ok (s3bPolyData R N F hN))

theorem s3bTotalTraceMap_quasiIso : QuasiIso (s3bTotalTraceMap R N F hN) :=
  localTotTraceMap_quasiIso (s3bPolyData R N F hN) hN

end ArithCoh.PNSerre
