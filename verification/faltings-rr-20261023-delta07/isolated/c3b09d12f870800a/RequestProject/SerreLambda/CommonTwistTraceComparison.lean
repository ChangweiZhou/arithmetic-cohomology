module

public import RequestProject.SerreLambda.CommonTwistCechComparison
public import RequestProject.SerreLambda.PolyTotalTraceNaturality

/-! Strict unsigned trace squares for the two actual common-resolution maps.
The original local Laurent trace and original primal/transpose total signs
are unchanged. This leaf does not assert the unresolved total-augmentation
quasi-isomorphism or identify an arbitrary dual sheaf model. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory ArithCoh.Projective ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

/-- The complete transposed common resolution with the original total signs. -/
def commonTwistDualTotalCech :=
  (totG R N (commonTwistPolyData R N F G f hN)
    (allSlots (commonTwistPolyData R N F G f hN))
    (allSlots_ok (commonTwistPolyData R N F G f hN))).complex

/-- The accepted degree-local Laurent trace applied to the actual common
polynomial data, with no global truncation. -/
def commonTwistTotalTraceMap :
    commonTwistDualTotalCech R N F G f hN ⟶
      dualCx (commonTwistTotalCech R N F G f hN) N :=
  localTotTraceMap R N (commonTwistPolyData R N F G f hN)
    (allSlots (commonTwistPolyData R N F G f hN))
    (allSlots_ok (commonTwistPolyData R N F G f hN))

/-- The existing local trace theorem applies to this genuine polynomial
complex; this does not assert a quasi-isomorphism of its augmentation. -/
theorem commonTwistTotalTraceMap_quasiIso :
    QuasiIso (commonTwistTotalTraceMap R N F G f hN) :=
  localTotTraceMap_quasiIso (commonTwistPolyData R N F G f hN) hN

/-- Literal transposition of the actual common-to-left matrices. -/
def commonTwistDualCechLeft :
    s3bDualTotalCech R N F hN ⟶ commonTwistDualTotalCech R N F G f hN :=
  (commonTwistPolyLeft R N F G f hN).dualTotalMap

/-- Literal transposition of the actual common-to-right matrices. -/
def commonTwistDualCechRight :
    s3bDualTotalCech R N G hN ⟶ commonTwistDualTotalCech R N F G f hN :=
  (commonTwistPolyRight R N F G f hN).dualTotalMap

/-- Exact naturality of the original S3B trace with the left common map. -/
theorem commonTwist_left_trace_square :
    commonTwistDualCechLeft R N F G f hN ≫ commonTwistTotalTraceMap R N F G f hN =
      s3bTotalTraceMap R N F hN ≫
        dualCxMap (N := (N : ℤ)) (commonTwistCechLeft R N F G f hN) :=
  (commonTwistPolyLeft R N F G f hN).localTotTraceMap_naturality

/-- Exact naturality of the original S3B trace with the right common map. -/
theorem commonTwist_right_trace_square :
    commonTwistDualCechRight R N F G f hN ≫ commonTwistTotalTraceMap R N F G f hN =
      s3bTotalTraceMap R N G hN ≫
        dualCxMap (N := (N : ℤ)) (commonTwistCechRight R N F G f hN) :=
  (commonTwistPolyRight R N F G f hN).localTotTraceMap_naturality

end ArithCoh.SerreLambda

