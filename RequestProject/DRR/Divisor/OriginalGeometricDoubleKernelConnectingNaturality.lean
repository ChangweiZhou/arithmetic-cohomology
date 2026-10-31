module

public import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingNaturality
public import RequestProject.DRR.Divisor.OriginalDoubleKernelTotalS6Exact
public import RequestProject.DRR.Divisor.OriginalDoubleQuotientOrderH0

/-!
# R30 — actual original sheaf/S6 Snake boundary respects E/F geometric order swap

The original geometric short exact sequences

  0 -> N(-F)(-E) -> N -> Q_EF(N) -> 0
  0 -> N(-E)(-F) -> N -> Q_FE(N) -> 0

are not abstract Picard-class equalities. The R19 source swap is an
actual map between the original double-kernel SHEAVES, and the R20
cokernel order swap is the actual map between their original quotients
over the identity of N. R23 constructed the genuine degreewise exact
S6 two-term complexes of BOTH sequences without killing H1.

The original R29 integral Snake naturality theorem is applied to this
specific geometric three-column diagram. Both source inclusion squares,
in degrees zero and one, follow from
`originalDoubleKernelS6Cech_exchange`. The quotient square is
`originalDoubleQuotientCechSwap_projection` on the unchanged S6
complex of N. Hence the ACTUAL integral connecting homomorphisms satisfy

  delta_FE (S_EF_to_FE x) = sourceSwap_H1 (delta_EF x)

for EVERY original quotient H0 class, including those outside the
image of ambient H0 and any integral torsion in the double kernel H1.

This is a true nonacyclic geometric naturality endpoint, written as
Lean source. It does NOT prove the R29 non-torsion obstruction Omega
vanishes; it is the input for restricting its possible image to the
reverse connecting KERNEL. No compilation or axiom audit was run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The two actual original sheaf-induced S6 double-kernel
inclusion maps commute STRICTLY with the original geometric
source isomorphism, as maps in BOTH Čech degrees. -/
theorem originalDoubleKernelGeometricS6_order_inclusionSquare
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleKernelTotalS6Exact C E F N hN).row0.i =
      (originalDoubleKernelTotalS6Exact C F E N hN).row0.i ∘ₗ
        (originalTwoOrderKernelS6Map C E F N hN).f0
    ∧
    (originalDoubleKernelTotalS6Exact C E F N hN).row1.i =
      (originalDoubleKernelTotalS6Exact C F E N hN).row1.i ∘ₗ
        (originalTwoOrderKernelS6Map C E F N hN).f1 := by
  have h := originalDoubleKernelS6Cech_exchange C E F N hN
  rw [← originalDoubleKernelTotalS6Exact_injection C E F N hN,
    ← originalDoubleKernelTotalS6Exact_injection C F E N hN] at h
  constructor
  · exact congrArg (fun f => f.f0) h
  · exact congrArg (fun f => f.f1) h

/-- The genuine original E/F→F/E geometric total-quotient map
preserves the complete integral Snake boundary of the original
double Cartier inclusion, with NO H1-acyclicity assumption. -/
theorem originalDoubleKernelGeometricS6_order_connecting
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let EF := originalDoubleKernelTotalS6Exact C E F N hN
    let FE := originalDoubleKernelTotalS6Exact C F E N hN
    let a := originalTwoOrderKernelS6Map C E F N hN
    let c := originalDoubleQuotientCechSwap C E F N hN
    FE.connecting ∘ₗ c.H0map = a.H1map ∘ₗ EF.connecting := by
  let EF := originalDoubleKernelTotalS6Exact C E F N hN
  let FE := originalDoubleKernelTotalS6Exact C F E N hN
  let a := originalTwoOrderKernelS6Map C E F N hN
  let b := TwoTermHom.id (commonCechTruncation C N)
  let c := originalDoubleQuotientCechSwap C E F N hN
  have hinc := originalDoubleKernelGeometricS6_order_inclusionSquare
    C E F N hN
  have hi0 : b.f0 ∘ₗ EF.row0.i = FE.row0.i ∘ₗ a.f0 := by
    simpa only [LinearMap.id_comp] using hinc.1
  have hi1 : b.f1 ∘ₗ EF.row1.i = FE.row1.i ∘ₗ a.f1 := by
    simpa only [LinearMap.id_comp] using hinc.2
  have hproj := originalDoubleQuotientCechSwap_projection C E F N hN
  rw [← originalDoubleKernelTotalS6Exact_projection C E F N hN,
    ← originalDoubleKernelTotalS6Exact_projection C F E N hN] at hproj
  have hq0 : FE.row0.q ∘ₗ b.f0 = c.f0 ∘ₗ EF.row0.q := by
    simpa only [LinearMap.comp_id] using
      (congrArg (fun f => f.f0) hproj).symm
  exact EF.connecting_natural_of_strict_squares FE a b c hi0 hq0 hi1

end ArithCoh.DRR.Divisor
