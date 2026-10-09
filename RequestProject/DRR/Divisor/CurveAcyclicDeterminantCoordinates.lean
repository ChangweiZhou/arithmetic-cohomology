module

public import RequestProject.DRR.InsertionMaps.AcyclicRowCoordinates
public import RequestProject.DRR.Divisor.CurveAcyclicMiddleComparison

/-! The arbitrary-frame product-row determinant square on the original
geometric divisor insertion. Its actual section and H⁰ models are constructed
from the existing curve/sheaf producer. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

/- Preserve the nominal quasi-isomorphism predicate during specialization;
unfolding it here expands the full derived-cohomology module implementation. -/
attribute [local irreducible] IsQuasiIso

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]
  (s : (acyclicInsertionRow E N hN).Section)
  (m : IntegralDeterminantData (𝓞 K) K
    (HR (baseHom C.f) (twistDown E.ι N) 0 ×
      TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))

/-- The actual geometric middle splitting and product-row insertion have the
original geometric row determinant, in arbitrary middle frames. -/
theorem curveAcyclicMiddleH0Split_scalar :
    determinantScalar (m.basis.reindex
      (finCongr (degreeZeroRank (curveAcyclicMiddleH0Split C E N hN s) m
        (curveAcyclicMiddleData C N (hN := hN)))))
      (curveAcyclicMiddleData C N (hN := hN)).basis
        (baseChangeEquiv (R := 𝓞 K) (K := K)
          (M := HR (baseHom C.f) (twistDown E.ι N) 0 ×
            TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N)))
          (M' := HR (baseHom C.f) N 0) (curveAcyclicMiddleH0Split C E N hN s)) *
      rowScalar (curveAcyclicKernelData C E N (hN := hN)) m
        (curveInsertionQuotientData C E N hN)
        (ExtensionModel.finiteRow0 (dC := commonCechTruncation C (restrictQuot E.ι N))
          (curveAcyclicKernelModel C E N hN))
        (ExtensionModel.KernelComparison.productSection (curveAcyclicKernelModel C E N hN)) =
    rowScalar (curveAcyclicKernelData C E N (hN := hN))
      (curveAcyclicMiddleData C N (hN := hN)) (curveAcyclicQuotientData C E N (hN := hN))
      (acyclicInsertionRow E N hN) s := by
  exact acyclicRowSplit_scalar (curveAcyclicKernelModel C E N hN)
    (acyclicInsertionRow E N hN) (curveInsertionQuotientH0 C E N) s
    (curveAcyclicKernelData C E N (hN := hN)) m
    (curveAcyclicMiddleData C N (hN := hN)) (curveAcyclicQuotientData C E N (hN := hN))

theorem curveAcyclicMiddleComparison_f0 :
    (curveAcyclicMiddleComparison C E N hN s).f0 =
      (curveAcyclicMiddleH0Split C E N hN s).toLinearMap := rfl

theorem curveAcyclicMiddleComparison_f1 :
    (curveAcyclicMiddleComparison C E N hN s).f1 = LinearMap.id := rfl

theorem curveAcyclicTargetModel_d : (curveAcyclicTargetModel C E N hN).d = 0 := rfl

/-- The actual geometric middle transport retains the same arbitrary-frame scalar. -/
theorem curveAcyclicMiddleComparison_coordinate
    (x : LambdaLine m.lattice (zeroDeterminantData (R := 𝓞 K) (K := K)).lattice) :
    (concentratedLambdaEquiv (curveAcyclicMiddleData C N (hN := hN)).lattice
      (twoTermDetTransport m (zeroDeterminantData (R := 𝓞 K) (K := K))
        (curveAcyclicMiddleData C N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
        (curveAcyclicMiddleComparison C E N hN s)
        (curveAcyclicMiddleComparison_isQuasiIso C E N hN s) x) : K) =
    determinantScalar (m.basis.reindex
      (finCongr (degreeZeroRank (curveAcyclicMiddleH0Split C E N hN s) m
        (curveAcyclicMiddleData C N (hN := hN)))))
      (curveAcyclicMiddleData C N (hN := hN)).basis
        (baseChangeEquiv (R := 𝓞 K) (K := K)
          (M := HR (baseHom C.f) (twistDown E.ι N) 0 ×
            TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N)))
          (M' := HR (baseHom C.f) N 0) (curveAcyclicMiddleH0Split C E N hN s)) *
      (concentratedLambdaEquiv m.lattice x : K) := by
  have h := degreeZeroTransport_coordinate_hom (R := 𝓞 K) (K := K)
    (dA := (curveAcyclicCompatibleLift C E N hN s).differential)
    (dB := (curveAcyclicTargetModel C E N hN).d)
    (curveAcyclicCompatibleLift_differential C E N hN s)
    (curveAcyclicTargetModel_d C E N hN)
    (curveAcyclicMiddleH0Split C E N hN s)
    (curveAcyclicMiddleComparison C E N hN s)
    (curveAcyclicMiddleComparison_isQuasiIso C E N hN s)
    (curveAcyclicMiddleComparison_f0 C E N hN s)
    (curveAcyclicMiddleComparison_f1 C E N hN s)
    m (curveAcyclicMiddleData C N (hN := hN)) x
  exact h

end ArithCoh.DRR.Divisor

/- Optional premise indexing of this large geometric signature is excluded;
its proof and exhaustive kernel/axiom audit are retained. -/
run_cmd do
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env
    "curveAcyclicMiddleComparison_coordinate"
