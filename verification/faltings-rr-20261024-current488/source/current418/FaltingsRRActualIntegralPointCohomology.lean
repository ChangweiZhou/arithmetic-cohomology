import FaltingsRRActualConeTopCohomology

/-! CHECKED COMPONENT SOURCE THREE-SQUARE SUCCESSOR. CHECKED.
The frozen whole-map lifting/simplification proof is replaced structurally
by one abstract pasting theorem and its direct concrete application.
All actual coordinate and transport signatures are retained.

 Literal integral transport to actual
kernel/full-cokernel top exterior powers. This also applies to a reversed-dual
finite model: neither endpoint has to be renamed as a geometric sheaf. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
namespace ArithCoh.Faltings.RiemannRochConstruction

section ThreeSquarePasting
variable {U₀ U₁ V₀ V₁ W₀ W₁ H₀ H₁ : Type*}
  [AddCommGroup U₀] [Module ℂ U₀] [AddCommGroup U₁] [Module ℂ U₁]
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
  [AddCommGroup H₀] [Module ℂ H₀] [AddCommGroup H₁] [Module ℂ H₁]

#eval IO.eprintln "INTEGRAL_THREE_SQUARE declaration originalLinearEquivThreeSquare"

/-- Paste three already proved squares on abstract modules. In particular, no
concrete tensor carrier, cone, norm, or cohomology definition is unfolded here. -/
theorem originalLinearEquivThreeSquare
    {u : U₀ ≃ₗ[ℂ] U₁}
    {v₀ : U₀ ≃ₗ[ℂ] V₀} {v₁ : U₁ ≃ₗ[ℂ] V₁}
    {w₀ : V₀ ≃ₗ[ℂ] W₀} {w₁ : V₁ ≃ₗ[ℂ] W₁}
    {v : V₀ ≃ₗ[ℂ] V₁} {w : W₀ ≃ₗ[ℂ] W₁}
    {h₀ : W₀ ≃ₗ[ℂ] H₀} {h₁ : W₁ ≃ₗ[ℂ] H₁}
    {h : H₀ ≃ₗ[ℂ] H₁}
    (hv : u.trans v₁ = v₀.trans v)
    (hw : w₀.trans w = v.trans w₁)
    (hh : w.trans h₁ = h₀.trans h) :
    u.trans (v₁.trans (w₁.trans h₁)) =
      (v₀.trans (w₀.trans h₀)).trans h := by
  apply LinearEquiv.ext
  intro x
  have hfirst := LinearEquiv.congr_fun hv x
  have hsecond := LinearEquiv.congr_fun hw (v₀ x)
  have hthird := LinearEquiv.congr_fun hh (w₀ (v₀ x))
  simp only [LinearEquiv.trans_apply] at hfirst hsecond hthird ⊢
  exact (congrArg (fun y => h₁ (w₁ y)) hfirst).trans
    ((congrArg (fun y => h₁ y) hsecond.symm).trans hthird)

end ThreeSquarePasting


variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [Algebra K ℂ] [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Projective R P0] [Module.Projective R P1]
  [Module.Projective R Q0] [Module.Projective R Q1]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) P0)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) P1)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) Q0)]
  [InnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) Q1)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) P0)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) P1)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) Q0)]
  [FiniteDimensional ℂ (complexTerm (R := R) (K := K) Q1)]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

-- Derive auxiliary norms from the caller's cores on the fixed tensor modules.
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) P0) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) P0)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) P1) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) P1)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) Q0) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) Q0)
local instance : NormedAddCommGroup (complexTerm (R := R) (K := K) Q1) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := complexTerm (R := R) (K := K) Q1)
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) P0) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) P0))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) P1) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) P1))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) Q0) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) Q0))
local instance : InnerProductSpace ℂ (complexTerm (R := R) (K := K) Q1) :=
  InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (complexTerm (R := R) (K := K) Q1))

#eval IO.eprintln "INTEGRAL_THREE_SQUARE declaration originalIntegralCohomologyCoordinate"

/-- Existing integral exterior coordinates followed by the existing actual
cohomology contraction. Cochain inner products are auxiliary splittings only. -/
def originalIntegralCohomologyCoordinate (dP : P0 →ₗ[R] P1) :
    (ℂ ⊗[R] LambdaLine p0.lattice p1.lattice) ≃ₗ[ℂ]
      CohomologyLine (TwoTermH0 (complexDifferential (K := K) dP))
        (TwoTermH1 (complexDifferential (K := K) dP)) := by
  let dC : complexTerm (R := R) (K := K) P0 →ₗ[ℂ]
      complexTerm (R := R) (K := K) P1 :=
    complexDifferential (R := R) (K := K) dP
  let eH : CohomologyLine (complexTerm (R := R) (K := K) P0)
      (complexTerm (R := R) (K := K) P1) ≃ₗ[ℂ]
      CohomologyLine (TwoTermH0 dC) (TwoTermH1 dC) :=
    cohomologyContraction
      (V := complexTerm (R := R) (K := K) P0)
      (W := complexTerm (R := R) (K := K) P1) dC
  exact (integralExteriorCoordinate p0 p1).trans
    ((lineDegree (complexTermBasis p0) (complexTermBasis p1)).trans eH)

#eval IO.eprintln "INTEGRAL_THREE_SQUARE declaration originalIntegralTransport_topCohomology"

/-- The actual normalized integral cone acts by its actual H0 and full H1
maps after scalar extension. No cohomology isometry, pairing, scalar, or
geometric comparison is a premise. -/
theorem originalIntegralTransport_topCohomology
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f) :
    ((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).baseChange R ℂ _ _).trans
      (originalIntegralCohomologyCoordinate q0 q1 dQ) =
    (originalIntegralCohomologyCoordinate p0 p1 dP).trans
      (cohomologyExteriorTransport
        (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H0map
          (originalComplexConeHom_isQuasiIso (K := K) f hf).1)
        (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H1map
          (originalComplexConeHom_isQuasiIso (K := K) f hf).2)) := by
  -- The three imported equations are composed before any concrete equality
  -- simplification. This is exactly the original exterior/frame/cohomology
  -- path, not a cohomology-defined replacement for integral transport.
  let fC := originalComplexConeHom (K := K) f
  let hfC := originalComplexConeHom_isQuasiIso (K := K) f hf
  let sC := originalComplexConeSection (K := K) f s
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INTEGRAL_THREE_SQUARE before accepted exterior equation"
    err.flush
  have hE := originalIntegralTransport_exterior_square p0 p1 q0 q1 f hf s
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INTEGRAL_THREE_SQUARE before accepted frame equation"
    err.flush
  have hT := originalConeTopTransport_frames fC hfC sC
    (coneRankEquality p0 p1 q0 q1 f hf s)
    (complexTermBasis p0) (complexTermBasis p1)
    (complexTermBasis q0) (complexTermBasis q1)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INTEGRAL_THREE_SQUARE before accepted cohomology equation"
    err.flush
  have hH := originalConeTopTransport_cohomology fC hfC sC
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INTEGRAL_THREE_SQUARE all three equations bound; before direct pasting"
    err.flush
  -- Infer every map and its existing structures from the already bound
  -- equations; do not elaborate the concrete cohomology transport again.
  have hPaste := originalLinearEquivThreeSquare
    (U₀ := ℂ ⊗[R] LambdaLine p0.lattice p1.lattice)
    (U₁ := ℂ ⊗[R] LambdaLine q0.lattice q1.lattice)
    (V₀ := DetLine p0.rank p1.rank
      (complexTerm (R := R) (K := K) P0) (complexTerm (R := R) (K := K) P1))
    (V₁ := DetLine q0.rank q1.rank
      (complexTerm (R := R) (K := K) Q0) (complexTerm (R := R) (K := K) Q1))
    (W₀ := CohomologyLine
      (complexTerm (R := R) (K := K) P0) (complexTerm (R := R) (K := K) P1))
    (W₁ := CohomologyLine
      (complexTerm (R := R) (K := K) Q0) (complexTerm (R := R) (K := K) Q1))
    (H₀ := CohomologyLine
      (TwoTermH0 (complexDifferential (R := R) (K := K) dP))
      (TwoTermH1 (complexDifferential (R := R) (K := K) dP)))
    (H₁ := CohomologyLine
      (TwoTermH0 (complexDifferential (R := R) (K := K) dQ))
      (TwoTermH1 (complexDifferential (R := R) (K := K) dQ)))
    hE hT hH
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INTEGRAL_THREE_SQUARE inferred pasting bound; before coordinate conversion"
    err.flush
  exact hPaste

#eval IO.eprintln "INTEGRAL_THREE_SQUARE declaration originalTwoTermTransport_topCohomology"

/-- The section-free accepted transport has the same literal readback. -/
theorem originalTwoTermTransport_topCohomology
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    ((twoTermDetTransport p0 p1 q0 q1 f hf).baseChange R ℂ _ _).trans
      (originalIntegralCohomologyCoordinate q0 q1 dQ) =
    (originalIntegralCohomologyCoordinate p0 p1 dP).trans
      (cohomologyExteriorTransport
        (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H0map
          (originalComplexConeHom_isQuasiIso (K := K) f hf).1)
        (LinearEquiv.ofBijective (originalComplexConeHom (K := K) f).H1map
          (originalComplexConeHom_isQuasiIso (K := K) f hf).2)) :=
  originalIntegralTransport_topCohomology p0 p1 q0 q1 f hf (chooseIntegralConeSection f hf)

#eval IO.eprintln "INTEGRAL_THREE_SQUARE all declarations complete"

#print axioms originalLinearEquivThreeSquare
#print axioms originalIntegralCohomologyCoordinate
#print axioms originalIntegralTransport_topCohomology
#print axioms originalTwoTermTransport_topCohomology

end ArithCoh.Faltings.RiemannRochConstruction
