import FaltingsLambdaFoldBridge
import FaltingsLambdaDetFunctor
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport

/-! # λ-metric bridge, steps (1), (2), (4): the actual fold operations under GAGA

Follow-up 38 of the fold ↔ Theorem-1 bridge (rr/FaltingsLambdaFoldSystem.lean,
rr/FaltingsLambdaFoldBridge.lean).

## Step (1): the actual point insertion IS `imageFiveTermInsertion`
* **`complexPointCohomologyInsertion_eq_image`**: the algebraic point insertion
  `complexPointCohomologyInsertion C σ p N hN` equals `imageFiveTermInsertion` of the four actual
  arrows `pointInclusion 0`, `pointRestriction 0`, `pointConnecting`, `pointInclusion 1`
  (proved by unfolding the three row definitions; then `rfl`).
* `complexPointGeometricInsertion_image`: the geometric insertion (with the canonical fibre
  identification `pointQuotientDetFibreEquiv`) is `imageFiveTermInsertion` too.
* **`pointUpNorm_image_isometry`**, **`pointDownNorm_image_isometry`**: the fold's single-point norms
  satisfy the insertion isometry (ii) for `imageFiveTermInsertion`, with fibre norm
  `κ ∘ pointQuotientDetFibreEquiv`.
* **`pointUpNorm_isoAt_of_gaga`**, **`pointDownNorm_isoAt_of_gaga`**: each actual up / down point step
  of the fold is a Theorem-1 insertion isometry (iii) for the GAGA-transported scalars, given
  `GagaAt` at both ends, `GagaStepData` for the four actual arrows, and the fibre matching (4).
  Hence (`pointUpNorm_scalar_eq_system`, `pointDownNorm_scalar_eq_system`): if the scalar at one end
  equals a Theorem-1 system `ν`, so does the scalar at the other end.

## Step (2): transports
* `GagaAt.scalar_transport`: a norm pulled back along `cohomologyExteriorTransport t0 t1` has the same
  scalar, when the GAGA comparisons are natural for `t0`, `t1` (`t0 ≫ e0' = e0`, `t1 ≫ e1' = e1`).
* **`GagaAt.scalar_determinantEquiv`**: the same for the fold's `determinantEquiv φ s` along a sheaf
  isomorphism `s` (the vertical pullbacks, associators, unit isos and positive cancellations of the
  fold are all of this form), with naturality of GAGA w.r.t. `s` in both degrees.
* The fold's `Eq.mp` casts: `OrderedGaga.scalar_eqMp` (rr/FaltingsLambdaBridgeDown.lean); general
  intertwining transports: `GagaAt.scalar_of_chi` (rr/FaltingsLambdaBridgeAssembly.lean).

## Step (4): the archimedean factor
* `GagaAt.scalar_const_mul` here; the concrete `actualRRGreenLambdaNorm_scalar` (the scalar of
  `actualRRGreenLambdaNorm … D w` is `exp(−D.2 w · χ_geom(D)) ·` the scalar of the finite fold) is in
  rr/FaltingsLambdaBridgeAssembly.lean.

## What is NOT proved here (exact)
* Step (3), the induction of these closure lemmas through the fold's recursion: the ordered
  horizontal insertions (both signs) are in rr/FaltingsLambdaBridgeDown.lean, one negative
  horizontal prime in rr/FaltingsLambdaBridgeAssembly.lean; the outer private recursion
  `actualRRFiniteSignedNormList` is not done.
* The step hypotheses `GagaStepData` (naturality of GAGA/Serre for the point sequence, (3b)) and the
  fibre matching (4) are hypotheses of the point-step lemmas: they are properties of the specific
  GAGA maps (not of their existence) and are not constructed in the tree.
-/

noncomputable section
set_option autoImplicit false

open Module
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.FiniteHermitian ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean ArithCoh.Theta.LambdaLine ArithCoh.Theta.LambdaLine.FoldBridge

/-! ## Step (1): the actual point insertion is `imageFiveTermInsertion` -/

namespace ArithCoh.Archimedean.ComplexPointInsertion

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)

section Twist
variable [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0)]
  [FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1)]
  [FiniteDimensional ℂ (pointH C σ N 0)]
  [FiniteDimensional ℂ (pointH C σ N 1)]

include hExtP hInjP in
/-- **Step (1).** The algebraic point insertion is the five-term determinant insertion
`imageFiveTermInsertion` of the four actual cohomology arrows of `0 → N(−p) → N → N|_p → 0`. -/
theorem complexPointCohomologyInsertion_eq_image :
    letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
      pointQuotient_H0_finite C σ p N hN
    complexPointCohomologyInsertion C σ p N hN =
      imageFiveTermInsertion (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
        (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
        (pointInclusion_zero_injective C σ p N hN)
        (pointInclusion_restriction_exact C σ p N hN 0)
        (pointRestriction_connecting_exact C σ p N hN)
        (pointConnecting_inclusion_exact C σ p N hN)
        (pointInclusion_one_surjective C σ p N hN) := by
  unfold complexPointCohomologyInsertion imageFiveTermInsertion pointFirstRow pointMiddleRow
    pointLastRow
  rfl

end Twist

section Geometric
variable [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]

include hExtP hInjP in
/-- The geometric insertion, read through the canonical quotient-to-fibre identification, is the
five-term insertion of the actual arrows. -/
theorem complexPointGeometricInsertion_image
    (x : pointLambda C σ (twistDown p.val N))
    (z : TopExterior (pointH C σ (restrictQuot p.val N) 0)) :
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
      pointTwist_H0_finite C σ p N hN
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
      pointTwist_H1_finite C σ p N hN
    letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
      pointQuotient_H0_finite C σ p N hN
    complexPointGeometricInsertion C σ p N hN (x ⊗ₜ[ℂ] pointQuotientDetFibreEquiv C σ p N hN z) =
      imageFiveTermInsertion (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
        (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
        (pointInclusion_zero_injective C σ p N hN)
        (pointInclusion_restriction_exact C σ p N hN 0)
        (pointRestriction_connecting_exact C σ p N hN)
        (pointConnecting_inclusion_exact C σ p N hN)
        (pointInclusion_one_surjective C σ p N hN) (x ⊗ₜ[ℂ] z) := by
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
    pointTwist_H0_finite C σ p N hN
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
    pointTwist_H1_finite C σ p N hN
  exact (complexPointGeometricInsertion_tmul C σ p N hN x z).trans
    (congrArg (fun F : _ ≃ₗ[ℂ] _ => F (x ⊗ₜ[ℂ] z))
      (complexPointCohomologyInsertion_eq_image C σ p N hN))

include hExtP hInjP in
/-- **(ii) for the fold's upward point norm**, on `imageFiveTermInsertion`. -/
theorem pointUpNorm_image_isometry
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (x : pointLambda C σ (twistDown p.val N))
    (z : TopExterior (pointH C σ (restrictQuot p.val N) 0)) :
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
      pointTwist_H0_finite C σ p N hN
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
      pointTwist_H1_finite C σ p N hN
    letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
      pointQuotient_H0_finite C σ p N hN
    pointUpNorm C σ p N hN ν κ
        (imageFiveTermInsertion (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
          (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
          (pointInclusion_zero_injective C σ p N hN)
          (pointInclusion_restriction_exact C σ p N hN 0)
          (pointRestriction_connecting_exact C σ p N hN)
          (pointConnecting_inclusion_exact C σ p N hN)
          (pointInclusion_one_surjective C σ p N hN) (x ⊗ₜ[ℂ] z)) =
      ν x * κ (pointQuotientDetFibreEquiv C σ p N hN z) := by
  rw [← complexPointGeometricInsertion_image]
  exact pointUpNorm_isometry C σ p N hN ν κ hν hκ x _

include hExtP hInjP in
/-- **(ii) for the fold's downward point norm**, on `imageFiveTermInsertion`. -/
theorem pointDownNorm_image_isometry
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v)
    (x : pointLambda C σ (twistDown p.val N))
    (z : TopExterior (pointH C σ (restrictQuot p.val N) 0)) :
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
      pointTwist_H0_finite C σ p N hN
    letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
      pointTwist_H1_finite C σ p N hN
    letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
      pointQuotient_H0_finite C σ p N hN
    ν (imageFiveTermInsertion (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
          (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
          (pointInclusion_zero_injective C σ p N hN)
          (pointInclusion_restriction_exact C σ p N hN 0)
          (pointRestriction_connecting_exact C σ p N hN)
          (pointConnecting_inclusion_exact C σ p N hN)
          (pointInclusion_one_surjective C σ p N hN) (x ⊗ₜ[ℂ] z)) =
      pointDownNorm C σ p N hN ν κ x * κ (pointQuotientDetFibreEquiv C σ p N hN z) := by
  rw [← complexPointGeometricInsertion_image]
  exact pointDownNorm_isometry C σ p N hN ν κ hν hκ hκpos x _

end Geometric

end ArithCoh.Archimedean.ComplexPointInsertion

/-! ## Steps (2), (4): transports and scalars (generic) -/

namespace ArithCoh.Theta.LambdaLine.InsertionData

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] {d : ArithCoh.Theta.LambdaLine.InsertionData X AL AΩ}

section Transport
variable {E : X →₀ ℤ} {H0 H1 H0' H1' : Type*} [AddCommGroup H0] [Module ℂ H0]
  [AddCommGroup H1] [Module ℂ H1] [AddCommGroup H0'] [Module ℂ H0']
  [AddCommGroup H1'] [Module ℂ H1']

/-- **Transport (step 2).** A norm pulled back along the exterior transport of two cohomology
isomorphisms `t0`, `t1` has the same GAGA scalar, when the comparisons are natural for `t0`, `t1`. -/
theorem GagaAt.scalar_transport (c : d.GagaAt E H0 H1) (c' : d.GagaAt E H0' H1')
    (t0 : H0 ≃ₗ[ℂ] H0') (t1 : H1 ≃ₗ[ℂ] H1') (h0 : t0.trans c'.e0 = c.e0)
    (h1 : t1.trans c'.e1 = c.e1) (η : CohomologyLine H0' H1' → ℝ) :
    c.scalar (fun x => η (cohomologyExteriorTransport t0 t1 x)) = c'.scalar η := by
  unfold GagaAt.scalar GagaAt.chi
  rw [← h0, ← h1, ArithCoh.Faltings.LambdaWord.faltingsLambda_cohomologyExteriorTransport_trans]
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]

/-- **The archimedean factor (step 4)**: a constant factor of the norm is a factor of the scalar. -/
theorem GagaAt.scalar_const_mul (c : d.GagaAt E H0 H1) (r : ℝ) (η : CohomologyLine H0 H1 → ℝ) :
    c.scalar (fun x => r * η x) = r * c.scalar η := rfl

end Transport

section Sheaf
variable {Y : Scheme.{0}}
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(Y, ⊤))

/-- **Transport along a sheaf isomorphism (step 2)**: the fold's `determinantEquiv φ s` (vertical
pullbacks, associators, unit isomorphisms, positive cancellations) preserves the GAGA scalar when the
GAGA comparisons are natural for `s` in degrees `0` and `1`. -/
theorem GagaAt.scalar_determinantEquiv {E : X →₀ ℤ} {A B : Y.Modules} (s : A ≅ B)
    (cA : d.GagaAt E (HR φ A 0) (HR φ A 1)) (cB : d.GagaAt E (HR φ B 0) (HR φ B 1))
    (h0 : (ActualSwapCohomology.cohomologyEquiv φ s 0).trans cB.e0 = cA.e0)
    (h1 : (ActualSwapCohomology.cohomologyEquiv φ s 1).trans cB.e1 = cA.e1)
    (η : ActualSwapCohomology.cohomologyLine φ B → ℝ) :
    cA.scalar (fun x => η (ActualSwapCohomology.determinantEquiv φ s x)) = cB.scalar η := by
  rw [← cohomologyExteriorTransport_eq_determinantEquiv]
  exact GagaAt.scalar_transport cA cB _ _ h0 h1 η

end Sheaf

/-! ## Step (1) ⇒ (iii): the actual point steps of the fold under GAGA -/

section PointStep
variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  {e : ArithCoh.Theta.LambdaLine.InsertionData (ComplexRationalPoint C σ) AL AΩ}
  (D : ComplexRationalPoint C σ →₀ ℤ) (p : ComplexRationalPoint C σ)
  (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N)
  [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]

/-- The GAGA step data for the actual point sequence `0 → N(−p) → N → N|_p → 0`. -/
abbrev PointGagaStep (cU : e.GagaAt D (pointH C σ N 0) (pointH C σ N 1))
    (cL : e.GagaAt (subPt D p) (pointH C σ (twistDown p.val N) 0)
      (pointH C σ (twistDown p.val N) 1)) :=
  e.GagaStepData D p (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
    (pointConnecting C σ p N hN) (pointInclusion C σ p N 1) cU cL

include hExtP hInjP in
/-- **The actual upward point step of the fold is a Theorem-1 isometry (iii)** for the GAGA
scalars: `GagaAt` at both ends (items 1, 2), the step data for the four actual arrows (3), and the
fibre matching (4) (the fold's fibre norm of the fibre element of leading coefficient `1` is the
analytic weight `κ D p`). -/
theorem pointUpNorm_isoAt_of_gaga
    (cU : e.GagaAt D (pointH C σ N 0) (pointH C σ N 1))
    (cL : e.GagaAt (subPt D p) (pointH C σ (twistDown p.val N) 0)
      (pointH C σ (twistDown p.val N) 1))
    (S : PointGagaStep D p N hN cU cL)
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (h4 : κ (pointQuotientDetFibreEquiv C σ p N hN
      ((topExteriorTransport S.eQ).symm (detVector oneBasis))) = e.κ D p) :
    e.IsoAt D p (cU.scalar (pointUpNorm C σ p N hN ν κ)) (cL.scalar ν) := by
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
    pointTwist_H0_finite C σ p N hN
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
    pointTwist_H1_finite C σ p N hN
  letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
    pointQuotient_H0_finite C σ p N hN
  exact gagaStep_isoAt (d := e) (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
    (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
    (pointInclusion_zero_injective C σ p N hN)
    (pointInclusion_restriction_exact C σ p N hN 0)
    (pointRestriction_connecting_exact C σ p N hN)
    (pointConnecting_inclusion_exact C σ p N hN)
    (pointInclusion_one_surjective C σ p N hN) D p cU cL S
    (κQ := fun z => κ (pointQuotientDetFibreEquiv C σ p N hN z))
    (pointUpNorm_smul C σ p N hN ν κ hν) hν
    (fun z x => by simp only [LinearEquiv.map_smul, hκ])
    (fun y z => pointUpNorm_image_isometry C σ p N hN ν κ hν hκ y z) h4

include hExtP hInjP in
/-- **The actual downward point step of the fold is a Theorem-1 isometry (iii)** for the GAGA
scalars (same inputs as `pointUpNorm_isoAt_of_gaga`). -/
theorem pointDownNorm_isoAt_of_gaga
    (cU : e.GagaAt D (pointH C σ N 0) (pointH C σ N 1))
    (cL : e.GagaAt (subPt D p) (pointH C σ (twistDown p.val N) 0)
      (pointH C σ (twistDown p.val N) 1))
    (S : PointGagaStep D p N hN cU cL)
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v)
    (h4 : κ (pointQuotientDetFibreEquiv C σ p N hN
      ((topExteriorTransport S.eQ).symm (detVector oneBasis))) = e.κ D p) :
    e.IsoAt D p (cU.scalar ν) (cL.scalar (pointDownNorm C σ p N hN ν κ)) := by
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 0) :=
    pointTwist_H0_finite C σ p N hN
  letI : FiniteDimensional ℂ (pointH C σ (twistDown p.val N) 1) :=
    pointTwist_H1_finite C σ p N hN
  letI : FiniteDimensional ℂ (pointH C σ (restrictQuot p.val N) 0) :=
    pointQuotient_H0_finite C σ p N hN
  exact gagaStep_isoAt (d := e) (pointInclusion C σ p N 0) (pointRestriction C σ p N 0)
    (pointConnecting C σ p N hN) (pointInclusion C σ p N 1)
    (pointInclusion_zero_injective C σ p N hN)
    (pointInclusion_restriction_exact C σ p N hN 0)
    (pointRestriction_connecting_exact C σ p N hN)
    (pointConnecting_inclusion_exact C σ p N hN)
    (pointInclusion_one_surjective C σ p N hN) D p cU cL S
    (κQ := fun z => κ (pointQuotientDetFibreEquiv C σ p N hN z))
    hν (pointDownNorm_smul C σ p N hN ν κ hν)
    (fun z x => by simp only [LinearEquiv.map_smul, hκ])
    (fun y z => pointDownNorm_image_isometry C σ p N hN ν κ hν hκ hκpos y z) h4

include hExtP hInjP in
/-- **Up step, propagated**: if the scalar of `ν` on `λ(N(−p))` is the Theorem-1 system at `D − p`,
the scalar of the fold's `pointUpNorm` on `λ(N)` is the system at `D`. -/
theorem pointUpNorm_scalar_eq_system {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ}
    (hνs : e.IsSystem νs)
    (cU : e.GagaAt D (pointH C σ N 0) (pointH C σ N 1))
    (cL : e.GagaAt (subPt D p) (pointH C σ (twistDown p.val N) 0)
      (pointH C σ (twistDown p.val N) 1))
    (S : PointGagaStep D p N hN cU cL)
    (ν : pointLambda C σ (twistDown p.val N) → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) a, ν (z • a) = ‖z‖ * ν a)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (h4 : κ (pointQuotientDetFibreEquiv C σ p N hN
      ((topExteriorTransport S.eQ).symm (detVector oneBasis))) = e.κ D p)
    (hlow : cL.scalar ν = νs (subPt D p)) :
    cU.scalar (pointUpNorm C σ p N hN ν κ) = νs D := by
  rw [(e.isoAt_iff D p _ _).1 (pointUpNorm_isoAt_of_gaga D p N hN cU cL S ν κ hν hκ h4), hlow,
    hνs.step D p]

include hExtP hInjP in
/-- **Down step, propagated**: if the scalar of `ν` on `λ(N)` is the Theorem-1 system at `D`, the
scalar of the fold's `pointDownNorm` on `λ(N(−p))` is the system at `D − p`. -/
theorem pointDownNorm_scalar_eq_system {νs : (ComplexRationalPoint C σ →₀ ℤ) → ℝ}
    (hνs : e.IsSystem νs)
    (cU : e.GagaAt D (pointH C σ N 0) (pointH C σ N 1))
    (cL : e.GagaAt (subPt D p) (pointH C σ (twistDown p.val N) 0)
      (pointH C σ (twistDown p.val N) 1))
    (S : PointGagaStep D p N hN cU cL)
    (ν : pointLambda C σ N → ℝ)
    (κ : GeometricComplexPointFibre N p.val → ℝ)
    (hν : ∀ (z : ℂ) b, ν (z • b) = ‖z‖ * ν b)
    (hκ : ∀ (z : ℂ) v, κ (z • v) = ‖z‖ * κ v)
    (hκpos : ∀ v, v ≠ 0 → 0 < κ v)
    (h4 : κ (pointQuotientDetFibreEquiv C σ p N hN
      ((topExteriorTransport S.eQ).symm (detVector oneBasis))) = e.κ D p)
    (hup : cU.scalar ν = νs D) :
    cL.scalar (pointDownNorm C σ p N hN ν κ) = νs (subPt D p) := by
  have h1 := (e.isoAt_iff D p _ _).1
    (pointDownNorm_isoAt_of_gaga D p N hN cU cL S ν κ hν hκ hκpos h4)
  rw [hup, hνs.step D p] at h1
  exact (mul_left_cancel₀ (e.insFactor_pos D p).ne' h1).symm

end PointStep

end ArithCoh.Theta.LambdaLine.InsertionData

#print axioms ArithCoh.Archimedean.ComplexPointInsertion.complexPointCohomologyInsertion_eq_image
#print axioms ArithCoh.Archimedean.ComplexPointInsertion.complexPointGeometricInsertion_image
#print axioms ArithCoh.Archimedean.ComplexPointInsertion.pointUpNorm_image_isometry
#print axioms ArithCoh.Archimedean.ComplexPointInsertion.pointDownNorm_image_isometry
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.GagaAt.scalar_transport
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.GagaAt.scalar_determinantEquiv
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.pointUpNorm_isoAt_of_gaga
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.pointDownNorm_isoAt_of_gaga
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.pointUpNorm_scalar_eq_system
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.pointDownNorm_scalar_eq_system
