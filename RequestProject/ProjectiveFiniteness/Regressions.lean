module

public import RequestProject.ProjectiveFiniteness.ArithmeticModel
public import RequestProject.TwistGeneration.Regressions
public import RequestProject.PNCohomology.P1LinearAgreement
public import RequestProject.BaseLinear.P1RegressionModels

/-! Focused regressions for geometric projective finiteness.
The tests use the existing actual sheaves, canonical scalar actions and maps.
They retain the F2 computations and P1 comparison without asserting equality
of independently chosen Laurent bases. Arithmetic-model tests use the newly
constructed model, without a caller-supplied cohomology-finiteness hypothesis. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open AlgebraicGeometry CategoryTheory Limits NumberField
open ArithCoh.Projective ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNCoh
  ArithCoh.P1Geom ArithCoh.ClosedImmersion ArithCoh.TwistGeneration

namespace ArithCoh.ProjectiveFiniteness.Regressions

section Projective
variable (R : Type) [CommRing R] [IsNoetherianRing R]

/-- C7 accepts the canonical actual `O(n)` in every degree and dimension. -/
theorem twist_C7_finite (N : ℕ) (n : ℤ) (q : ℕ) :
    Module.Finite R (HR (baseHom (structureMap R N)) (PNTwist R N n) q) :=
  projective_fp_sheaf_cohomology_finite R N (PNTwist R N n) q

/-- The accepted F2 theorem still has exactly the same canonical cohomology
objects as C7 for positive-dimensional projective space. -/
theorem twist_F2_finite (N : ℕ) (hN : 0 < N) (n : ℤ) (q : ℕ) :
    Module.Finite R (HR (baseHom (structureMap R N)) (PNTwist R N n) q) :=
  pn_sheafHq_finite (R := R) (N := N) hN n q

/-- F2's explicit degree-zero computation is retained on C7's actual objects. -/
def twist_F2_H0 (N : ℕ) (hN : 0 < N) (n : ℤ) (hn : 0 ≤ n) :
    HR (baseHom (structureMap R N)) (PNTwist R N n) 0 ≃ₗ[R]
      (H0Idx N n.toNat →₀ R) :=
  pn_sheafH0_equiv_finsupp (R := R) (N := N) hN n hn

/-- F2's explicit top-degree computation is retained on the same objects. -/
def twist_F2_HN (N : ℕ) (hN : 0 < N) (n : ℤ) :
    HR (baseHom (structureMap R N)) (PNTwist R N n) N ≃ₗ[R]
      (TopIdx N n →₀ R) :=
  pn_sheafHN_equiv (R := R) (N := N) hN n

/-- No positive-dimension premise is needed in the new general C7 theorem. -/
theorem projective_zero_dimension (F : (space R 0).Modules) [F.IsFinitePresentation] :
    Module.Finite R (HR (baseHom (structureMap R 0)) F 0) ∧
      Subsingleton (HR (baseHom (structureMap R 0)) F 1) :=
  ⟨projective_fp_sheaf_cohomology_finite R 0 F 0,
    canonical_HR_subsingleton_gt_dim (R := R) (N := 0) F (by decide)⟩

/-- The concrete mixed sum `O ⊕ O(-1)` is accepted by the full C7 proof. -/
theorem mixedTwists_C7_finite (N q : ℕ) :
    Module.Finite R
      (HR (baseHom (structureMap R N)) (TwistGeneration.Regressions.mixedTwists R N) q) :=
  projective_fp_sheaf_cohomology_finite R N _ q

/-- The same mixed sum is also covered termwise by the actual finite-sum API. -/
theorem mixedTwists_termwise_finite (N q : ℕ) :
    Module.Finite R
      (HR (baseHom (structureMap R N)) (TwistGeneration.Regressions.mixedTwists R N) q) :=
  twistSum_cohomology_finite R N TwistGeneration.Regressions.mixedDegrees q

/-- C7 finiteness transports through the already proved canonical, R-linear
P1 sheaf comparison, in every twist and cohomological degree. -/
theorem p1_legacy_finite (n : ℤ) (q : ℕ) :
    Module.Finite R ((twistAb R n).H' q ⊤) := by
  haveI := twist_C7_finite R 1 n q
  exact Module.Finite.equiv (pn1_sheafH_linearEquiv (R := R) n q)

/-- The P1 comparison used with C7 is exactly the accepted additive comparison. -/
theorem p1_comparison_agreement (n : ℤ) (q : ℕ) :
    (pn1_sheafH_linearEquiv (R := R) n q).toAddEquiv =
      pn1_sheafH_addEquiv (R := R) n q :=
  pn1_sheafH_linearEquiv_toAddEquiv n q

/-- The established P1 base-linear `H0` and `H1` are finite by the new C7 proof. -/
theorem p1_H0_H1_finite (n : ℤ) :
    Module.Finite R (HR (p1Base R) (P1Twist R n) 0) ∧
      Module.Finite R (HR (p1Base R) (P1Twist R n) 1) := by
  haveI := p1_legacy_finite R n 0
  haveI := p1_legacy_finite R n 1
  exact ⟨Module.Finite.equiv (p1HR_linearEquiv R n 0).symm,
    Module.Finite.equiv (p1HR_linearEquiv R n 1).symm⟩

/-- Actual closed-immersion transport in degrees zero and one, with finiteness
provided by the projective theorem and coherence provided by the local frames. -/
theorem closedImmersion_H0_H1_finite {N : ℕ} {X : Scheme} [X.IsSeparated]
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘)
    (f : X ⟶ Spec (CommRingCat.of R)) (hi : i ≫ structureMap R N = f) :
    Module.Finite R (HR (baseHom f) L 0) ∧
      Module.Finite R (HR (baseHom f) L 1) := by
  haveI := projective_pushforward_isFinitePresentation i L A
  haveI := projective_fp_sheaf_cohomology_finite R N
    ((Scheme.Modules.pushforward i).obj L) 0
  haveI := projective_fp_sheaf_cohomology_finite R N
    ((Scheme.Modules.pushforward i).obj L) 1
  exact ⟨Module.Finite.equiv
      (closedImmersion_sheafH_over_linearEquiv i L 0 f (structureMap R N) hi),
    Module.Finite.equiv
      (closedImmersion_sheafH_over_linearEquiv i L 1 f (structureMap R N) hi)⟩

end Projective

section Arithmetic
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules)

/-- Both arithmetic finiteness inputs are conclusions from actual local frames. -/
theorem arithmetic_H0_H1_finite
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) L 0) ∧
      Module.Finite (𝓞 K) (HR (baseHom C.f) L 1) :=
  ⟨arithmeticCurve_H0_finite C L hL, arithmeticCurve_H1_finite C L hL⟩

/-- The actual S3A transport in both degrees is still base-linear. -/
theorem arithmetic_transport_H0_H1 :
    Nonempty (HR (baseHom (structureMap (𝓞 K) C.dimension))
      (pushforward C.embedding L) 0 ≃ₗ[𝓞 K] HR (baseHom C.f) L 0) ∧
    Nonempty (HR (baseHom (structureMap (𝓞 K) C.dimension))
      (pushforward C.embedding L) 1 ≃ₗ[𝓞 K] HR (baseHom C.f) L 1) :=
  ⟨⟨arithmeticCurve_sheafH_linearEquiv C L 0⟩,
    ⟨arithmeticCurve_sheafH_linearEquiv C L 1⟩⟩

variable {L} {𝔘 : FiniteAffineCover C.X} (A : LineBundleAtlas L 𝔘)

/-- The chosen geometry-only model has the actual H0 and H1 comparisons. -/
theorem model_H0_H1_comparison :
    Nonempty (TwoTermH0 (projectiveCurveOKModel C A).d ≃ₗ[𝓞 K] HR (baseHom C.f) L 0) ∧
      Nonempty (TwoTermH1 (projectiveCurveOKModel C A).d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1) :=
  ⟨⟨OKGeomModel.H0_sheaf (projectiveCurveOKModel C A)⟩,
    ⟨OKGeomModel.H1_sheaf A (projectiveCurveOKModel C A)⟩⟩

/-- All three abstract codifferent-duality degrees hold for the newly obtained
model. The two topologies are the existing discrete-model conventions. -/
theorem model_duality_all_degrees :
    let M := projectiveCurveOKModel C A
    letI : TopologicalSpace M.P0 := ⊥
    letI : TopologicalSpace M.P1 := ⊥
    Nonempty (ContChar (H0cmp (M.d.restrictScalars ℤ)) ≃+ RevH2) ∧
      Nonempty (ContChar (H1cmp (M.d.restrictScalars ℤ)) ≃+ RevH1 (𝓞 K) M.d) ∧
      Nonempty (ContChar (H2cmp (M.d.restrictScalars ℤ)) ≃+ RevH0 (𝓞 K) M.d) :=
  FiniteProjectiveModel.codiffDualityStatement_holds (projectiveCurveOKModel C A)

/-- The same constructed model retains the canonical comparison with every
other geometric model; no finite-cohomology premise reappears. -/
theorem model_duality_independent (M' : OKGeomModel (baseHom C.f) L 𝔘) :
    FiniteProjectiveModel.CodiffIndependenceStatement (projectiveCurveOKModel C A) M' :=
  FiniteProjectiveModel.codiffIndependenceStatement_holds (projectiveCurveOKModel C A) M'

end Arithmetic

end ArithCoh.ProjectiveFiniteness.Regressions
